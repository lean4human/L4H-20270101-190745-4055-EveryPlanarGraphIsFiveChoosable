import Target
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

open Classical SimpleGraph

namespace DrawingBridge

variable {V : Type} {G : SimpleGraph V}

theorem drawing (hp : plane46940 G) :
    ∃ (a b : G.edgeSet → V) (p : V → ℝ × ℝ)
      (f : G.edgeSet → C(unitInterval, ℝ × ℝ)),
      (∀ e, a e ≠ b e) ∧
      (∀ e, p (a e) = f e 0) ∧ (∀ e, p (b e) = f e 1) ∧ Function.Injective p ∧
      (∀ e, Function.Injective (f e)) ∧
      (∀ e t, 0 < t → t < 1 → ∀ v, f e t ≠ p v) ∧
      (∀ e d, e ≠ d → ∀ t u, 0 < t → t < 1 → 0 < u → u < 1 → f e t ≠ f d u) ∧
      ∀ u v, G.Adj u v → ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u) := by
  obtain ⟨p,A,hp',harc,hdis⟩ := hp
  have ends (e : G.edgeSet) : ∃ u v, s(u,v) = e.val := by
    obtain ⟨⟨u,v⟩,h⟩ := Sym2.mk_surjective e.val
    exact ⟨u,v,h⟩
  choose a b hpair using ends
  have adj (e : G.edgeSet) : G.Adj (a e) (b e) := by
    rw [← mem_edgeSet,hpair]
    exact e.property
  let f : G.edgeSet → C(unitInterval, ℝ × ℝ) :=
    fun e => ⟨_,(harc _ _ (adj e)).1.domRestrict⟩
  refine ⟨a,b,p,f,fun e => (adj e).ne,fun e => (harc _ _ (adj e)).2.2.1.symm,
    fun e => (harc _ _ (adj e)).2.2.2.1.symm,hp',?_,?_,?_,?_⟩
  · intro e t u he
    exact Subtype.ext ((harc _ _ (adj e)).2.1 t.property u.property he)
  · intro e t ht ht' v
    exact (harc _ _ (adj e)).2.2.2.2 t ⟨ht,ht'⟩ v
  · intro e d hed t u ht ht' hu hu' he
    apply hed
    apply Subtype.ext
    rw [← hpair e,← hpair d]
    rcases hdis _ _ _ _ (adj e) (adj d) t ⟨ht,ht'⟩ u ⟨hu,hu'⟩ he with h|h
    · rw [h.1,h.2]
    · rw [h.1,h.2,Sym2.eq_swap]
  · intro u v h
    let e : G.edgeSet := ⟨s(u,v),(mem_edgeSet G).mpr h⟩
    exact ⟨e,Sym2.eq_iff.mp (show s(a e,b e) = s(u,v) from hpair e)⟩

theorem colour_all (L : V → Finset ℕ) (hL : ∀ v, (L v).card = 5)
    (hc : Nonempty G.edgeSet →
      let A := {v : V | ∃ w, G.Adj v w}
      ∃ c : (G.induce A).Coloring ℕ, ∀ v, c v ∈ L v.val) :
    ∃ c : V → ℕ, (∀ v, c v ∈ L v) ∧ proper46940 G c := by
  have haveColor (v : V) : (L v).Nonempty := Finset.card_pos.mp (by rw [hL]; decide)
  choose fallback hf using haveColor
  by_cases he : Nonempty G.edgeSet
  · obtain ⟨c,hc'⟩ := hc he
    refine ⟨fun v => if h : ∃ w, G.Adj v w then c ⟨v,h⟩ else fallback v, ?_, ?_⟩
    · intro v
      dsimp only
      split
      next h => exact hc' ⟨v,h⟩
      next => exact hf v
    · intro u v huv
      have hu : ∃ w, G.Adj u w := ⟨v,huv⟩
      have hv : ∃ w, G.Adj v w := ⟨u,huv.symm⟩
      simp only [dite_eq_left hu,dite_eq_left hv]
      exact c.valid (show (G.induce {v | ∃ w, G.Adj v w}).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
  · exact ⟨fallback,hf,fun u v huv => (he ⟨⟨s(u,v),(mem_edgeSet G).mpr huv⟩⟩).elim⟩

end DrawingBridge
