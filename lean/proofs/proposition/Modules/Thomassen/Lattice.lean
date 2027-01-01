/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Credit: @Qwert-ly
https://github.com/jtraverso/grotzsch-ore
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Adapted connectivity and cycle counting lemmas from LeanPool.K5MinorFreeChoosability
Planar/Examples.lean and Planar/FaceApex.lean via the credited grid proof.
Apache-2.0. See LICENSE at the repository root.
Modified for the frozen drawing and the current planar embedding library.
-/
import Thomassen.Layout
import LeanPool.K5MinorFreeChoosability.Planar.MinorClosed

section
open Classical SimpleGraph Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
noncomputable section
namespace SquareMesh

variable {V : Type} {G : SimpleGraph V}

theorem numComponents_le_one_of_connected [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (hG : G.Connected) : numComponents σ (dartSymm G) ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ (u v : V) (p : G.Walk u v) (d e : G.Dart), d.fst = u → e.fst = v →
      compSetoid σ (dartSymm G) d e := by
    intro u v p
    induction p with
    | nil => exact fun d e hd he =>
        compSetoid_of_sameCycle_left (hσ.sameCycle d e (hd.trans he.symm))
    | @cons a b c h p ih =>
      intro d e hd he
      let x : G.Dart := ⟨(a, b), h⟩
      have h1 : compSetoid σ (dartSymm G) d x := compSetoid_of_sameCycle_left (hσ.sameCycle d x hd)
      have h2 : compSetoid σ (dartSymm G) x x.symm := compSetoid_right _ _ x
      exact (compSetoid _ _).trans h1 ((compSetoid _ _).trans h2 (ih x.symm e rfl he))
  have hsub : Subsingleton (Quotient (compSetoid σ (dartSymm G))) := by
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (key _ _ (hG.preconnected a.fst b.fst).some a b rfl rfl)
  exact Finite.card_le_one_iff_subsingleton.2 hsub
variable {α : Type*}

theorem le_cycleCount_of_invariant [Finite α] {π : Perm α} {Q : Type*} (g : α → Q)
    (hg : ∀ x, g (π x) = g x) (hsurj : Function.Surjective g) : Nat.card Q ≤ cycleCount π := by
  unfold cycleCount numClasses
  refine Nat.card_le_card_of_surjective
    (Quotient.lift g (fun a b h => sameCycle_of_step (Setoid.ker g)
      (fun z => (hg z).symm) h)) ?_
  intro q
  obtain ⟨x, rfl⟩ := hsurj q
  exact ⟨Quotient.mk _ x, rfl⟩

abbrev I (a b : ℤ) := ↥(Finset.Icc a b)
abbrev J (a b : ℤ) := ↥(Finset.Ico a b)
abbrev B (a b : ℤ) := I a b × I a b
abbrev Region (a b : ℤ) := Option (J a b × J a b)

variable {a b : ℤ}

def Near (x y u v : ℤ) : Prop :=
  (u = x + 1 ∧ v = y) ∨ (u = x ∧ v = y + 1) ∨
  (u = x - 1 ∧ v = y) ∨ (u = x ∧ v = y - 1)

def grid (a b : ℤ) : SimpleGraph (B a b) where
  Adj p q := Near p.1.val p.2.val q.1.val q.2.val
  symm := ⟨by intro p q h; unfold Near at *; omega⟩
  loopless := ⟨by intro p h; unfold Near at h; omega⟩

lemma bounds (x : I a b) : a ≤ x.val ∧ x.val ≤ b := Finset.mem_Icc.mp x.property
lemma small (x : J a b) : a ≤ x.val ∧ x.val < b := Finset.mem_Ico.mp x.property

def point (a b x y : ℤ) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) : B a b :=
  (⟨x, Finset.mem_Icc.mpr hx⟩, ⟨y, Finset.mem_Icc.mpr hy⟩)

def square (a b i j : ℤ) : Region a b :=
  if h : (a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b) then
    some (⟨i, Finset.mem_Ico.mpr h.1⟩, ⟨j, Finset.mem_Ico.mpr h.2⟩)
  else none

lemma same_square {i j k l : ℤ} (h : square a b i j = square a b k l) :
    (i = k ∧ j = l) ∨ (¬ ((a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b)) ∧
      ¬ ((a ≤ k ∧ k < b) ∧ (a ≤ l ∧ l < b))) := by
  unfold square at h
  split at h
  · split at h
    · have g := Option.some.inj h
      exact Or.inl ⟨congrArg (fun p : J a b × J a b => p.1.val) g,
        congrArg (fun p : J a b × J a b => p.2.val) g⟩
    · contradiction
  · split at h
    · contradiction
    · exact Or.inr ⟨by assumption,by assumption⟩

-- Coordinates of the square to the left, with a single exterior region.
def side (a b x y u v : ℤ) : Region a b :=
  square a b ((x + u - (v - y)) / 2) ((y + v + (u - x)) / 2)

lemma depart {x y u v r s : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (hr : a ≤ r ∧ r ≤ b) (hs : a ≤ s ∧ s ≤ b)
    (h : Near x y u v) (g : Near x y r s)
    (e : side a b x y u v = side a b x y r s) : u = r ∧ v = s := by
  unfold side at e
  have t := same_square e
  clear e
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

lemma arrive {x y u v r s : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (hr : a ≤ r ∧ r ≤ b) (hs : a ≤ s ∧ s ≤ b)
    (h : Near x y u v) (g : Near x y r s)
    (e : side a b u v x y = side a b r s x y) : u = r ∧ v = s := by
  unfold side at e
  have t := same_square e
  clear e
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

lemma side_eq {x y u v r s : ℤ}
    (hx : x + u - (v - y) = r + x - (y - s))
    (hy : y + v + (u - x) = s + y + (x - r)) :
    side a b x y u v = side a b r s x y := by
  unfold side
  rw [hx, hy]

lemma outer {x y u v : ℤ}
    (h : ¬ ((a ≤ (x + u - (v - y))/2 ∧ (x + u - (v - y))/2 < b) ∧
      (a ≤ (y + v + (u - x))/2 ∧ (y + v + (u - x))/2 < b))) :
    side a b x y u v = none := dite_eq_right h

lemma follow (hab : a < b) {x y u v : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (h : Near x y u v) :
    ∃ r s, (a ≤ r ∧ r ≤ b) ∧ (a ≤ s ∧ s ≤ b) ∧ Near x y r s ∧
      side a b x y r s = side a b u v x y := by
  unfold Near at h
  rcases h with (⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩)
  · subst u; subst v
    by_cases h₁ : a < y
    · exact ⟨x, y-1, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : a < x
    · exact ⟨x-1, y, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x, y+1, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : x < b
    · exact ⟨x+1, y, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : a < y
    · exact ⟨x, y-1, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x-1, y, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : y < b
    · exact ⟨x, y+1, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : x < b
    · exact ⟨x+1, y, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x, y-1, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : a < x
    · exact ⟨x-1, y, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : y < b
    · exact ⟨x, y+1, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x+1, y, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩

lemma corner {x y u v r s : ℤ}
    (h : Near x y u v) (g : Near x y r s) (k : (u = x ↔ r ≠ x)) :
    side a b x y u v = side a b r s x y ∨ side a b x y r s = side a b u v x y := by
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    first | omega | exact Or.inl (side_eq (by omega) (by omega)) |
      exact Or.inr (side_eq (by omega) (by omega))

def label (d : (grid a b).Dart) : Region a b :=
  side a b d.fst.1.val d.fst.2.val d.snd.1.val d.snd.2.val

lemma incoming (d e : (grid a b).Dart) (h : d.fst = e.fst)
    (k : label d.symm = label e.symm) : d = e := by
  obtain ⟨⟨p,q⟩,hp⟩ := d
  obtain ⟨⟨r,s⟩,hr⟩ := e
  change p = r at h
  subst r
  obtain ⟨h₁,h₂⟩ := arrive (bounds p.1) (bounds p.2) (bounds q.1) (bounds q.2)
    (bounds s.1) (bounds s.2) hp hr k
  have : q = s := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  subst s
  rfl

lemma outgoing (d e : (grid a b).Dart) (h : d.fst = e.fst)
    (k : label d = label e) : d = e := by
  obtain ⟨⟨p,q⟩,hp⟩ := d
  obtain ⟨⟨r,s⟩,hr⟩ := e
  change p = r at h
  subst r
  obtain ⟨h₁,h₂⟩ := depart (bounds p.1) (bounds p.2) (bounds q.1) (bounds q.2)
    (bounds s.1) (bounds s.2) hp hr k
  have : q = s := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  subst s
  rfl

lemma arms (hab : a < b) (p : B a b) :
    (∃ q, (grid a b).Adj p q ∧ q.1.val = p.1.val) ∧
    (∃ q, (grid a b).Adj p q ∧ q.1.val ≠ p.1.val) := by
  have hx := bounds p.1
  have hy := bounds p.2
  constructor
  · by_cases h : p.2.val < b
    · exact ⟨point a b _ (p.2.val+1) hx (by omega), Or.inr (Or.inl ⟨rfl,rfl⟩), rfl⟩
    exact ⟨point a b _ (p.2.val-1) hx (by omega), Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)), rfl⟩
  · by_cases h : p.1.val < b
    · exact ⟨point a b (p.1.val+1) _ (by omega) hy, Or.inl ⟨rfl,rfl⟩, by dsimp [point]; omega⟩
    exact ⟨point a b (p.1.val-1) _ (by omega) hy, Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      by dsimp [point]; omega⟩

lemma rotation (hab : a < b) : ∃ σ : Perm (grid a b).Dart,
    IsRotationSystem (grid a b) σ ∧ ∀ d, label (σ d) = label d.symm := by
  have step (d : (grid a b).Dart) : ∃ e : (grid a b).Dart,
      e.fst = d.fst ∧ label e = label d.symm := by
    obtain ⟨r,s,hr,hs,h,g⟩ := follow hab (bounds d.fst.1) (bounds d.fst.2)
      (bounds d.snd.1) (bounds d.snd.2) d.adj
    exact ⟨⟨(d.fst,point a b r s hr hs),h⟩,rfl,g⟩
  choose f hf hl using step
  have hi : Function.Injective f := by
    intro d e he
    exact incoming d e (by rw [← hf d, ← hf e, he]) (by rw [← hl d, ← hl e, he])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have turn (d e : (grid a b).Dart) (h : d.fst = e.fst) (g : label e = label d.symm) :
      SameCycle σ d e := by
    have eq : σ d = e := outgoing (f d) e ((hf d).trans h) ((hl d).trans g.symm)
    exact ⟨1, by simpa using eq⟩
  have perp (p q r : B a b) (hq : (grid a b).Adj p q) (hr : (grid a b).Adj p r)
      (hk : q.1.val = p.1.val ↔ r.1.val ≠ p.1.val) :
      SameCycle σ ⟨(p,q),hq⟩ ⟨(p,r),hr⟩ := by
    rcases corner (a := a) (b := b) (x := p.1.val) (y := p.2.val)
      (u := q.1.val) (v := q.2.val) (r := r.1.val) (s := r.2.val) hq hr hk with g|g
    · exact (turn ⟨(p,r),hr⟩ ⟨(p,q),hq⟩ rfl g).symm
    · exact turn _ _ rfl g
  refine ⟨σ, ⟨hf, ?_⟩, hl⟩
  rintro ⟨⟨p,q⟩,hq⟩ ⟨⟨p',r⟩,hr⟩ he
  change p = p' at he
  subst p'
  obtain ⟨⟨u,hu,gu⟩,⟨v,hv,gv⟩⟩ := arms hab p
  have link (w : B a b) (hw : (grid a b).Adj p w) :
      SameCycle σ ⟨(p,w),hw⟩ ⟨(p,u),hu⟩ := by
    by_cases h : w.1.val = p.1.val
    · exact (perp p w v hw hv (iff_of_true h gv)).trans
        (perp p u v hu hv (iff_of_true gu gv)).symm
    exact perp p w u hw hu (iff_of_false h (not_not.mpr gu))
  exact (link q hq).trans (link r hr).symm

lemma connected (hab : a < b) : (grid a b).Connected := by
  let o := point a b a a ⟨le_rfl,hab.le⟩ ⟨le_rfl,hab.le⟩
  have path : ∀ n : ℕ, ∀ p : B a b, (p.1.val-a + (p.2.val-a)).toNat = n →
      (grid a b).Reachable o p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p h
      have hx := bounds p.1
      have hy := bounds p.2
      by_cases h₁ : a < p.1.val
      · let q := point a b (p.1.val-1) _ (by omega) hy
        have e : (grid a b).Adj p q := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
        exact (ih _ (by dsimp [q,point]; omega) q rfl).trans e.symm.reachable
      by_cases h₂ : a < p.2.val
      · let q := point a b _ (p.2.val-1) hx (by omega)
        have e : (grid a b).Adj p q := Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
        exact (ih _ (by dsimp [q,point]; omega) q rfl).trans e.symm.reachable
      have eq : p = o := Prod.ext (Subtype.ext (by dsimp [o,point]; omega))
        (Subtype.ext (by dsimp [o,point]; omega))
      rw [eq]
  exact (SimpleGraph.connected_iff_exists_forall_reachable (G := grid a b)).2
    ⟨o, fun p => path _ p rfl⟩

lemma labels_onto (hab : a < b) :
    Function.Surjective (label (a := a) (b := b)) := by
  rintro (_ | ⟨i,j⟩)
  · let p := point a b (a+1) a (by omega) (by omega)
    let q := point a b a a (by omega) (by omega)
    have h : (grid a b).Adj p q := by
      change Near (a+1) a a a
      unfold Near
      omega
    refine ⟨⟨(p,q),h⟩, ?_⟩
    change side a b (a+1) a a a = none
    exact outer (by omega)
  · have hi := small i
    have hj := small j
    let p := point a b i.val j.val (by omega) (by omega)
    let q := point a b (i.val+1) j.val (by omega) (by omega)
    have h : (grid a b).Adj p q := Or.inl ⟨rfl,rfl⟩
    refine ⟨⟨(p,q),h⟩, ?_⟩
    change side a b i.val j.val (i.val+1) j.val = _
    unfold side
    rw [show (i.val + (i.val+1) - (j.val-j.val)) / 2 = i.val by omega,
      show (j.val+j.val+(i.val+1-i.val)) / 2 = j.val by omega]
    unfold square
    rw [dite_eq_left ⟨hi,hj⟩]

def edgeCode (t : Bool × J a b × I a b) : (grid a b).edgeSet := by
  obtain ⟨d,i,j⟩ := t
  have hi := small i
  have hj := bounds j
  cases d
  · let p := point a b i.val j.val (by omega) hj
    let q := point a b (i.val+1) j.val (by omega) hj
    exact ⟨s(p,q), (mem_edgeSet _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  · let p := point a b j.val i.val hj (by omega)
    let q := point a b j.val (i.val+1) hj (by omega)
    exact ⟨s(p,q), (mem_edgeSet _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

lemma edges_onto : Function.Surjective (edgeCode (a := a) (b := b)) := by
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | h p q =>
    have hp := bounds p.1
    have hp' := bounds p.2
    have hq := bounds q.1
    have hq' := bounds q.2
    have g : Near p.1.val p.2.val q.1.val q.2.val := (mem_edgeSet _).mp he
    rcases g with (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩)
    · let z : J a b := ⟨p.1.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(false,z,p.2),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      left
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change p.1.val + 1 = q.1.val
          omega
        · change p.2.val = q.2.val
          omega
    · let z : J a b := ⟨p.2.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(true,z,p.1),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      left
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change p.1.val = q.1.val
          omega
        · change p.2.val + 1 = q.2.val
          omega
    · let z : J a b := ⟨q.1.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(false,z,q.2),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      right
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change q.1.val + 1 = p.1.val
          omega
        · change q.2.val = p.2.val
          omega
    · let z : J a b := ⟨q.2.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(true,z,q.1),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      right
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change q.1.val = p.1.val
          omega
        · change q.2.val + 1 = p.2.val
          omega

lemma planar (hab : a < b) : IsPlanar (grid a b) := by
  obtain ⟨σ,hσ,hs⟩ := rotation hab
  have c := numComponents_le_one_of_connected hσ (connected hab)
  have v : Nat.card (B a b) ≤ cycleCount σ := by
    refine le_cycleCount_of_invariant (fun d : (grid a b).Dart => d.fst) hσ.fst_apply ?_
    intro p
    obtain ⟨q,hq,-⟩ := (arms hab p).1
    exact ⟨⟨(p,q),hq⟩,rfl⟩
  have f : Nat.card (Region a b) ≤ cycleCount (σ * dartSymm (grid a b)) := by
    refine le_cycleCount_of_invariant label (fun d => ?_) (labels_onto hab)
    simpa only [Perm.mul_apply, dartSymm_apply, Dart.symm_symm] using hs d.symm
  have e : Nat.card (grid a b).edgeSet ≤ Nat.card (Bool × J a b × I a b) :=
    Nat.card_le_card_of_surjective edgeCode edges_onto
  rw [card_edgeSet_eq_cycleCount] at e
  let n := (b-a).toNat
  have hI : Nat.card (I a b) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    dsimp [n]
    omega
  have hJ : Nat.card (J a b) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ico]
  have hB : Nat.card (B a b) = (n+1)*(n+1) := by rw [Nat.card_prod,hI]
  have hR : Nat.card (Region a b) = n*n+1 := by
    rw [Finite.card_option,Nat.card_prod,hJ]
  have hE : Nat.card (Bool × J a b × I a b) = 2 * (n * (n+1)) := by
    rw [Nat.card_prod,Nat.card_prod,hI,hJ,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  rw [hB] at v
  rw [hR] at f
  rw [hE] at e
  have ar : (n+1)*(n+1) + (n*n+1) = 2 * (n*(n+1)) + 2 := by ring
  have hd := card_dart_eq_two_mul (grid a b)
  refine ⟨⟨σ,hσ,le_antisymm ?_ (eulerDefect_nonneg _ _)⟩⟩
  unfold eulerDefect
  omega

open OddGrid

def Inside (n : ℕ) (p : Pt) : Prop :=
  (-(n:ℤ) ≤ p.1 ∧ p.1 ≤ (n:ℤ)) ∧ (-(n:ℤ) ≤ p.2 ∧ p.2 ≤ (n:ℤ))

lemma inside_mono {m n : ℕ} (h : m ≤ n) {p : Pt} (g : Inside m p) : Inside n p := by
  unfold Inside at *
  omega

lemma eventually_inside (p : Pt) : ∃ n : ℕ, Inside n p :=
  ⟨p.1.natAbs + p.2.natAbs, by unfold Inside; omega⟩

lemma bounded {S : Pt → Prop} {p q : Pt} (h : Route S p q) :
    ∃ n : ℕ, Route (fun r => S r ∧ Inside n r) p q := by
  induction h with
  | nil h =>
    obtain ⟨n,g⟩ := eventually_inside p
    exact ⟨n,.nil ⟨h,g⟩⟩
  | @snoc q r h e g ih =>
    obtain ⟨n,k⟩ := ih
    obtain ⟨m,t⟩ := eventually_inside r
    exact ⟨max n m,(k.mono (fun _ u => ⟨u.1,inside_mono (le_max_left _ _) u.2⟩)).snoc
      e ⟨g,inside_mono (le_max_right _ _) t⟩⟩

abbrev Box (n : ℕ) := B (-(n:ℤ)) n
abbrev meshGraph (n : ℕ) := grid (-(n:ℤ)) n

def xy {n : ℕ} (p : Box n) : Pt := (p.1.val,p.2.val)
def pack {n : ℕ} (p : Pt) (h : Inside n p) : Box n := point _ _ p.1 p.2 h.1 h.2

lemma step_edge {n : ℕ} {p q : Box n} (h : Step (xy p) (xy q)) :
    (meshGraph n).Adj p q := by
  obtain ⟨⟨⟨x,y⟩,d⟩,h⟩ := h
  change Near p.1.val p.2.val q.1.val q.2.val
  cases d <;> simp [xy,dst,Prod.mk.injEq] at h <;> unfold Near <;> omega

variable {V E : Type}

def patch (n : ℕ) (tag : Pt → V) (v : V) (p : Pt) : Set (Box n) :=
  {z | Route (fun r => tag r = v ∧ Inside n r) p (xy z)}

lemma walk_patch {n : ℕ} {tag : Pt → V} {v : V} {p q : Pt}
    (h : Route (fun r => tag r = v ∧ Inside n r) p q) (hp : Inside n p) :
    ∀ z : Box n, xy z = q →
      RIn (meshGraph n) (patch n tag v p) (pack p hp) z := by
  induction h with
  | nil h =>
    intro z hz
    have e : z = pack p hp := Prod.ext
      (Subtype.ext (congrArg Prod.fst hz)) (Subtype.ext (congrArg Prod.snd hz))
    subst z
    exact Relation.ReflTransGen.refl
  | @snoc q r g e t ih =>
    intro z hz
    let w := pack q g.last.2
    have a : (meshGraph n).Adj w z := step_edge (by rw [hz]; exact e)
    have b : w ∈ patch n tag v p := g
    have c : z ∈ patch n tag v p := by
      change Route (fun x => tag x = v ∧ Inside n x) p (xy z)
      rw [hz]
      exact g.snoc e t
    exact (ih w rfl).tail a b c

lemma connected_patch {n : ℕ} {tag : Pt → V} {v : V} {p : Pt}
    (ht : tag p = v) (hp : Inside n p) :
    ConnSet (meshGraph n) (patch n tag v p) := by
  refine ⟨⟨pack p hp, Route.nil ⟨ht,hp⟩⟩, ?_⟩
  intro z hz w hw
  have reach (x : Box n) (hx : x ∈ patch n tag v p) :
      RIn (meshGraph n) (patch n tag v p) (pack p hp) x :=
    walk_patch (q := xy x) hx hp x rfl
  exact (reach z hz).symm.trans (reach w hw)

lemma patch_tag {n : ℕ} {tag : Pt → V} {v : V} {p : Pt} {z : Box n}
    (hz : z ∈ patch n tag v p) : tag (xy z) = v :=
  (Route.last (show Route (fun r => tag r = v ∧ Inside n r) p (xy z) from hz)).1

def active (G : SimpleGraph V) : Set V := {v | ∃ w, G.Adj v w}

lemma layout_planar [Fintype V] [Fintype E] (G : SimpleGraph V) (a b : E → V)
    (l : Layout a b)
    (cover : ∀ u v, G.Adj u v → ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)) :
    IsPlanar (G.induce (active G)) := by
  let L (e : E) := if l.dir e then (l.link e).1 else dst (l.link e)
  let R (e : E) := if l.dir e then dst (l.link e) else (l.link e).1
  have bound (e : E) : ∃ n : ℕ,
      Route (fun r => l.tag r = a e ∧ Inside n r) (l.root (a e)) (L e) ∧
      Route (fun r => l.tag r = b e ∧ Inside n r) (l.root (b e)) (R e) := by
    obtain ⟨m,h⟩ := bounded (l.left e)
    obtain ⟨n,g⟩ := bounded (l.right e)
    exact ⟨max m n, h.mono (fun _ u => ⟨u.1,inside_mono (le_max_left _ _) u.2⟩),
      g.mono (fun _ u => ⟨u.1,inside_mono (le_max_right _ _) u.2⟩)⟩
  choose size hs using bound
  let n := Finset.univ.sup size + 1
  have le (e : E) : size e ≤ n :=
    le_trans (Finset.le_sup (f := size) (Finset.mem_univ e)) (Nat.le_succ _)
  have left (e : E) :
      Route (fun r => l.tag r = a e ∧ Inside n r) (l.root (a e)) (L e) :=
    (hs e).1.mono (fun _ u => ⟨u.1,inside_mono (le e) u.2⟩)
  have right (e : E) :
      Route (fun r => l.tag r = b e ∧ Inside n r) (l.root (b e)) (R e) :=
    (hs e).2.mono (fun _ u => ⟨u.1,inside_mono (le e) u.2⟩)
  let P (v : V) := patch n l.tag v (l.root v)
  have good (v : active G) : ConnSet (meshGraph n) (P v.val) := by
    obtain ⟨w,hw⟩ := (show ∃ w, G.Adj v.val w from v.property)
    obtain ⟨e,⟨h,-⟩ | ⟨-,h⟩⟩ := cover v.val w hw
    · rw [← h]
      unfold P
      exact connected_patch (left e).rev.last.1 (left e).rev.last.2
    · rw [← h]
      unfold P
      exact connected_patch (right e).rev.last.1 (right e).rev.last.2
  have joined (e : E) :
      ∃ u ∈ P (a e), ∃ v ∈ P (b e), (meshGraph n).Adj u v := by
    refine ⟨pack (L e) (left e).last.2,left e,pack (R e) (right e).last.2,right e,?_⟩
    apply step_edge
    change Step (L e) (R e)
    refine ⟨l.link e,?_⟩
    cases h : l.dir e <;> simp [L,R,h]
  have pos : 0 < n := Nat.succ_pos _
  apply isPlanar_of_minorModel (planar (show -(n:ℤ) < (n:ℤ) by omega))
  refine { branch := fun v => (P v.val).toFinset
           branch_nonempty := ?_
           branch_connected := ?_
           branch_disjoint := ?_
           branch_adjacent := ?_ }
  · intro v
    obtain ⟨z,hz⟩ := (good v).1
    exact ⟨z,Set.mem_toFinset.mpr hz⟩
  · intro v
    rw [← connSet_iff_induce_connected, Set.coe_toFinset]
    exact good v
  · intro v w h
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have h₁ : z ∈ patch n l.tag v.val (l.root v.val) := Set.mem_toFinset.mp hz
    have h₂ : z ∈ patch n l.tag w.val (l.root w.val) := Set.mem_toFinset.mp hw
    exact h (Subtype.ext ((patch_tag h₁).symm.trans (patch_tag h₂)))
  · intro v w h
    obtain ⟨e,he⟩ := cover v.val w.val h
    obtain ⟨u,hu,z,hz,huz⟩ := joined e
    rcases he with ⟨hv,hw⟩|⟨hw,hv⟩
    · rw [hv] at hu
      rw [hw] at hz
      exact ⟨u,Set.mem_toFinset.mpr hu,z,Set.mem_toFinset.mpr hz,huz⟩
    · rw [hv] at hz
      rw [hw] at hu
      exact ⟨z,Set.mem_toFinset.mpr hz,u,Set.mem_toFinset.mpr hu,huz.symm⟩

end SquareMesh
end
end
