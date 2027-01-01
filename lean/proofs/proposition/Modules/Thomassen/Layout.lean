/-
Left to Solve (https://lefttosolve.com)
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Credit: @Qwert-ly
https://github.com/jtraverso/grotzsch-ore
Apache-2.0. See LICENSE at the repository root.
Modified for the frozen drawing and the current planar embedding library.
-/
import Mathlib
-- Grid discretization adapted from the local R2.H1.R1.H2 proof.
section
open Classical
open SimpleGraph Finset
open scoped Topology RealInnerProductSpace
noncomputable section
namespace OddGrid

abbrev Pt := ℤ × ℤ
abbrev D := Pt × Bool
abbrev Plane := ℝ × ℝ

def dst (d : D) : Pt :=
  if d.2 then (d.1.1 + 1, d.1.2) else (d.1.1, d.1.2 + 1)

def Step (x y : Pt) : Prop := ∃ d : D,
  (d.1 = x ∧ dst d = y) ∨ (d.1 = y ∧ dst d = x)

inductive Route (S : Pt → Prop) (x : Pt) : Pt → Prop
  | nil : S x → Route S x x
  | snoc {y z} : Route S x y → Step y z → S z → Route S x z

variable {S T : Pt → Prop} {x y z : Pt}

lemma Route.last (h : Route S x y) : S y := by cases h <;> assumption

lemma Route.trans (h : Route S x y) (g : Route S y z) : Route S x z := by
  induction g with
  | nil => exact h
  | snoc _ e hz ih => exact ih.snoc e hz

lemma Route.rev (h : Route S x y) : Route S y x := by
  induction h with
  | nil hx => exact .nil hx
  | snoc g e hz ih =>
    obtain ⟨d,hd⟩ := e
    exact ((Route.nil hz).snoc ⟨d, hd.symm⟩ g.last).trans ih

lemma Route.mono (h : Route S x y) (g : ∀ p, S p → T p) : Route T x y := by
  induction h with
  | nil hx => exact .nil (g _ hx)
  | snoc _ e hz ih => exact ih.snoc e (g _ hz)

lemma Route.cross (h : Route S x y) (hx : T x) (hy : ¬ T y) :
    ∃ u v, Route (fun p => S p ∧ T p) x u ∧ Step u v ∧ S v ∧ ¬ T v := by
  by_contra ha
  have aux : ∀ w, Route S x w → Route (fun p => S p ∧ T p) x w := by
    intro w hw
    induction hw with
    | nil h0 => exact .nil ⟨h0,hx⟩
    | snoc _ e' hw' ih' =>
      exact ih'.snoc e' ⟨hw',Classical.byContradiction fun hn => ha ⟨_,_,ih',e',hw',hn⟩⟩
  exact hy (aux y h).last.2

def snap (r : ℝ) (p : Plane) : Pt := (⌊p.1 / r⌋, ⌊p.2 / r⌋)
def site (r : ℝ) (p : Pt) : Plane := (p.1 * r, p.2 * r)
def zone (r : ℝ) (K : Set Plane) (p : Pt) : Prop :=
  ∃ q ∈ K, dist (site r p) q < 2*r

lemma snap_close {r : ℝ} (hr : 0 < r) (q : Plane) : dist (site r (snap r q)) q < r := by
  have h (t : ℝ) : |(⌊t/r⌋ : ℝ)*r - t| < r := by
    have h1 := (le_div_iff₀ hr).mp (Int.floor_le (t/r))
    have h2 := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (t/r))
    rw [abs_lt]
    constructor <;> linarith
  simpa [Prod.dist_eq, Real.dist_eq, site, snap] using And.intro (h q.1) (h q.2)

lemma near_step {r : ℝ} (hr : 0 < r) {a b : ℝ} (h : dist a b < r) :
    ⌊a/r⌋ ≤ ⌊b/r⌋ + 1 ∧ ⌊b/r⌋ ≤ ⌊a/r⌋ + 1 := by
  rw [Real.dist_eq, abs_lt] at h
  have h1 : a/r < b/r + 1 := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hr]
    linarith
  have h2 : b/r < a/r + 1 := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hr]
    linarith
  exact ⟨by simpa using Int.floor_mono h1.le, by simpa using Int.floor_mono h2.le⟩

lemma zone_route {r : ℝ} (hr : 0 < r) {K : Set Plane} (h : IsPreconnected K)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) :
    Route (zone r K) (snap r p) (snap r q) := by
  refine h.induction₂ (fun a b => Route (zone r K) (snap r a) (snap r b)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ g => g.rev) hp hq
  intro a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr), self_mem_nhdsWithin] with b hb hbK
  have hba := Metric.mem_ball.mp hb
  rw [Prod.dist_eq, max_lt_iff] at hba
  let u := snap r a
  let v := snap r b
  have hu : zone r K u := ⟨a,ha,(snap_close hr a).trans (by linarith)⟩
  have hv : zone r K v := ⟨b,hbK,(snap_close hr b).trans (by linarith)⟩
  have hw : zone r K (v.1,u.2) := by
    refine ⟨a,ha,?_⟩
    have A := snap_close hr a
    have B := snap_close hr b
    rw [Prod.dist_eq, max_lt_iff] at A B ⊢
    exact ⟨(dist_triangle (site r v).1 b.1 a.1).trans_lt (add_lt_add B.1 hba.1 |>.trans_le
      (by linarith)), A.2.trans (by linarith)⟩
  have h₁ : v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1 := near_step hr hba.1
  have h₂ : v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := near_step hr hba.2
  have hu' : Route (zone r K) u (v.1,u.2) := by
    by_cases he : v.1 = u.1
    · rw [he]; exact .nil hu
    refine (Route.nil hu).snoc ?_ hw
    rcases lt_or_gt_of_ne he with he' | he'
    · exact ⟨((v.1,u.2),true),.inr ⟨rfl,Prod.ext (by change v.1 + 1 = u.1; omega) rfl⟩⟩
    · exact ⟨(u,true),.inl ⟨rfl,Prod.ext (by change u.1 + 1 = v.1; omega) rfl⟩⟩
  change Route _ u v
  by_cases he : u.2 = v.2
  · rw [he] at hu'; exact hu'
  refine hu'.snoc ?_ hv
  rcases lt_or_gt_of_ne he with he' | he'
  · exact ⟨((v.1,u.2),false),.inl ⟨rfl,Prod.ext rfl (by change u.2 + 1 = v.2; omega)⟩⟩
  · exact ⟨(v,false),.inr ⟨rfl,Prod.ext rfl (by change v.2 + 1 = u.2; omega)⟩⟩


lemma mesh {I : Type} [Finite I] (K : I → Set Plane) (hc : ∀ i, IsCompact (K i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j p, zone r (K i) p → zone r (K j) p →
      ∃ q, q ∈ K i ∧ q ∈ K j := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have sep (u : I × I) : ∃ t : ℝ, 0 < t ∧ ∀ a ∈ K u.1, ∀ b ∈ K u.2, dist a b < t →
      ∃ q, q ∈ K u.1 ∧ q ∈ K u.2 := by
    by_cases he : ∃ q, q ∈ K u.1 ∧ q ∈ K u.2
    · exact ⟨1,one_pos,fun _ _ _ _ _ => he⟩
    by_cases hn : (K u.1 ×ˢ K u.2).Nonempty
    · obtain ⟨w,hw,hmin⟩ := ((hc u.1).prod (hc u.2)).exists_isMinOn hn
        (continuous_fst.dist continuous_snd).continuousOn
      refine ⟨dist w.1 w.2,dist_pos.mpr (fun h => he ⟨w.1,hw.1,h.symm ▸ hw.2⟩),?_⟩
      exact fun a ha b hb h => (not_lt_of_ge (hmin (show (a,b) ∈ K u.1 ×ˢ K u.2 from
        ⟨ha,hb⟩)) h).elim
    exact ⟨1,one_pos,fun a ha b hb _ => (hn ⟨(a,b),ha,hb⟩).elim⟩
  choose t ht hl using sep
  cases isEmpty_or_nonempty (I × I) with
  | inl h => exact ⟨1,one_pos,fun i j => isEmptyElim (i,j)⟩
  | inr h =>
    obtain ⟨u,_,hu⟩ := exists_min_image univ t univ_nonempty
    refine ⟨t u / 4,by have := ht u; positivity,?_⟩
    rintro i j p ⟨a,ha,h₁⟩ ⟨b,hb,h₂⟩
    apply hl (i,j) a ha b hb
    rw [_root_.dist_comm] at h₁
    linarith [hu (i,j) (mem_univ _),dist_triangle a (site (t u / 4) p) b]

variable {V E : Type}

structure Layout (a b : E → V) where
  tag : Pt → V
  root : V → Pt
  link : E → D
  dir : E → Bool
  left : ∀ e, Route (fun p => tag p = a e) (root (a e))
    (if dir e then (link e).1 else dst (link e))
  right : ∀ e, Route (fun p => tag p = b e) (root (b e))
    (if dir e then dst (link e) else (link e).1)

abbrev J := unitInterval
def lo : J := ⟨1/3, by constructor <;> norm_num⟩
def hi : J := ⟨2/3, by constructor <;> norm_num⟩
lemma bounds : (0 : J) < lo ∧ lo < hi ∧ hi < 1 := by
  change (0 : ℝ) < 1/3 ∧ (1 : ℝ)/3 < 2/3 ∧ (2 : ℝ)/3 < 1
  norm_num

lemma makeLayout [Fintype E] [Nonempty V] (a b : E → V) (ab : ∀ e, a e ≠ b e)
    (p : V → Plane) (f : E → C(J,Plane))
    (pf : ∀ e, p (a e) = f e 0) (qf : ∀ e, p (b e) = f e 1)
    (inj : Function.Injective p) (fi : ∀ e, Function.Injective (f e))
    (avoid : ∀ e t, 0 < t → t < 1 → ∀ v, f e t ≠ p v)
    (apart : ∀ e d, e ≠ d → ∀ t u, 0 < t → t < 1 → 0 < u → u < 1 → f e t ≠ f d u) :
    Nonempty (Layout a b) := by
  let L (e : E) := f e '' Set.Icc 0 lo
  let R (e : E) := f e '' Set.Icc hi 1
  let M (e : E) := f e '' Set.Icc lo hi
  let K : E × Option Bool → Set Plane := fun (e,i) =>
    match i with
    | none => M e
    | some true => L e
    | some false => R e
  have kc : ∀ i, IsCompact (K i) := by
    rintro ⟨e,_ | (_ | _)⟩ <;> exact isCompact_Icc.image (f e).continuous
  obtain ⟨r,hr,hm⟩ := mesh K kc
  obtain ⟨h0,h1,h2⟩ := bounds
  let A (v : V) (x : Pt) := ∃ e, (a e = v ∧ zone r (L e) x) ∨ (b e = v ∧ zone r (R e) x)
  let B (e : E) (x : Pt) := zone r (M e) x
  have outer (e : E) (i : Bool) {t : J}
      (ht : t ∈ (if i then Set.Icc 0 lo else Set.Icc hi 1)) :
      f e t = p (if i then a e else b e) ∨ 0 < t ∧ t < 1 := by
    cases i <;> simp only [Bool.false_eq_true, ite_false, ite_true, Set.mem_Icc] at ht ⊢
    · rcases ht.2.eq_or_lt with he | ht'
      · rw [he]; exact .inl (qf e).symm
      · exact .inr ⟨(h0.trans h1).trans_le ht.1,ht'⟩
    · rcases ht.1.eq_or_lt with he | ht'
      · rw [← he]; exact .inl (pf e).symm
      · exact .inr ⟨ht',ht.2.trans_lt (h1.trans h2)⟩
  have own (v : V) (x : Pt) (h : A v x) :
      ∃ e : E, ∃ i : Bool, v = (if i then a e else b e) ∧ zone r (K (e,some i)) x := by
    rcases h with ⟨e,⟨he,hz⟩ | ⟨he,hz⟩⟩
    · exact ⟨e,true,he.symm,hz⟩
    · exact ⟨e,false,he.symm,hz⟩
  have km (e : E) (i : Bool) : K (e,some i) =
      f e '' (if i then Set.Icc 0 lo else Set.Icc hi 1) := by cases i <;> rfl
  have uniqueA {v w : V} {x : Pt} (hv : A v x) (hw : A w x) : v = w := by
    obtain ⟨e,i,rfl,he⟩ := own _ _ hv
    obtain ⟨d,j,rfl,hd⟩ := own _ _ hw
    obtain ⟨q,hq,hq'⟩ := hm (e,some i) (d,some j) x he hd
    rw [km] at hq hq'
    obtain ⟨t,ht,rfl⟩ := hq
    obtain ⟨u,hu,hu'⟩ := hq'
    by_cases h : d = e
    · subst d
      have := fi e hu'
      subst u
      cases i <;> cases j <;> simp at ht hu ⊢ <;> order
    rcases outer e i ht with hv' | hv' <;> rcases outer d j hu with hw' | hw'
    · exact inj (hv'.symm.trans (hu'.symm.trans hw'))
    · exact (avoid d u hw'.1 hw'.2 _ (hu'.trans hv')).elim
    · exact (avoid e t hv'.1 hv'.2 _ (hu'.symm.trans hw')).elim
    · exact (apart d e h u t hw'.1 hw'.2 hv'.1 hv'.2 hu').elim
  have mid {t : J} (ht : t ∈ Set.Icc lo hi) : 0 < t ∧ t < 1 :=
    ⟨h0.trans_le ht.1,ht.2.trans_lt h2⟩
  have uniqueB {e d : E} {x : Pt} (he : B e x) (hd : B d x) : e = d := by
    obtain ⟨_,⟨t,ht,rfl⟩,u,hu,h⟩ := hm (d,none) (e,none) x hd he
    exact Classical.byContradiction fun hn =>
      apart e d hn u t (mid hu).1 (mid hu).2 (mid ht).1 (mid ht).2 h
  have meet {e : E} {v : V} {x : Pt} (he : B e x) (hv : A v x) : v = a e ∨ v = b e := by
    obtain ⟨d,i,rfl,hd⟩ := own _ _ hv
    obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := hm (e,none) (d,some i) x he hd
    rw [km] at hu
    obtain ⟨u,hu,h⟩ := hu
    by_cases hd' : d = e
    · subst d; cases i <;> simp
    rcases outer d i hu with g | g
    · exact (avoid e t (mid ht).1 (mid ht).2 _ (h.symm.trans g)).elim
    · exact (apart d e hd' u t g.1 g.2 (mid ht).1 (mid ht).2 h).elim
  let root := fun v => snap r (p v)
  let C (v : V) (x : Pt) := Route (A v) (root v) x
  let tag := fun x => if h : ∃ v, C v x then Classical.choose h else
    if g : ∃ e, B e x then a (Classical.choose g) else Classical.arbitrary V
  have ta {v x} (h : C v x) : tag x = v := by
    have h' : ∃ v, C v x := ⟨v,h⟩
    dsimp only [tag]
    rw [dite_eq_left h']
    exact uniqueA (Route.last (choose_spec h')) h.last
  have tb {e x} (h : B e x) (h' : ¬ C (b e) x) : tag x = a e := by
    by_cases hx : ∃ v, C v x
    · obtain ⟨v,hv⟩ := hx
      rw [ta hv]
      exact (meet h hv.last).resolve_right (fun he => h' (he ▸ hv))
    have g : ∃ e, B e x := ⟨e,h⟩
    dsimp only [tag]
    rw [dite_eq_right hx,dite_eq_left g,uniqueB (choose_spec g) h]
  have star {v x} (h : C v x) : Route (fun y => tag y = v) (root v) x := by
    unfold C at h
    induction h with
    | nil h => exact .nil (ta (v := v) (.nil h))
    | snoc g s hz ih => exact ih.snoc s (ta (g.snoc s hz))
  have path (e : E) : ∃ d : D, ∃ i : Bool,
      Route (fun y => tag y = a e) (root (a e)) (if i then d.1 else dst d) ∧
      Route (fun y => tag y = b e) (root (b e)) (if i then dst d else d.1) := by
    have ca : C (a e) (snap r (f e lo)) := by
      unfold C root
      rw [pf]
      exact (zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h0.le))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h0.le))).mono
        (fun _ h => ⟨e,.inl ⟨rfl,h⟩⟩)
    have cb : C (b e) (snap r (f e hi)) := by
      unfold C root
      rw [qf]
      exact (zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h2.le))
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h2.le))).mono
        (fun _ h => ⟨e,.inr ⟨rfl,h⟩⟩)
    have cm : Route (B e) (snap r (f e lo)) (snap r (f e hi)) :=
      zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h1.le))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h1.le))
    obtain ⟨u,v,gu,⟨d,hd⟩,_,hv⟩ := cm.cross (T := fun x => ¬ C (b e) x)
      (fun h => ab e (uniqueA ca.last h.last)) (not_not.mpr cb)
    have ga := (star ca).trans (gu.mono (fun _ g => tb g.1 g.2))
    have gb := star (not_not.mp hv)
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨d,true,ga,gb⟩
    · exact ⟨d,false,ga,gb⟩
  choose link dir left right using path
  exact ⟨⟨tag,root,link,dir,left,right⟩⟩

end OddGrid
end
end
