import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.Hypotheses
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}

theorem Kx_eq_inl_or_matched (j : Fin m) (hj : mt j = none) :
    Kx W c i π mt j = .inl (π j) ∨ ∃ x zz, mt x = some j ∧ Kx W c i π mt j = .inr (π j, π x, zz) := by
  simp only [Kx, hj, dif_pos]
  unfold kindOf
  split_ifs with hh
  · exact Or.inr ⟨hh.choose.1, hh.choose.2, hh.choose_spec.1, rfl⟩
  · exact Or.inl rfl

theorem rk_bound : ∑ j ∈ Finset.univ.filter (mt · = none), kindRank (Kx W c i π mt j) ≤ ∑ x, B.rank (π x) := by
  let o : Fin m → Fin m := fun x => match mt x with | none => x | some j => j
  have step : ∀ j ∈ Finset.univ.filter (mt · = none),
      kindRank (Kx W c i π mt j) ≤ ∑ x ∈ Finset.univ.filter (o · = j), B.rank (π x) := by
    intro j hj
    have hj' : mt j = none := (Finset.mem_filter.1 hj).2
    have hoj : o j = j := by simp [o, hj']
    rcases Kx_eq_inl_or_matched (W := W) (c := c) (i := i) (π := π) j hj' with hk | ⟨x, zz, hx, hk⟩ <;> rw [hk]
    · exact Finset.single_le_sum (f := fun x => B.rank (π x)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hoj⟩)
    · have hxj : j ≠ x := fun e => by subst e; rw [hj'] at hx; exact absurd hx (by simp)
      have hox : o x = j := by simp [o, hx]
      have hsub : ({j, x} : Finset (Fin m)) ⊆ Finset.univ.filter (o · = j) := by
        intro y hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp [hoj, hox]
      have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x => B.rank (π x)) hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hxj] at this
      exact this
  calc _ ≤ ∑ j ∈ Finset.univ.filter (mt · = none), ∑ x ∈ Finset.univ.filter (o · = j), B.rank (π x) :=
        Finset.sum_le_sum step
    _ ≤ ∑ j, ∑ x ∈ Finset.univ.filter (o · = j), B.rank (π x) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ x, B.rank (π x) := Finset.sum_fiberwise _ o _

theorem listRank_eq_sum_of_multiset_eq {ι : Type} (s : Finset ι) (g : ι → List (Ptc B)) (l : List (Ptc B))
    (hl : (l : Multiset (Ptc B)) = ∑ j ∈ s, ((g j : List (Ptc B)) : Multiset (Ptc B))) :
    rkL l = ∑ j ∈ s, rkL (g j) := by
  have e1 : ∀ l' : List (Ptc B), rkL l' = (((l' : Multiset (Ptc B))).map fun ξ => B.rank ξ.1).sum := by
    intro l'; simp [rkL]
  rw [e1, hl]
  simp only [e1]
  clear hl
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, Multiset.map_add, Multiset.sum_add, ih]

theorem listRank_members_eq_kindRank (κ : Kind B) (s : ℂ) : rkL (kindPointMembers (κ, s)) = kindRank κ := by
  rcases κ with p | ⟨p, p', w⟩ <;> simp [rkL, kindPointMembers, kindRank]

def Y (W : TowerWithFamilies B) (i : W.Fam) {m : ℕ} (S : Finset (Fin m)) {mt : Fin m → Option (Fin m)} (bb : Fr mt)
    (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) (j : Fin m) : ℂ := if j = bb.1 then s else P W i S bb t j

variable (h : Hy W c i M π S mt bb a)
include h

theorem Kx_bb_eq_inl : Kx W c i π mt bb.1 = .inl (π bb.1) := by
  rw [Kx_eq_kindOf]; exact kindOf_eq_inl_of_mem₂ h.ch h.pm bb h.bbM

theorem Kx_a_eq_inl : Kx W c i π mt a.1 = .inl (π a.1) := by
  rw [Kx_eq_kindOf]; exact kind_a a h.ha

theorem list_perm (t : OtherUnmatchedIndex bb → ℝ) (s : ℂ) :
    (((((Finset.univ : Finset (Fr mt)).sort).map fun a => (Kx W c i π mt a.1, Y W i S bb t s a.1)).flatMap kindPointMembers :
      List (Ptc B)) : Multiset (Ptc B)) =
      (π bb.1, s) ::ₘ ∑ j ∈ (Finset.univ.filter (mt · = none)).erase bb.1,
        ((kindPointMembers (Kx W c i π mt j, P W i S bb t j) : List (Ptc B)) : Multiset (Ptc B)) := by
  rw [coe_flatMap_members_eq_sum (fun j => mt j = none) (fun j => (Kx W c i π mt j, Y W i S bb t s j))]
  rw [← Finset.add_sum_erase (Finset.univ.filter fun j => mt j = none) _
    (show bb.1 ∈ Finset.univ.filter fun j => mt j = none by simp [bb.2])]
  rw [Kx_bb_eq_inl h]
  have hs : ∀ j ∈ (Finset.univ.filter (mt · = none)).erase bb.1,
      ((kindPointMembers (Kx W c i π mt j, Y W i S bb t s j) : List (Ptc B)) : Multiset (Ptc B)) =
        ((kindPointMembers (Kx W c i π mt j, P W i S bb t j) : List (Ptc B)) : Multiset (Ptc B)) := fun j hj => by
    simp [Y, Finset.ne_of_mem_erase hj]
  rw [Finset.sum_congr rfl hs]
  simp [Y, kindPointMembers]

theorem continuousAt_apply_flatMap_members {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (t : OtherUnmatchedIndex bb → ℝ) {s0 : ℂ}
    (hs0 : W.ι i ≤ s0.re ∧ s0.re ≤ W.ι i + dl W i + W.𝓛 i ^ (-5 : ℝ)) :
    ContinuousAt (fun s => Φ (((((Finset.univ : Finset (Fr mt)).sort).map
      fun a => (Kx W c i π mt a.1, Y W i S bb t s a.1)).flatMap kindPointMembers))) s0 := by
  set rest : List (Ptc B) := (∑ j ∈ (Finset.univ.filter (mt · = none)).erase bb.1,
        ((kindPointMembers (Kx W c i π mt j, P W i S bb t j) : List (Ptc B)) : Multiset (Ptc B))).toList with hrest
  have hperm : ∀ s, (((((Finset.univ : Finset (Fr mt)).sort).map
      fun a => (Kx W c i π mt a.1, Y W i S bb t s a.1)).flatMap kindPointMembers)).Perm ((π bb.1, s) :: rest) := by
    intro s
    rw [← Multiset.coe_eq_coe, list_perm h t s, ← Multiset.cons_coe, hrest, Multiset.coe_toList]
  have hfun : (fun s => Φ (((((Finset.univ : Finset (Fr mt)).sort).map
      fun a => (Kx W c i π mt a.1, Y W i S bb t s a.1)).flatMap kindPointMembers))) = fun s => Φ ((π bb.1, s) :: rest) :=
    funext fun s => hΦ.1 _ _ (hperm s)
  rw [hfun]
  have hι := ι_pos h.E
  have hd := h.E.dlι
  have hstrip : Strip W c i rest := by
    intro ξ hξ
    rw [hrest, Multiset.mem_toList, Multiset.mem_sum] at hξ
    obtain ⟨j, hj, hξ'⟩ := hξ
    have hj' := Finset.mem_erase.1 hj
    obtain ⟨hp, ⟨r1, r2⟩, -⟩ := mem_facts h t j (Finset.mem_filter.1 hj'.2).2 ξ hξ'
    exact ⟨hp, by linarith, by linarith⟩
  have hrank : B.rank (π bb.1) + rkL rest ≤ c.R := by
    have e1 := listRank_eq_sum_of_multiset_eq _ (fun j => kindPointMembers (Kx W c i π mt j, P W i S bb t j)) rest (by rw [hrest, Multiset.coe_toList])
    simp only [listRank_members_eq_kindRank] at e1
    rw [e1, show B.rank (π bb.1) = kindRank (Kx W c i π mt bb.1) by rw [Kx_bb_eq_inl h]; rfl,
      Finset.add_sum_erase (Finset.univ.filter fun j => mt j = none) (fun j => kindRank (Kx W c i π mt j))
        (show bb.1 ∈ Finset.univ.filter fun j => mt j = none by simp [bb.2])]
    exact rk_bound.trans h.rk
  have hD := hΦ.2.2 rest (π bb.1) hstrip (h.pool _) hrank
  have hopen : IsOpen {s : ℂ | W.ι i / 2 < s.re ∧ s.re < 2 * W.ι i} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
  exact (hD.differentiableAt (hopen.mem_nhds ⟨by linarith, by linarith⟩)).continuousAt

theorem continuousAt_weight_inl {s0 : ℂ} (hs0 : W.ι i ≤ s0.re ∧ s0.re ≤ W.ι i + dl W i + W.𝓛 i ^ (-5 : ℝ)) :
    ContinuousAt (fun s => wt W c i (.inl (π bb.1), s)) s0 := by
  have hι := ι_pos h.E
  have hsm := h.E.small
  simp only [wt]
  refine ((h.ax.a5.ωhol i (π bb.1) (h.pool _).1 s0 ⟨by linarith, ?_⟩).continuousAt).mul
    (ArtinGaloisProofs.ConfigMeasureFubini.chi_diff (c := c) i).continuous.continuousAt
  unfold Consts.y; linarith

end
end ArtinGaloisProofs.ContourResidueLimit
