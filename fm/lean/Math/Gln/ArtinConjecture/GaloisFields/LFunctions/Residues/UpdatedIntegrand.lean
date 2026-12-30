import Gln.ArtinConjecture.GaloisFields.LFunctions.Residues.DoubleWeight
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ContourResidueLimit
open ArtinGalois.AW ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ContourShiftClaims ArtinGalois.ContourResidueClaims

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

section
variable {M : Set B.Form} {m : ℕ} {π : Fin m → B.Form} {S : Finset (Fin m)} {mt : Fin m → Option (Fin m)}
  {bb a : Fr mt}
variable (h : Hy W c i M π S mt bb a)
include h

theorem F'_eq : (Finset.univ.filter fun j => Function.update mt bb.1 (some a.1) j = none) =
    (Finset.univ.filter fun j => mt j = none).erase bb.1 := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, mt'_none]
  tauto

theorem K'_eq (j : Fin m) (hj : j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1) :
    Kx W c i π (Function.update mt bb.1 (some a.1)) j = Kx W c i π mt j := by
  have hja := Finset.ne_of_mem_erase hj
  have hj2 := Finset.mem_of_mem_erase hj
  have hjb := Finset.ne_of_mem_erase hj2
  have h2 : mt j = none := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj2)).2
  have h1 : Function.update mt bb.1 (some a.1) j = none := (mt'_none bb a j).2 ⟨h2, hjb⟩
  unfold Kx
  rw [dif_pos h1, dif_pos h2]
  exact kind_new_other h.E bb a h.ha j h1 h2 hja

theorem K'_a : Kx W c i π (Function.update mt bb.1 (some a.1)) a.1 =
    .inr (π a.1, π bb.1, zc W c i (π a.1) (π bb.1)) := by
  have h1 : Function.update mt bb.1 (some a.1) a.1 = none := (mt'_none bb a a.1).2 ⟨a.2, val_ne_of_simplePole_indices h⟩
  unfold Kx
  rw [dif_pos h1]
  exact kind_new_a h.E bb a h.ha h.hz h1

theorem new_eq {Φ : List (Ptc B) → ℂ} {b : ℝ} (hΦ : IsSymmetricBoundedOnStrip W c i Φ b) (t : OtherUnmatchedIndex bb → ℝ) :
    MatchingStateIntegrand W c i (fun l => Φ (l.flatMap kindPointMembers)) π (Function.update mt bb.1 (some a.1)) (fun d => P W i S bb t d.1) =
      IntegrandTimesSimpleZero W c i (fun l => Φ (l.flatMap kindPointMembers)) π S bb a t (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) *
        (deriv (W.DD (π a.1) (π bb.1)) (zc W c i (π a.1) (π bb.1)))⁻¹ := by
  rw [Ig_eq_prod_weight_mul _ π _ _ (P W i S bb t) (fun _ => rfl)]
  rw [F'_eq h]
  have hsymN : ∀ j ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1,
      pfG W 0 (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j)
        (Kx W c i π (Function.update mt bb.1 (some a.1)) a.1, P W i S bb t a.1) =
      pfG W 0 (Kx W c i π (Function.update mt bb.1 (some a.1)) a.1, P W i S bb t a.1)
        (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j) := by
    intro j hj
    by_cases hja : j = a.1
    · subst hja; rfl
    · refine groupPairFactor_zero_symm h.ax.a4 h.hS ?_ ?_
      · rw [K'_eq h j (Finset.mem_erase.2 ⟨hja, hj⟩)]
        exact rank_le_and_abs_re_le_of_mem_unmatched h t j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2
      · rw [K'_a h]; exact rank_le_and_abs_re_le_of_mem_double h t
  have hsymO : ∀ j ∈ (Finset.univ.filter fun j => mt j = none).erase bb.1,
      pfG W 0 (Kx W c i π mt j, P W i S bb t j) (Kx W c i π mt a.1, P W i S bb t a.1) =
      pfG W 0 (Kx W c i π mt a.1, P W i S bb t a.1) (Kx W c i π mt j, P W i S bb t j) := fun j hj =>
    groupPairFactor_zero_symm h.ax.a4 h.hS (rank_le_and_abs_re_le_of_mem_unmatched h t j (Finset.mem_filter.1 (Finset.mem_of_mem_erase hj)).2)
      (rank_le_and_abs_re_le_of_mem_unmatched h t a.1 a.2)
  rw [PP_eq_PP_erase_mul_prod _ _ a.1 (a_mem h) hsymN]
  unfold IntegrandTimesSimpleZero
  rw [PP_eq_PP_erase_mul_prod _ _ a.1 (a_mem h) hsymO]
  rw [pairProduct_congr₂ _ _ (fun j k => pfG W 0 (Kx W c i π mt j, P W i S bb t j) (Kx W c i π mt k, P W i S bb t k))
    fun j hj k hk => by rw [K'_eq h j hj, K'_eq h k hk]]
  rw [← Finset.mul_prod_erase _ (fun j => wt W c i (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j))
    (a_mem h), ← Finset.mul_prod_erase _ (fun j => wt W c i (Kx W c i π mt j, P W i S bb t j)) (a_mem h)]
  have hP1 : ∏ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
      pfG W 0 (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j)
        (Kx W c i π (Function.update mt bb.1 (some a.1)) a.1, P W i S bb t a.1) =
      ∏ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
        (pfG W 0 (Kx W c i π mt j, P W i S bb t j) (Kx W c i π mt a.1, P W i S bb t a.1) *
        pfG W 0 (Kx W c i π mt j, P W i S bb t j) (.inl (π bb.1), P W i S bb t a.1 - zc W c i (π a.1) (π bb.1))) :=
    Finset.prod_congr rfl fun j hj => by rw [K'_eq h j hj, K'_a h, groupPairFactor_inr_eq_mul, Kx_a_eq_inl h]
  have hW1 : ∏ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
      wt W c i (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j) =
      ∏ j ∈ ((Finset.univ.filter fun j => mt j = none).erase bb.1).erase a.1,
        wt W c i (Kx W c i π mt j, P W i S bb t j) :=
    Finset.prod_congr rfl fun j hj => by rw [K'_eq h j hj]
  rw [hP1, hW1, K'_a h, wt_double h t, Kx_a_eq_inl h, Finset.prod_mul_distrib]
  have hperm : (((((Finset.univ : Finset (Fr (Function.update mt bb.1 (some a.1)))).sort).map
      fun d => (Kx W c i π (Function.update mt bb.1 (some a.1)) d.1, P W i S bb t d.1)).flatMap kindPointMembers)).Perm
      ((((Finset.univ : Finset (Fr mt)).sort).map fun d => (Kx W c i π mt d.1,
        Y W i S bb t (P W i S bb t a.1 - zc W c i (π a.1) (π bb.1)) d.1)).flatMap kindPointMembers) := by
    rw [← Multiset.coe_eq_coe, list_perm h, coe_flatMap_members_eq_sum (fun j => Function.update mt bb.1 (some a.1) j = none)
        (fun j => (Kx W c i π (Function.update mt bb.1 (some a.1)) j, P W i S bb t j)), F'_eq h,
      ← Finset.add_sum_erase _ _ (a_mem h), ← Finset.add_sum_erase _ _ (a_mem h), K'_a h, Kx_a_eq_inl h,
      Finset.sum_congr rfl fun j hj => by rw [K'_eq h j hj]]
    simp only [kindPointMembers, Multiset.coe_singleton, ← Multiset.cons_coe, Multiset.singleton_add, Multiset.coe_nil]
    rw [Multiset.cons_swap]
    simp
  rw [hΦ.1 _ _ hperm]
  ring

end
end ArtinGaloisProofs.ContourResidueLimit
