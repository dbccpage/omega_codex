import Gln.ArtinConjecture.GaloisFields.Statements.Orbits.IntegralSupport
set_option autoImplicit false
open Matrix
open scoped Classical
namespace ArtinGaloisProofs.CayleySupport
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8 ArtinGalois.AutomorphicHeckeAnalysis.Fg

variable {K : Type} [Field K] {n : ℕ}

theorem unitUpperTriangular_apply_of_gt (b : QL.Tri n → K) {i j : Fin n} (h : j < i) : QL.uT0 b i j = 0 := by
  have h1 : i ≠ j := ne_of_gt h
  have h2 : ¬ i < j := not_lt.2 h.le
  simp [QL.uT0, h1, h2]

theorem unitUpperTriangular_apply_diag (b : QL.Tri n → K) (i : Fin n) : QL.uT0 b i i = 1 := by
  simp [QL.uT0]

theorem unitUpperTriangular_apply_of_lt (b : QL.Tri n → K) {i j : Fin n} (h : i < j) : QL.uT0 b i j = b ⟨(i, j), h⟩ := by
  have h1 : i ≠ j := ne_of_lt h
  simp [QL.uT0, h1, h]

theorem isUnit_det_unitUpperTriangular (b : QL.Tri n → K) : IsUnit (QL.uT0 b).det := by
  have : (QL.uT0 b).BlockTriangular id := fun i j h => unitUpperTriangular_apply_of_gt b h
  rw [Matrix.det_of_upperTriangular this]
  simp [unitUpperTriangular_apply_diag]

theorem row (y : QL.Tri n → K) (i j : Fin n) :
    QL.uT0 (-y) i j = ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) i j +
      ∑ l ∈ Finset.Ioi i, QL.uT0 y i l * ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) l j := by
  have h : QL.uT0 (-y) = QL.uT0 y * ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) :=
    (Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_unitUpperTriangular y)).symm
  conv_lhs => rw [h, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.Ici i)), ← Finset.Ioi_insert i,
    Finset.sum_insert (by simp), unitUpperTriangular_apply_diag, one_mul]
  intro l _ hl
  rw [unitUpperTriangular_apply_of_gt y (by simpa using hl), zero_mul]

theorem low (y : QL.Tri n → K) : ∀ i j : Fin n, j < i → ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) i j = 0 := by
  intro i
  induction' hm : n - i.val using Nat.strong_induction_on with m ih generalizing i
  intro j hj
  have h := row y i j
  rw [unitUpperTriangular_apply_of_gt _ hj, Finset.sum_eq_zero, add_zero] at h
  · exact h.symm
  · intro l hl
    have hil : i < l := Finset.mem_Ioi.1 hl
    rw [ih (n - l.val) (by omega) l rfl j (hj.trans hil), mul_zero]

theorem diag (y : QL.Tri n → K) (i : Fin n) : ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) i i = 1 := by
  have h := row y i i
  rw [unitUpperTriangular_apply_diag, Finset.sum_eq_zero, add_zero] at h
  · exact h.symm
  · intro l hl
    rw [low y l i (Finset.mem_Ioi.1 hl), mul_zero]

theorem inv_diag (y : QL.Tri n → K) (z : K) (hz : z ≠ 0) (i : Fin n) :
    (z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y)))⁻¹ i i = z⁻¹ := by
  have h : (z • ((QL.uT0 y)⁻¹ * QL.uT0 (-y)))⁻¹ = z⁻¹ • ((QL.uT0 (-y))⁻¹ * QL.uT0 y) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_det_unitUpperTriangular _), Matrix.nonsing_inv_mul _ (isUnit_det_unitUpperTriangular _)]
  have h2 := diag (-y) i
  rw [neg_neg] at h2
  rw [h, Matrix.smul_apply, h2, smul_eq_mul, mul_one]

theorem integral {L : Type} [NormedField L] [IsUltrametricDist L] (y : QL.Tri n → L) (h2 : ‖(2 : L)‖ = 1)
    (hM : ∀ i j, ‖((QL.uT0 y)⁻¹ * QL.uT0 (-y)) i j‖ ≤ 1) :
    ∀ p : QL.Tri n, ‖y p‖ ≤ 1 := by
  intro p
  induction' hm : p.1.2.val - p.1.1.val using Nat.strong_induction_on with m ih generalizing p
  obtain ⟨⟨i, j⟩, hij⟩ := p
  change j.val - i.val = m at hm
  have hij' : i < j := hij
  have h := row y i j
  rw [unitUpperTriangular_apply_of_lt _ hij', ← Finset.add_sum_erase _ _ (Finset.mem_Ioi.2 hij'), unitUpperTriangular_apply_of_lt y hij', diag, mul_one,
    Pi.neg_apply] at h
  have hs : ‖∑ l ∈ (Finset.Ioi i).erase j, QL.uT0 y i l * ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) l j‖ ≤ 1 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun l hl => ?_
    obtain ⟨hlj, hl⟩ := Finset.mem_erase.1 hl
    have hil : i < l := Finset.mem_Ioi.1 hl
    rcases lt_or_gt_of_ne hlj with hc | hc
    · rw [norm_mul, unitUpperTriangular_apply_of_lt y hil]
      exact mul_le_one₀ (ih (l.val - i.val) (by omega) ⟨(i, l), hil⟩ rfl) (norm_nonneg _) (hM l j)
    · rw [low y l j hc, mul_zero, norm_zero]
      exact zero_le_one
  have he : 2 * y ⟨(i, j), hij⟩ = -(((QL.uT0 y)⁻¹ * QL.uT0 (-y)) i j +
      ∑ l ∈ (Finset.Ioi i).erase j, QL.uT0 y i l * ((QL.uT0 y)⁻¹ * QL.uT0 (-y)) l j) := by
    linear_combination -h
  have hn := congrArg norm he
  rw [norm_mul, h2, one_mul, norm_neg] at hn
  rw [hn]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hM i j) hs)

end ArtinGaloisProofs.CayleySupport
