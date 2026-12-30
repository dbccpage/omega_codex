import Gln.ForMathlib.Analysis.WeylIntegration.Coords

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal Real Nat ComplexConjugate

noncomputable section

namespace Science.WeylIntegration

variable {n : ℕ}

theorem coe_cayley (H : Herm n) : (cayley H : Mat n) = cayleyMat (H : Mat n) := rfl

theorem continuous_cayley : Continuous (cayley (n := n)) := by
  refine Continuous.subtype_mk ?_ _
  unfold cayleyMat SymmetricSpaces.cayley
  refine Continuous.mul (by fun_prop) ?_
  have hc : Continuous fun H : Herm n => (1 - Complex.I • (H : Mat n)) := by fun_prop
  simp only [inv_def, Ring.inverse_eq_inv']
  exact (hc.matrix_det.inv₀ det_one_sub_ne_zero).smul hc.matrix_adjugate

theorem one_add_cayley (H : Herm n) :
    1 + (cayley H : Mat n) = (2 : ℂ) • (1 - Complex.I • (H : Mat n))⁻¹ := by
  have hB := (det_one_sub_ne_zero H).isUnit
  rw [coe_cayley, cayleyMat, SymmetricSpaces.cayley]
  conv_lhs => enter [1]; rw [← mul_nonsing_inv _ hB]
  rw [← add_mul, sub_add_add_cancel, add_mul, one_mul, two_smul]

private theorem one_sub_cayley (H : Herm n) :
    1 - (cayley H : Mat n) =
      ((-2 * Complex.I) • (H : Mat n)) * (1 - Complex.I • (H : Mat n))⁻¹ := by
  have hB := (det_one_sub_ne_zero H).isUnit
  rw [coe_cayley, cayleyMat, SymmetricSpaces.cayley]
  conv_lhs => enter [1]; rw [← mul_nonsing_inv _ hB]
  rw [← sub_mul]
  congr 1
  module

theorem det_one_add_cayley_ne_zero (H : Herm n) : (1 + (cayley H : Mat n)).det ≠ 0 := by
  rw [one_add_cayley, det_smul, det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (inv_ne_zero (det_one_sub_ne_zero H))

private theorem cayleyInvMat_cayley (H : Herm n) : cayleyInvMat (cayley H : Mat n) = H := by
  have hB := (det_one_sub_ne_zero H).isUnit
  have hinv : (1 + (cayley H : Mat n))⁻¹ = (2⁻¹ : ℂ) • (1 - Complex.I • (H : Mat n)) := by
    apply inv_eq_right_inv
    rw [one_add_cayley, smul_mul_smul_comm, nonsing_inv_mul _ hB]
    simp
  rw [cayleyInvMat, hinv, one_sub_cayley, mul_smul_comm, mul_assoc, nonsing_inv_mul _ hB, mul_one,
    smul_smul, smul_smul]
  have : Complex.I * 2⁻¹ * (-2 * Complex.I) = 1 := by
    linear_combination (-1 : ℂ) * Complex.I_mul_I
  rw [this, one_smul]

theorem cayley_injective : Function.Injective (cayley (n := n)) := by
  intro H K h
  apply Subtype.ext
  rw [← cayleyInvMat_cayley H, h, cayleyInvMat_cayley]

theorem isHermitian_cayleyInvMat (U : unitaryGroup (Fin n) ℂ) (hU : (1 + (U : Mat n)).det ≠ 0) :
    (cayleyInvMat (U : Mat n)).IsHermitian := by
  have hu := hU.isUnit
  have h1 : star (U : Mat n) * U = 1 := U.2.1
  have hu' : IsUnit (star (1 + (U : Mat n))).det := by
    rw [star_eq_conjTranspose, det_conjTranspose]; exact hu.star
  change star _ = _
  rw [cayleyInvMat, star_smul, star_mul, star_eq_conjTranspose (_⁻¹), conjTranspose_nonsing_inv,
    ← star_eq_conjTranspose]
  have key : star (1 - (U : Mat n)) * (1 + U) = -(star (1 + (U : Mat n)) * (1 - U)) := by
    simp only [star_add, star_sub, star_one, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one,
      h1]
    abel
  have : (star (1 + (U : Mat n)))⁻¹ * star (1 - (U : Mat n)) = -((1 - (U : Mat n)) * (1 + (U : Mat n))⁻¹) := by
    calc _ = (star (1 + (U : Mat n)))⁻¹ * (star (1 - (U : Mat n)) * (1 + (U : Mat n))) * (1 + (U : Mat n))⁻¹ := by
          rw [mul_assoc, mul_assoc, mul_nonsing_inv _ hu, mul_one]
      _ = _ := by
          rw [key, mul_neg, ← mul_assoc, nonsing_inv_mul _ hu', one_mul, neg_mul]
  rw [this]
  simp

theorem cayleyMat_cayleyInvMat (U : unitaryGroup (Fin n) ℂ) (hU : (1 + (U : Mat n)).det ≠ 0) :
    cayleyMat (cayleyInvMat (U : Mat n)) = U := by
  have hu := hU.isUnit
  have hI : ∀ X : Mat n, Complex.I • Complex.I • X = -X := fun X => by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have h1 : 1 - Complex.I • cayleyInvMat (U : Mat n) = (2 : ℂ) • (1 + (U : Mat n))⁻¹ := by
    rw [cayleyInvMat, hI, sub_neg_eq_add]
    conv_lhs => enter [1]; rw [← mul_nonsing_inv _ hu]
    rw [← add_mul, ← smul_one_mul]
    congr 1
    rw [two_smul]; abel
  have h2 : 1 + Complex.I • cayleyInvMat (U : Mat n) =
      ((2 : ℂ) • (U : Mat n)) * (1 + (U : Mat n))⁻¹ := by
    rw [cayleyInvMat, hI, ← sub_eq_add_neg]
    conv_lhs => enter [1]; rw [← mul_nonsing_inv _ hu]
    rw [← sub_mul]
    congr 1
    rw [two_smul]; abel
  have h3 : ((2 : ℂ) • (1 + (U : Mat n))⁻¹)⁻¹ = (2⁻¹ : ℂ) • (1 + (U : Mat n)) := by
    apply inv_eq_right_inv
    rw [smul_mul_smul_comm, nonsing_inv_mul _ hu]
    simp
  rw [cayleyMat, SymmetricSpaces.cayley, h1, h2, h3, mul_smul_comm, mul_assoc, nonsing_inv_mul _ hu, mul_one, smul_smul]
  simp

theorem mem_range_cayley (U : unitaryGroup (Fin n) ℂ) :
    U ∈ Set.range (cayley (n := n)) ↔ (1 + (U : Mat n)).det ≠ 0 := by
  constructor
  · rintro ⟨H, rfl⟩; exact det_one_add_cayley_ne_zero H
  · intro hU
    exact ⟨⟨cayleyInvMat (U : Mat n), isHermitian_cayleyInvMat U hU⟩,
      Subtype.ext (cayleyMat_cayleyInvMat U hU)⟩

theorem cayley_hermConj (U : unitaryGroup (Fin n) ℂ) (H : Herm n) :
    cayley (hermConj U H) = U * cayley H * U⁻¹ := by
  apply Subtype.ext
  have h1 : star (U : Mat n) * U = 1 := U.2.1
  have h2 : (U : Mat n) * star (U : Mat n) = 1 := U.2.2
  have hB := (det_one_sub_ne_zero H).isUnit
  change cayleyMat ((U : Mat n) * (H : Mat n) * star (U : Mat n)) =
    (U : Mat n) * cayleyMat (H : Mat n) * star (U : Mat n)
  have e1 : 1 + Complex.I • ((U : Mat n) * (H : Mat n) * star (U : Mat n)) =
      (U : Mat n) * (1 + Complex.I • (H : Mat n)) * star (U : Mat n) := by
    simp [mul_add, add_mul, h2]
  have e2 : 1 - Complex.I • ((U : Mat n) * (H : Mat n) * star (U : Mat n)) =
      (U : Mat n) * (1 - Complex.I • (H : Mat n)) * star (U : Mat n) := by
    simp [mul_sub, sub_mul, h2]
  have e3 : ((U : Mat n) * (1 - Complex.I • (H : Mat n)) * star (U : Mat n))⁻¹ =
      (U : Mat n) * (1 - Complex.I • (H : Mat n))⁻¹ * star (U : Mat n) := by
    apply inv_eq_right_inv
    simp only [mul_assoc]
    rw [← mul_assoc (star (U : Mat n)), h1, one_mul, ← mul_assoc (1 - _), mul_nonsing_inv _ hB,
      one_mul, h2]
  rw [cayleyMat, cayleyMat, SymmetricSpaces.cayley, SymmetricSpaces.cayley, e1, e2, e3]
  simp only [mul_assoc]
  rw [← mul_assoc (star (U : Mat n)), h1, one_mul]

private theorem exp_two_arctan_mul (x : ℝ) :
    Complex.exp ((2 * Real.arctan x : ℝ) * Complex.I) * (1 - Complex.I * x) =
      1 + Complex.I * x := by
  have hc := Real.cos_arctan_pos x
  have ht : Real.sin (Real.arctan x) = x * Real.cos (Real.arctan x) := by
    have := Real.tan_arctan x
    rw [Real.tan_eq_sin_div_cos, div_eq_iff hc.ne'] at this
    exact this
  have h1 := Real.sin_sq_add_cos_sq (Real.arctan x)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_two_mul,
    Real.sin_two_mul]
  rw [ht] at h1 ⊢
  generalize Real.cos (Real.arctan x) = c at *
  apply Complex.ext
  · simp [pow_two]; nlinarith
  · simp [pow_two]; ring

theorem cayley_hermDiag (x : Fin n → ℝ) :
    cayley (hermDiag x) = diagU fun i => Circle.exp (2 * Real.arctan (x i)) := by
  apply Subtype.ext
  have hB := (det_one_sub_ne_zero (hermDiag x)).isUnit
  rw [coe_cayley, cayleyMat, SymmetricSpaces.cayley]
  suffices h : (diagU fun i => Circle.exp (2 * Real.arctan (x i))).1 *
      (1 - Complex.I • (hermDiag x : Mat n)) = 1 + Complex.I • (hermDiag x : Mat n) by
    rw [← h, mul_assoc, mul_nonsing_inv _ hB, mul_one]
  change diagonal _ * ((1 : Mat n) - Complex.I • diagonal _) = (1 : Mat n) + Complex.I • diagonal _
  rw [← diagonal_one, ← diagonal_smul, diagonal_sub, diagonal_add, diagonal_mul_diagonal]
  congr 1
  funext i
  simpa using exp_two_arctan_mul (x i)

end Science.WeylIntegration
