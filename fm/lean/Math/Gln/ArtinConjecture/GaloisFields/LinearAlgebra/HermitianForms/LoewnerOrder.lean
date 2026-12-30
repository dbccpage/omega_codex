import Mathlib.Analysis.CStarAlgebra.Matrix
import Gln.ForMathlib.Compatibility.Lemmas
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
set_option autoImplicit false
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ArtinGaloisProofs.FineTriangulationFan

theorem inv_anti {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have h : A ≤ B := hAB
  have hB : B.PosDef := (IsStrictlyPositive.of_le hA.isStrictlyPositive h).posDef
  have := CStarAlgebra.ringInverse_le_ringInverse h hA.isStrictlyPositive
  have e : ∀ C : Matrix n n ℂ, C.PosDef → Ring.inverse C = C⁻¹ := by
    intro C hC
    rw [Ring.inverse_of_isUnit hC.isUnit, Matrix.coe_units_inv, IsUnit.unit_spec]
  rw [e A hA, e B hB] at this
  exact this

theorem posDef_of_le {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : B.PosDef :=
  (IsStrictlyPositive.of_le hA.isStrictlyPositive (show A ≤ B from hAB)).posDef

theorem one_le_det_one_add {n : Type} [Fintype n] [DecidableEq n] {P : Matrix n n ℂ} (hP : P.PosSemidef) :
    (1 : ℝ) ≤ (det (1 + P)).re := by
  have hH : (1 + P).IsHermitian := isHermitian_one.add hP.1
  have hev : ∀ i, 1 ≤ hH.eigenvalues i := by
    intro i
    rw [hH.eigenvalues_eq]
    set v := hH.eigenvectorBasis i
    have hv : RCLike.re (star ⇑v ⬝ᵥ ⇑v) = 1 := by
      have h1 : ‖v‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq, h1, one_pow]
    have hp : 0 ≤ RCLike.re (star ⇑v ⬝ᵥ (P *ᵥ ⇑v)) := by
      have := hP.dotProduct_mulVec_nonneg ⇑v
      exact Complex.nonneg_iff.1 this |>.1
    rw [add_mulVec, one_mulVec, dotProduct_add, map_add]
    linarith
  rw [hH.det_eq_prod_eigenvalues]
  have : (∏ i, (RCLike.ofReal (hH.eigenvalues i) : ℂ)) = ((∏ i, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; rfl
  rw [this, Complex.ofReal_re]
  calc (1 : ℝ) = ∏ _i : n, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hev i)

theorem det_mono {n : Type} [Fintype n] [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosDef)
    (hAB : (B - A).PosSemidef) : (det A).re ≤ (det B).re := by
  set C := B - A
  set S := CFC.sqrt A⁻¹
  have hAi : A⁻¹.PosDef := hA.inv
  have hS0 : (0 : Matrix n n ℂ) ≤ S := CFC.sqrt_nonneg _
  have hSS : S * S = A⁻¹ := CFC.sqrt_mul_sqrt_self _ hAi.posSemidef.nonneg
  have hSh : Sᴴ = S := (IsSelfAdjoint.of_nonneg hS0).star_eq
  have hP : (S * C * S).PosSemidef := by
    have := hAB.conjTranspose_mul_mul_same S
    rwa [hSh] at this
  have hBe : B = A * (1 + S * (S * C)) := by
    rw [← Matrix.mul_assoc, hSS, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (by simpa using (isUnit_iff_isUnit_det A).1 hA.isUnit), Matrix.one_mul]
    simp [C]
  have hd : det (1 + S * (S * C)) = det (1 + S * C * S) := by
    rw [det_one_add_mul_comm]
  rw [hBe, det_mul, hd]
  have hdA : 0 < (det A).re := (Complex.pos_iff.1 hA.det_pos).1
  have hdAi : (det A).im = 0 := (Complex.pos_iff.1 hA.det_pos).2.symm
  have h1 := one_le_det_one_add hP
  have hdPi : (det (1 + S * C * S)).im = 0 := by
    have hpd : (1 + S * C * S).PosDef := posDef_of_le PosDef.one (by simpa using hP)
    exact (Complex.pos_iff.1 hpd.det_pos).2.symm
  rw [Complex.mul_re, hdAi, hdPi]
  nlinarith
end ArtinGaloisProofs.FineTriangulationFan
