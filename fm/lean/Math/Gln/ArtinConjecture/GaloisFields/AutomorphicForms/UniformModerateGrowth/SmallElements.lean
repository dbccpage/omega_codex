import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.TranslateError
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {W : Type} [Fintype W] [DecidableEq W] {r : ℕ}

def IsNearOne (ε : ℝ) (y : ComplexGLProduct W r) : Prop := ∀ w i j,
  ‖(((y w : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) - 1) i j‖ ≤ ε ∧
  ‖((((y w)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) - 1) i j‖ ≤ ε

theorem op_le (A : Matrix (Fin r) (Fin r) ℂ) (ε : ℝ) (hε : 0 ≤ ε) (hA : ∀ i j, ‖A i j‖ ≤ ε) : ‖A‖ ≤ r * ε := by
  have h := Matrix.linfty_opNorm_def A
  have : (Finset.univ.sup fun i => ∑ j, ‖A i j‖₊) ≤ (⟨r * ε, by positivity⟩ : NNReal) :=
    Finset.sup_le fun i _ => NNReal.coe_le_coe.1 (by
      show ((∑ j, ‖A i j‖₊ : NNReal) : ℝ) ≤ r * ε
      push_cast
      calc ∑ j, ‖A i j‖ ≤ ∑ _j : Fin r, ε := Finset.sum_le_sum fun j _ => hA i j
        _ = r * ε := by simp)
  calc ‖A‖ = ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : NNReal) : ℝ) := h
    _ ≤ r * ε := by exact_mod_cast this

theorem crd_Xm_eq_ite (p q : I0 r) : realImagCoordinates (RealBasisMatrix p) q = if q = p then 1 else 0 := by
  obtain ⟨i, j, β⟩ := p
  obtain ⟨i', j', β'⟩ := q
  cases β <;> cases β' <;> by_cases h1 : i = i' <;> by_cases h2 : j = j' <;>
    simp [realImagCoordinates, RealBasisMatrix, h1, h2, eq_comm]

theorem realCoordinate_sub (M N : Matrix (Fin r) (Fin r) ℂ) (q : I0 r) : realImagCoordinates (M - N) q = realImagCoordinates M q - realImagCoordinates N q := by
  simp only [realImagCoordinates]; split_ifs <;> simp

theorem abs_crd_le_norm (M : Matrix (Fin r) (Fin r) ℂ) (q : I0 r) : |realImagCoordinates M q| ≤ ‖M‖ := by
  have := (norm_le_pi_norm ((RealCoordinateEquiv r).symm M) q).trans (norm_realCoordinateEquiv_symm_le M)
  rwa [Lc_symm_apply, Real.norm_eq_abs] at this

theorem norm_Xm_le (p : I0 r) : ‖RealBasisMatrix p‖ ≤ r * 1 :=
  op_le _ 1 zero_le_one fun i j => by
    simp only [RealBasisMatrix, Matrix.single_apply]
    split_ifs <;> simp

theorem ad_bd (ε : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (y : ComplexGLProduct W r) (hy : IsNearOne ε y) (a : W × I0 r) :
    ∑ q : I0 r, |AdjointCoordinates₃ y a q - (if q = a.2 then 1 else 0)| ≤
      Fintype.card (I0 r) * ((2 * r ^ 3 + r ^ 2) * ε) := by
  set U : Matrix (Fin r) (Fin r) ℂ := (((y a.1)⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  set V : Matrix (Fin r) (Fin r) ℂ := ((y a.1 : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ)
  have hU : ‖U - 1‖ ≤ r * ε := op_le _ ε hε fun i j => (hy a.1 i j).2
  have hV : ‖V - 1‖ ≤ r * ε := op_le _ ε hε fun i j => (hy a.1 i j).1
  have h1 : ‖(1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ r * 1 :=
    op_le _ 1 zero_le_one fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
  have hVn : ‖V‖ ≤ r * 1 + r * ε := by
    calc ‖V‖ = ‖1 + (V - 1)‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le_of_le h1 hV
  have hX := norm_Xm_le (r := r) a.2
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have key : ‖U * RealBasisMatrix a.2 * V - RealBasisMatrix a.2‖ ≤ (2 * r ^ 3 + r ^ 2) * ε := by
    have e : U * RealBasisMatrix a.2 * V - RealBasisMatrix a.2 = (U - 1) * RealBasisMatrix a.2 * V + RealBasisMatrix a.2 * (V - 1) := by noncomm_ring
    rw [e]
    calc _ ≤ ‖U - 1‖ * ‖RealBasisMatrix a.2‖ * ‖V‖ + ‖RealBasisMatrix a.2‖ * ‖V - 1‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))) (norm_mul_le _ _))
      _ ≤ (r * ε) * (r * 1) * (r * 1 + r * ε) + (r * 1) * (r * ε) := by
          gcongr
      _ ≤ (2 * r ^ 3 + r ^ 2) * ε := by
          have : r * ε ≤ r * 1 := mul_le_mul_of_nonneg_left hε1 hr
          nlinarith [mul_nonneg hr hε, mul_nonneg (mul_nonneg hr hr) (mul_nonneg hr hε)]
  calc _ ≤ ∑ _q : I0 r, (2 * r ^ 3 + r ^ 2) * ε := Finset.sum_le_sum fun q _ => by
        rw [AdjointCoordinates₃, ← crd_Xm_eq_ite a.2 q, ← realCoordinate_sub]
        exact (abs_crd_le_norm _ q).trans key
    _ = _ := by simp

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
