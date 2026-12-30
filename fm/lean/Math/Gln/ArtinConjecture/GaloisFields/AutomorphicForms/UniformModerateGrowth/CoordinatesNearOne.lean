import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UniformModerateGrowth.ProductDerivative
set_option autoImplicit false
open Filter Topology Set Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {r : ℕ}
def BasisExponential (b : I0 r) (τ : I0 r → ℝ) : Matrix (Fin r) (Fin r) ℂ := NormedSpace.exp ((τ b) • RealBasisMatrix b)
def PhL (L : List (I0 r)) (τ : I0 r → ℝ) : Matrix (Fin r) (Fin r) ℂ := L.foldr (fun b p => p * BasisExponential b τ) 1
theorem Em_strict (b : I0 r) : HasStrictFDerivAt (BasisExponential b)
    (((1 : ℝ →L[ℝ] ℝ).smulRight (NormedSpace.exp ((0:ℝ) • RealBasisMatrix b) * RealBasisMatrix b)).comp (ContinuousLinearMap.proj b)) 0 := by
  have h1 := (hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (RealBasisMatrix b) (0 : ℝ)).hasStrictFDerivAt
  have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I0 r => ℝ) b).hasStrictFDerivAt (x := 0)
  exact h1.comp (0 : I0 r → ℝ) h2
theorem Em_zero (b : I0 r) : BasisExponential b 0 = 1 := by simp [BasisExponential]
theorem matrixExpProduct_zero (L : List (I0 r)) : PhL L 0 = 1 := by
  induction L with
  | nil => rfl
  | cons b L ih => simp only [PhL, List.foldr_cons] at ih ⊢; rw [ih, Em_zero, mul_one]
theorem hasStrictFDerivAt_matrixExpProduct (L : List (I0 r)) : ∃ D : (I0 r → ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℂ, HasStrictFDerivAt (PhL L) D 0 ∧ ∀ τ, D τ = (L.map fun b => τ b • RealBasisMatrix b).sum := by
  induction L with
  | nil => exact ⟨0, hasStrictFDerivAt_const _ _, fun τ => by simp⟩
  | cons b L ih =>
    obtain ⟨D, hD, hD'⟩ := ih
    have h := hD.mul' (Em_strict b)
    refine ⟨_, h, fun τ => ?_⟩
    rw [matrixExpProduct_zero, Em_zero]
    show (1 : Matrix (Fin r) (Fin r) ℂ) • ((τ b) • (NormedSpace.exp ((0:ℝ) • RealBasisMatrix b) * RealBasisMatrix b)) +
      MulOpposite.op (1 : Matrix (Fin r) (Fin r) ℂ) • D τ = _
    rw [hD', one_smul, MulOpposite.op_one, one_smul, zero_smul, NormedSpace.exp_zero, one_mul, List.map_cons,
      List.sum_cons]
theorem sum_smul_realBasisMatrix_apply (τ : I0 r → ℝ) (i j : Fin r) :
    (∑ b : I0 r, τ b • RealBasisMatrix b) i j = ((τ (i, j, false) : ℝ) : ℂ) + (τ (i, j, true) : ℂ) * Complex.I := by
  rw [Matrix.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single i, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [RealBasisMatrix, Complex.real_smul]; ring
  · intro b _ hb; simp [RealBasisMatrix, hb]
  · simp
  · intro a _ ha; simp [RealBasisMatrix, ha]
  · simp

def realImagCoordinates (M : Matrix (Fin r) (Fin r) ℂ) : I0 r → ℝ :=
  fun b => if b.2.2 = true then (M b.1 b.2.1).im else (M b.1 b.2.1).re

def LcL : (I0 r → ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℂ where
  toFun τ := ∑ b : I0 r, τ b • RealBasisMatrix b
  map_add' τ σ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c τ := by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum]
  invFun := realImagCoordinates
  left_inv τ := by
    funext ⟨i, j, β⟩
    cases β <;> simp [realImagCoordinates, sum_smul_realBasisMatrix_apply]
  right_inv M := by
    ext i j
    show (∑ b : I0 r, realImagCoordinates M b • RealBasisMatrix b) i j = M i j
    rw [sum_smul_realBasisMatrix_apply]
    simp [realImagCoordinates, Complex.re_add_im]

def RealCoordinateEquiv (r : ℕ) : (I0 r → ℝ) ≃L[ℝ] Matrix (Fin r) (Fin r) ℂ := (LcL (r := r)).toContinuousLinearEquiv

theorem Lc_apply (τ : I0 r → ℝ) : RealCoordinateEquiv r τ = ∑ b : I0 r, τ b • RealBasisMatrix b := rfl
theorem Lc_symm_apply (M : Matrix (Fin r) (Fin r) ℂ) : (RealCoordinateEquiv r).symm M = realImagCoordinates M := rfl

def lI (r : ℕ) : List (I0 r) := (Finset.univ : Finset (I0 r)).toList

theorem Phi_strict (r : ℕ) : HasStrictFDerivAt (PhL (lI r)) ((RealCoordinateEquiv r : (I0 r → ℝ) →L[ℝ] Matrix (Fin r) (Fin r) ℂ)) 0 := by
  obtain ⟨D, hD, hD'⟩ := hasStrictFDerivAt_matrixExpProduct (lI r)
  convert hD using 1
  refine ContinuousLinearMap.ext fun τ => ?_
  rw [hD', lI, Finset.sum_map_toList]
  rfl

def psi (r : ℕ) : Matrix (Fin r) (Fin r) ℂ → I0 r → ℝ := (Phi_strict r).localInverse _ _ _

theorem psi_strict (r : ℕ) :
    HasStrictFDerivAt (psi r) ((RealCoordinateEquiv r).symm : Matrix (Fin r) (Fin r) ℂ →L[ℝ] (I0 r → ℝ)) 1 := by
  have := (Phi_strict r).to_localInverse
  rw [matrixExpProduct_zero] at this
  exact this

theorem psi_one (r : ℕ) : psi r 1 = 0 := by
  have := (Phi_strict r).localInverse_apply_image
  rw [matrixExpProduct_zero] at this
  exact this

theorem psi_right (r : ℕ) : ∀ᶠ m in 𝓝 (1 : Matrix (Fin r) (Fin r) ℂ), PhL (lI r) (psi r m) = m := by
  have := (Phi_strict r).eventually_right_inverse
  rw [matrixExpProduct_zero] at this
  exact this

theorem ent_le (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) : ‖A i j‖ ≤ ‖A‖ := by
  have h1 : ‖A i j‖₊ ≤ ∑ j', ‖A i j'‖₊ :=
    Finset.single_le_sum (f := fun j' => ‖A i j'‖₊) (fun _ _ => zero_le) (Finset.mem_univ j)
  have h2 : ∑ j', ‖A i j'‖₊ ≤ Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ :=
    Finset.le_sup (f := fun i => ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  have h3 := Matrix.linfty_opNorm_def A
  calc ‖A i j‖ ≤ ((Finset.univ.sup fun i => ∑ j, ‖A i j‖₊ : NNReal) : ℝ) := by exact_mod_cast h1.trans h2
    _ = ‖A‖ := h3.symm

theorem norm_realCoordinateEquiv_symm_le (M : Matrix (Fin r) (Fin r) ℂ) : ‖(RealCoordinateEquiv r).symm M‖ ≤ ‖M‖ := by
  rw [Lc_symm_apply]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => ?_
  simp only [realImagCoordinates, Real.norm_eq_abs]
  split_ifs
  · exact (Complex.abs_im_le_norm _).trans (ent_le M _ _)
  · exact (Complex.abs_re_le_norm _).trans (ent_le M _ _)

theorem psi_bd (r : ℕ) : ∃ δ > 0, ∀ m : Matrix (Fin r) (Fin r) ℂ, ‖m - 1‖ < δ →
    PhL (lI r) (psi r m) = m ∧ ‖psi r m‖ ≤ 2 * ‖m - 1‖ := by
  have h2 := (psi_strict r).hasFDerivAt.isLittleO.def one_pos
  obtain ⟨δ1, hδ1, H1⟩ := Metric.eventually_nhds_iff.1 h2
  obtain ⟨δ2, hδ2, H2⟩ := Metric.eventually_nhds_iff.1 (psi_right r)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun m hm => ⟨H2 ?_, ?_⟩⟩
  · rw [dist_eq_norm]; exact lt_of_lt_of_le hm (min_le_right _ _)
  · have := H1 (y := m) (by rw [dist_eq_norm]; exact lt_of_lt_of_le hm (min_le_left _ _))
    rw [psi_one, sub_zero] at this
    calc ‖psi r m‖ = ‖(psi r m - (RealCoordinateEquiv r).symm (m - 1)) + (RealCoordinateEquiv r).symm (m - 1)‖ := by rw [sub_add_cancel]
      _ ≤ 1 * ‖m - 1‖ + ‖m - 1‖ := norm_add_le_of_le this (norm_realCoordinateEquiv_symm_le _)
      _ = _ := by ring

end ArtinGaloisProofs.ArchimedeanOneParameterSmoothness
