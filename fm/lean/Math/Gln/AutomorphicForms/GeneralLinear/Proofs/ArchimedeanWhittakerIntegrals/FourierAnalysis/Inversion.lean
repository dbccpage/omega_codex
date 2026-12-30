import Gln.AutomorphicForms.GeneralLinear.ArchimedeanWhittakerIntegrals.SchwartzAndHaar
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.TracePairing

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanFourierInversion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.MatrixFourierTransform₃

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

def ScaledVectorCoordinateEquiv : RealEuclideanCoordinates 𝕜 ι ≃ₗ[ℝ] (ι → 𝕜) where
  toFun u a := ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u a
  invFun x := mk fun i => ((sq 𝕜 : ℝ) : 𝕜) * x i
  map_add' u v := by
    funext a; simp only [co_add, mul_add, Pi.add_apply]
  map_smul' r u := by
    funext a
    simp only [co_smul, Pi.smul_apply, RingHom.id_apply, RCLike.real_smul_eq_coe_mul]
    ring
  left_inv u := by
    apply ext_co; intro i
    simp only [co_mk]
    rw [mul_inv_cancel_left₀ sqK]
  right_inv x := by
    funext a
    simp only [co_mk]
    rw [inv_mul_cancel_left₀ sqK]

instance fd : FiniteDimensional ℝ (RealEuclideanCoordinates 𝕜 ι) := (ScaledVectorCoordinateEquiv (𝕜 := 𝕜) (ι := ι)).symm.finiteDimensional

def EuclideanToPiEquiv : RealEuclideanCoordinates 𝕜 ι ≃L[ℝ] (ι → 𝕜) := ScaledVectorCoordinateEquiv.toContinuousLinearEquiv

lemma Lc_apply (u : RealEuclideanCoordinates 𝕜 ι) (a : ι) : EuclideanToPiEquiv u a = ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u a := rfl
lemma Lc_symm (x : ι → 𝕜) (i : ι) : co (EuclideanToPiEquiv.symm x) i = ((sq 𝕜 : ℝ) : 𝕜) * x i := rfl

lemma normSq_symm (x : ι → 𝕜) : ‖EuclideanToPiEquiv.symm x‖ ^ 2 = dd 𝕜 * ∑ a, ‖x a‖ ^ 2 := by
  rw [nsq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Lc_symm, norm_mul, RCLike.norm_ofReal, abs_of_pos sq_pos, mul_pow, ← sq_mul]
  ring

def ConjCoordinateIsometry : RealEuclideanCoordinates 𝕜 ι ≃ₗᵢ[ℝ] RealEuclideanCoordinates 𝕜 ι where
  toFun u := mk fun i => conj (co u i)
  invFun u := mk fun i => conj (co u i)
  map_add' u v := by
    apply ext_co; intro i; simp only [co_mk, co_add, map_add]
  map_smul' r u := by
    apply ext_co; intro i; simp only [co_mk, co_smul, map_mul, RCLike.conj_ofReal, RingHom.id_apply]
  left_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj]
  right_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj]
  norm_map' u := by
    have h : ‖(mk fun i : ι => conj (co u i) : RealEuclideanCoordinates 𝕜 ι)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [nsq, nsq]
      simp only [co_mk, RCLike.norm_conj]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma Am_apply (u : RealEuclideanCoordinates 𝕜 ι) (i : ι) : co (ConjCoordinateIsometry u) i = conj (co u i) := rfl

lemma Am_Am (u : RealEuclideanCoordinates 𝕜 ι) : ConjCoordinateIsometry (ConjCoordinateIsometry u) = u := by
  apply ext_co; intro i; simp only [Am_apply, RCLike.conj_conj]

lemma pairing (u v : RealEuclideanCoordinates 𝕜 ι) :
    ek (∑ i, EuclideanToPiEquiv u i * EuclideanToPiEquiv v i) = Complex.exp ((2 * Real.pi * ⟪u, ConjCoordinateIsometry v⟫ : ℝ) * I) := by
  have h : (dd 𝕜 : ℝ) * RCLike.re (∑ i, EuclideanToPiEquiv u i * EuclideanToPiEquiv v i) = ⟪u, ConjCoordinateIsometry v⟫ := by
    rw [inn, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Lc_apply, Am_apply]
    rw [← map_mul, RCLike.conj_re, ← sq_mul]
    have : ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u a * (((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co v a) =
        (((sq 𝕜 * sq 𝕜)⁻¹ : ℝ) : 𝕜) * (co v a * co u a) := by
      push_cast; ring
    rw [this, RCLike.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (mul_pos sq_pos sq_pos).ne', one_mul]
  rw [ek, ← h]
  congr 1
  push_cast
  ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma gauss (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) :
    ∫ x : ι → 𝕜, Real.exp (-Real.pi * ‖EuclideanToPiEquiv.symm x‖ ^ 2) ∂(Measure.pi fun _ => μ) = 1 := by
  have := h.1
  have e : ∀ x : ι → 𝕜, Real.exp (-Real.pi * ‖EuclideanToPiEquiv.symm x‖ ^ 2) = ∏ a, Real.exp (-Real.pi * dd 𝕜 * ‖x a‖ ^ 2) := by
    intro x
    rw [normSq_symm]
    simp only [← Real.exp_sum, ← Finset.mul_sum]
    congr 1; ring
  simp only [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : ι => μ) (fun _ (y : 𝕜) => Real.exp (-Real.pi * dd 𝕜 * ‖y‖ ^ 2))]
  simp only [h.2, Finset.prod_const_one]

theorem core (μ : Measure 𝕜) (h : IsSelfDualMeasure μ) (Ψ : 𝓢(ι → 𝕜, ℂ)) : ∃ Ψ' : 𝓢(ι → 𝕜, ℂ),
    (∀ y, Ψ' y = ∫ x, Ψ x * ek (∑ i, x i * y i) ∂Measure.pi fun _ => μ) ∧
      ∀ x, ∫ y, Ψ' y * ek (∑ i, y i * x i) ∂(Measure.pi fun _ => μ) = Ψ (-x) := by
  have := h.1
  have s1 : SigmaFinite μ := inferInstance
  have j1 : (Measure.pi fun _ : ι => μ).IsAddHaarMeasure := inferInstance
  have hg := gauss (ι := ι) μ h
  have hp : ∀ u v : RealEuclideanCoordinates 𝕜 ι, (fun x y : ι → 𝕜 => ek (∑ i, x i * y i)) (EuclideanToPiEquiv u) (EuclideanToPiEquiv v) =
      Complex.exp ((2 * Real.pi * ⟪u, ConjCoordinateIsometry v⟫ : ℝ) * I) := fun u v => pairing u v
  have h1 := @GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.fourier_pair (RealEuclideanCoordinates 𝕜 ι) _ _ _ _ _ (ι → 𝕜) _ _ _ _ EuclideanToPiEquiv ConjCoordinateIsometry Am_Am
    (fun x y : ι → 𝕜 => ek (∑ i, x i * y i)) hp (Measure.pi fun _ => μ) _
  have h2 := h1 hg
  exact h2 Ψ

theorem main : St_rc → PiSchwartzFourierInversion := by
  intro _ 𝕜 _ _ _ μ h ι _ Φ
  exact core μ h Φ

end GeneralLinearForms.Proofs₂.ArchimedeanFourierInversion
