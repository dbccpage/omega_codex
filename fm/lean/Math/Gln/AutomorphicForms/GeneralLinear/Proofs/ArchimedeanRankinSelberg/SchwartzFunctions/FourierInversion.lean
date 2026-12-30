import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.SliceLemma
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.TracePairing

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.PartialFourierInversion
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.MatrixFourierTransform₃

variable {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι]

def ScaledEuclideanCoordinateEquiv : RealEuclideanCoordinates 𝕜 ι ≃ₗ[ℝ] (ι → 𝕜) where
  toFun u i := ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u i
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

instance fdE : FiniteDimensional ℝ (RealEuclideanCoordinates 𝕜 ι) := (ScaledEuclideanCoordinateEquiv (𝕜 := 𝕜) (ι := ι)).symm.finiteDimensional

def ConjPermuteIsometry (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i) : RealEuclideanCoordinates 𝕜 ι ≃ₗᵢ[ℝ] RealEuclideanCoordinates 𝕜 ι where
  toFun u := mk fun i => conj (co u (σ i))
  invFun u := mk fun i => conj (co u (σ i))
  map_add' u v := by
    apply ext_co; intro i; simp only [co_mk, co_add, map_add]
  map_smul' r u := by
    apply ext_co; intro i; simp only [co_mk, co_smul, map_mul, RCLike.conj_ofReal, RingHom.id_apply]
  left_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj, hσ]
  right_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj, hσ]
  norm_map' u := by
    have h : ‖(mk fun i : ι => conj (co u (σ i)) : RealEuclideanCoordinates 𝕜 ι)‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [nsq, nsq]
      simp only [co_mk, RCLike.norm_conj]
      exact (Equiv.mk σ σ hσ hσ).sum_comp (fun i => ‖co u i‖ ^ 2)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem gen (c : V ≃ₗ[ℝ] (ι → 𝕜)) (σ : ι → ι) (hσ : ∀ i, σ (σ i) = i) (ν : Measure V) [ν.IsAddHaarMeasure]
    (hG : ∫ x, Real.exp (-Real.pi * (dd 𝕜 * ∑ i, ‖c x i‖ ^ 2)) ∂ν = 1) (Ψ : 𝓢(V, ℂ)) :
    ∃ Ψ' : 𝓢(V, ℂ), (∀ y, Ψ' y = ∫ x, Ψ x * ek (∑ i, c x i * c y (σ i)) ∂ν) ∧ ∀ x, ∫ y, Ψ' y * ek (∑ i, c y i * c x (σ i)) ∂ν = Ψ (-x) := by
  have : FiniteDimensional ℝ V := c.symm.finiteDimensional
  let L : RealEuclideanCoordinates 𝕜 ι ≃L[ℝ] V := (ScaledEuclideanCoordinateEquiv.trans c.symm).toContinuousLinearEquiv
  have hL : ∀ u i, c (L u) i = ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u i := fun u i => by
    show c (c.symm (ScaledEuclideanCoordinateEquiv u)) i = _
    rw [LinearEquiv.apply_symm_apply]; rfl
  have hLs : ∀ x i, co (L.symm x) i = ((sq 𝕜 : ℝ) : 𝕜) * c x i := fun x i => rfl
  have hn : ∀ x, ‖L.symm x‖ ^ 2 = dd 𝕜 * ∑ i, ‖c x i‖ ^ 2 := fun x => by
    rw [nsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hLs, norm_mul, RCLike.norm_ofReal, abs_of_pos sq_pos, mul_pow, ← sq_mul]
    ring
  have hp : ∀ u v : RealEuclideanCoordinates 𝕜 ι, (fun x y : V => ek (∑ i, c x i * c y (σ i))) (L u) (L v) = Complex.exp ((2 * Real.pi * ⟪u, ConjPermuteIsometry σ hσ v⟫ : ℝ) * I) := fun u v => by
    have h : (dd 𝕜 : ℝ) * RCLike.re (∑ i, c (L u) i * c (L v) (σ i)) = ⟪u, ConjPermuteIsometry σ hσ v⟫ := by
      rw [inn, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have e1 : co (ConjPermuteIsometry σ hσ v) a = conj (co v (σ a)) := rfl
      rw [hL, hL, e1, ← map_mul, RCLike.conj_re, ← sq_mul]
      have : ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u a * (((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co v (σ a)) = (((sq 𝕜 * sq 𝕜)⁻¹ : ℝ) : 𝕜) * (co v (σ a) * co u a) := by
        push_cast; ring
      rw [this, RCLike.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (mul_pos sq_pos sq_pos).ne', one_mul]
    show ek _ = _
    rw [ek, ← h]
    congr 1
    push_cast; ring
  have hAA : ∀ w : RealEuclideanCoordinates 𝕜 ι, ConjPermuteIsometry σ hσ (ConjPermuteIsometry σ hσ w) = w := fun w => by
    apply ext_co; intro i
    show (starRingEnd 𝕜) ((starRingEnd 𝕜) (co w (σ (σ i)))) = _
    rw [RCLike.conj_conj, hσ]
  exact GeneralLinearForms.Proofs₂.HaarFourierPairingInversion.fourier_pair L (ConjPermuteIsometry σ hσ) hAA (fun x y : V => ek (∑ i, c x i * c y (σ i))) hp ν (by simp only [hn]; exact hG) Ψ

end GeneralLinearForms.Proofs₂.PartialFourierInversion
