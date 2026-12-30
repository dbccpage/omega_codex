import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.SpectralFibres.LocalIntegrabilityKey
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField MeasureTheory Filter Topology Set Complex
open scoped Classical Pointwise ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.SmoothingAdjointKey
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus ArtinGalois.AutomorphicHeckeAnalysis.Kx ArtinGalois.AutomorphicHeckeAnalysis.Kf ArtinGalois.AutomorphicHeckeAnalysis.FibreFamily

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem T_comm [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (m : Fin n → Dat k → ℂ)
    (β : Fin n → RamanujanSelberg.G k r → ℂ) (hmβ : ∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (hC : IsCalc Z Sg Φ Rop) (G : Dat k → ℂ) (hG : IsBoundedMeasurable₃ G) (f : FundamentalDomainL2 Z) :
    KdT Z Φ Rop m β (Φ G f) = Φ G (KdT Z Φ Rop m β f) := by
  have hΦ : ∀ m', IsBoundedMeasurable₃ m' → ∀ f, Φ G (Φ m' f) = Φ m' (Φ G f) := fun m' hm' f => by
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hC.1 _ _ hG hm', ← hC.1 _ _ hm' hG, mul_comm]
  have hR : ∀ γ, IsAdelicTestFunction₂ Sg γ → ∀ f, Φ G (Rop γ f) = Rop γ (Φ G f) := fun γ hγ f => by
    have := (hC.2.2.1 γ G hγ hG).eq
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, this]
  have hBMs : ∀ j, IsBoundedMeasurable₃ (star (m j)) := fun j => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
    exact ⟨continuous_star.measurable.comp hmj, Bj, fun x => by
      show ‖star (m j x)‖ ≤ Bj; rw [norm_star]; exact hBj x⟩
  simp only [KdT, KdN, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hR _ (testFunction_adjoint Sg (β i) (hmβ i).2), hΦ _ (hBMs i), hΦ _ (hmβ j).1, hR _ (hmβ j).2]

theorem T_apply [IsTotallyComplex k] (Z : Fix k r) {n : ℕ} (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
    (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (w : FundamentalDomainL2 Z) :
    KdT Z Φ Rop m β w = ∑ j, Rop (fun g => star (β j g⁻¹)) (Φ (star (m j)) (∑ i, Φ (m i) (Rop (β i) w))) := by
  simp only [KdT, KdN, ContinuousLinearMap.comp_apply, ContinuousLinearMap.sum_apply]

theorem class_alg [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) {n : ℕ} (m : Fin n → Dat k → ℂ)
    (β : Fin n → RamanujanSelberg.G k r → ℂ) (hmβ : ∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) (hC : IsCalc Z Sg Φ Rop) (v : FundamentalDomainL2 Z) :
    ∑ j, Rop (fun g => star (β j g⁻¹)) (∑ i, Rop (β i) (KdT Z Φ Rop m β (Φ (m i) (Φ (star (m j)) v)))) =
      KdT Z Φ Rop m β (KdT Z Φ Rop m β v) := by
  have hBMs : ∀ j, IsBoundedMeasurable₃ (star (m j)) := fun j => by
    obtain ⟨hmj, Bj, hBj⟩ := (hmβ j).1
    exact ⟨continuous_star.measurable.comp hmj, Bj, fun x => by
      show ‖star (m j x)‖ ≤ Bj; rw [norm_star]; exact hBj x⟩
  have hΦΦ : ∀ G G', IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ G' → ∀ f, Φ G (Φ G' f) = Φ G' (Φ G f) := fun G G' hG hG' f => by
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, ← hC.1 _ _ hG hG', ← hC.1 _ _ hG' hG, mul_comm]
  have hR : ∀ G, IsBoundedMeasurable₃ G → ∀ γ, IsAdelicTestFunction₂ Sg γ → ∀ f, Rop γ (Φ G f) = Φ G (Rop γ f) := fun G hG γ hγ f => by
    have := (hC.2.2.1 γ G hγ hG).eq
    rw [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, this]
  rw [T_apply Z m β Φ Rop (KdT Z Φ Rop m β v)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T_comm Z Sg m β hmβ Φ Rop hC _ (hmβ i).1, T_comm Z Sg m β hmβ Φ Rop hC _ (hBMs j),
    hR _ (hmβ i).1 _ (hmβ i).2, hR _ (hBMs j) _ (hmβ i).2, hΦΦ _ _ (hmβ i).1 (hBMs j)]

end ArtinGaloisProofs.SmoothingAdjointKey
