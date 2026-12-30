import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ProductMarginals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.UnitaryTranslateSeminorms
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ConvolutionFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.TestFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.InducedPairingConvolution (ae_pi integrable_mul_prod_conj prod_conj_update_eq_mul_erase)

theorem prod_erase_conj_update {ι H : Type} [Fintype ι] (φ : ι → H → ℂ) (o : ι → H) (i : ι) (y : H) :
    ∏ j ∈ Finset.univ.erase i, conj (φ j (Function.update o i y j)) = ∏ j ∈ Finset.univ.erase i, conj (φ j (o j)) :=
  Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanModels.St_top → SmoothVectorTranslationBound → UnitaryIntegralInvariance → CoefficientJointContinuity → PrincipalSeriesPairingBound := by
  intro hch htop _ hkiv htcn k _ _ _ _ 𝕜 _ _ _ μ ι _ A f M 𝒰 𝒱 ℓ₀ x τ ν hμ hν hCS hV hP
  have T := fun i => htop k 𝕜 μ ι A f M 𝒰 𝒱 hCS hV i
  have tc := htcn k 𝕜 μ ι A f M 𝒰 𝒱 τ hCS hV hP.ct
  have := hν.1
  have : SecondCountableTopology (GL (Fin f.n) 𝕜) := GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.isOpenEmbedding_vl₂.isInducing.secondCountableTopology
  have hae := ae_pi (ι := ι) hν.2.1
  refine ⟨?_, ?_⟩
  · obtain ⟨N, C, hC⟩ := hP.ct
    obtain ⟨K, hK⟩ := seminormBound_rightTranslate_prod_unitary T N (Finset.univ : Finset ι).toList
    refine ⟨N, C * K, fun v hv B hB φ B' hφ => ?_⟩
    have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => ν) (C := C * K * B * ∏ i, B' i)
      (f := fun o : ι → GL (Fin f.n) 𝕜 => τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v) * ∏ i, conj (φ i (o i))) (hae.mono fun o ho => ?_)
    · unfold TranslateFunctionalIntegral; simpa using h
    · have ho' : ∀ i, IsUnitaryGL (o i) := fun i => ho i (Set.mem_univ i)
      have h1 : ‖τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A o) v)‖ ≤ C * K * B := by
        rw [mul_assoc]; exact hC _ (rightTranslate_productEmbedding_mem T o hv) _ (hK v hv B o ho' hB)
      have h2 : ‖∏ i, conj (φ i (o i))‖ ≤ ∏ i, B' i := by
        rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by rw [RCLike.norm_conj]; exact (hφ i).2 _ (ho' i)
      rw [norm_mul]
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
  · intro φ hφ v hv i g
    have hc : ∀ j, Continuous (φ j) := fun j => GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL (hφ j).1
    have hχ : Continuous fun y => φ i (y * g⁻¹) := (hc i).comp (continuous_id.mul continuous_const)
    have hc' : ∀ j, Continuous (Function.update φ i (fun y => φ i (y * g⁻¹)) j) := by
      intro j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hχ
      · rw [Function.update_of_ne hj]; exact hc j
    unfold TranslateFunctionalIntegral
    refine marg ν i (integrable_mul_prod_conj GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.cpt hν.2.1 (tc _ ((T i).tr v hv g)) hc) (integrable_mul_prod_conj GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.cpt hν.2.1 (tc v hv) hc') fun o => ?_
    set w := RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (Function.update o i 1)) v with hw
    have hwm : w ∈ 𝒱 := rightTranslate_productEmbedding_mem T _ hv
    have e0 : ∀ y, RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (Function.update o i y)) v = RepresentationAtInfinitePlace A i y w := by
      intro y; rw [update_eq_mulSingle_mul_update_one o i y, Rt_pj_mul, Rt_pj_mulSingle]
    set Hh : GL (Fin f.n) 𝕜 → ℂ := fun y => τ (RepresentationAtInfinitePlace A i y w) * conj (φ i (y * g⁻¹)) with hH
    set c := ∏ j ∈ Finset.univ.erase i, conj (φ j (o j)) with hcd
    have eF : ∀ y, τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (Function.update o i y)) (RepresentationAtInfinitePlace A i g v)) * ∏ j, conj (φ j (Function.update o i y j)) = Hh (y * g) * c := by
      intro y
      rw [← Rt_pj_mulSingle, ← Rt_pj_mul, ← update_mul_eq_update_mul_mulSingle, e0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), prod_erase_conj_update, Function.update_self, hH]
      simp only [mul_inv_cancel_right]
      ring
    have eG : ∀ y, τ (RankinSelbergDefinitions.RightTranslationOperator₂ (pj A (Function.update o i y)) v) * ∏ j, conj (Function.update φ i (fun y => φ i (y * g⁻¹)) j (Function.update o i y j)) = Hh y * c := by
      intro y
      rw [prod_conj_update_eq_mul_erase, prod_erase_conj_update, Function.update_self, e0, hH]
      ring
    simp_rw [eF, eG]
    rw [integral_mul_const, integral_mul_const]
    suffices hk : ∫ y, Hh (y * g) ∂ν = ∫ y, Hh y ∂ν by rw [hk]
    refine hkiv 𝕜 μ f.n ν Hh hμ hν ?_ ?_ g
    · exact (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_of_smoothGL ((T i).smoothAtAndDerivativeEq τ hP.ct w hwm).1).mul (Complex.continuous_conj.comp hχ)
    · intro u t y hu
      have h1 := (hP.em i (Finset.mem_univ i)).2.2.2 (RepresentationAtInfinitePlace A i y w) ((T i).tr w hwm y) u t hu
      have h2 := (hφ i).2 u t (y * g⁻¹) hu
      simp only [TwistedWhittakerCoefficient, mp, zero_mul, Complex.exp_zero, mul_one] at h1
      rw [hH]
      show τ (RepresentationAtInfinitePlace A i (u * dg t * y) w) * conj (φ i (u * dg t * y * g⁻¹)) = _
      rw [map_mul, mul_assoc (u * dg t) y g⁻¹, h2]
      show τ (RepresentationAtInfinitePlace A i (u * dg t) (RepresentationAtInfinitePlace A i y w)) * _ = _
      rw [h1]
      exact character_mul_conj_eq_modulus hch (x i) t _ _

end GeneralLinearForms.Proofs₂.InducedPairingBound
