import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.Admissibility.Fubini

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityConjugationInvariance
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (vl isOpenEmbedding_vl₂ measurableEmbedding_vl cw tr_int continuous_weighted)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def S (β : Mx n 𝕜 → ℝ) : Set (GL (Fin n) 𝕜) := vl ⁻¹' tsupport (fun x => (β x : ℂ))

theorem S_cpt {β : Mx n 𝕜 → ℝ} (h : Cpt (fun x => (β x : ℂ))) : IsCompact (S β) :=
  (isOpenEmbedding_vl₂.isInducing.isCompact_preimage_iff (fun x hx => ⟨(h.2.2 hx : IsUnit (of x)).unit, rfl⟩)).2 h.2.1

theorem S_meas (β : Mx n 𝕜 → ℝ) : MeasurableSet (S β) :=
  ((isClosed_tsupport _).preimage isOpenEmbedding_vl₂.continuous).measurableSet

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem key (β : Mx n 𝕜 → ℝ) (F : GL (Fin n) 𝕜 → ℂ) :
    GeneralLinearIntegral μ (fun x => (β x.val : ℂ) * F x) = ∫ h, cw (fun x => (β x.val : ℂ)) h * F h ∂(GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ).restrict (S β) := by
  rw [tr_int, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp only [cw]; ring
  · intro h hh
    have h0 : (β (vl h) : ℂ) = 0 := image_eq_zero_of_notMem_tsupport (f := fun x : Mx n 𝕜 => (β x : ℂ)) hh
    simp only [cw]
    rw [show ((β h.val : ℝ) : ℂ) = 0 from h0]; simp

theorem conjugation₂ (igi : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant) (hμ : μ.IsAddHaarMeasure) (β : Mx n 𝕜 → ℝ) (φ : GL (Fin n) 𝕜 → ℂ) (g o : GL (Fin n) 𝕜)
    (hi : ∀ x : GL (Fin n) 𝕜, β (o⁻¹ * x * o⁻¹⁻¹).val = β x.val) :
    GeneralLinearIntegral μ (fun x => (β x.val : ℂ) * φ (g * x * o)) = GeneralLinearIntegral μ (fun x => (β x.val : ℂ) * φ (g * o * x)) := by
  rw [← (igi 𝕜 μ hμ n (fun x => (β x.val : ℂ) * φ (g * o * x)) o⁻¹).1,
    ← (igi 𝕜 μ hμ n (fun x => (β (o⁻¹ * x).val : ℂ) * φ (g * o * (o⁻¹ * x))) o).2.1]
  congr 1; funext x
  rw [show o⁻¹ * (x * o) = o⁻¹ * x * o⁻¹⁻¹ by group, hi, show g * o * (o⁻¹ * x * o⁻¹⁻¹) = g * x * o by group]

theorem main : ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → JacquetFunctionals.St_k2 → BumpCommutesWithIsotypicMean := by
  intro igi k2 𝕜 _ _ _ μ n ν β ε φ hμ hν hβ hinv hε hφ
  have := hμ
  have := hν.1
  have : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  have : IsFiniteMeasureOnCompacts (GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ : Measure (GL (Fin n) 𝕜)) := .comap' _ isOpenEmbedding_vl₂.continuous measurableEmbedding_vl
  have : LocallyCompactSpace (GL (Fin n) 𝕜) := isOpenEmbedding_vl₂.locallyCompactSpace
  have : SecondCountableTopology (GL (Fin n) 𝕜) := isOpenEmbedding_vl₂.isInducing.secondCountableTopology
  have hS := S_cpt hβ.1
  have : IsFiniteMeasure ((GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ).restrict (S β)) := ⟨by rw [Measure.restrict_apply_univ]; exact hS.measure_lt_top⟩
  have hm : ∀ᵐ o ∂(GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ).restrict (S β), o ∈ S β := ae_restrict_mem (S_meas β)
  have hK := (k2 𝕜 n).1
  have hb : Continuous (cw (fun x : GL (Fin n) 𝕜 => (β x.val : ℂ))) :=
    continuous_weighted (hβ.1.1.comp isOpenEmbedding_vl₂.continuous)
  have e1 : ∀ ψ : GL (Fin n) 𝕜 → ℂ, Rb μ (MonoidHom.id _) (fun x => (β x.val : ℂ)) ψ =
      fun g => ∫ h, cw (fun x => (β x.val : ℂ)) h * ψ (g * h) ∂(GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ).restrict (S β) :=
    fun ψ => funext fun g => key μ β fun x => ψ (g * x)
  refine ⟨?_, continuous_integral_mul_right_translate ν hK hν.2.1 hε hφ, fun g => ?_, fun g => ?_⟩
  · rw [e1]; exact continuous_integral_mul_right_translate _ hS hm hb hφ
  · exact GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.integrableGL_compactSupport_mul μ _ hβ.1 _ (hφ.comp (continuous_const.mul continuous_id))
  · rw [e1]
    refine (integral_integral_translate_swap _ ν hS hK hm hν.2.1 hb hε hφ g).trans ?_
    refine integral_congr_ae (hν.2.1.mono fun o ho => ?_)
    show ε o * _ = ε o * _
    congr 1
    rw [← key μ β fun x => φ (g * x * o)]
    exact conjugation₂ μ igi hμ β φ g o fun x => hinv o⁻¹ x ((k2 𝕜 n).2.1 o o ho ho).2.1

end GeneralLinearForms.Proofs₂.AdmissibilityConjugationInvariance
