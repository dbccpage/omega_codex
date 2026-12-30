import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.InducedPairing.ConvolutionFubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.SmoothVectorIntegrals.WeightedMeasure
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.JointContinuity
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.IwasawaFlatSections

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingConvolution
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (vl isOpenEmbedding_vl₂ extendZero_toMatrix measurableEmbedding_vl cw tr_int IGc_iff_integrable_cw continuous_weighted groupSize_inv_eq)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

instance instSecondCountableTopologyGeneralLinearGroupFin_automorphicForms : SecondCountableTopology (GL (Fin n) 𝕜) := (isOpenEmbedding_vl₂ (n := n) (𝕜 := 𝕜)).isEmbedding.secondCountableTopology
instance instLocallyCompactSpaceGeneralLinearGroupFin : LocallyCompactSpace (GL (Fin n) 𝕜) := (isOpenEmbedding_vl₂ (n := n) (𝕜 := 𝕜)).locallyCompactSpace

def SupportPreimage (F : GL (Fin n) 𝕜 → ℂ) : Set (GL (Fin n) 𝕜) := vl ⁻¹' tsupport (ex0 F)

theorem isCompact_SS₂ {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : IsCompact (SupportPreimage F) := by
  refine (isOpenEmbedding_vl₂.isEmbedding.isInducing.isCompact_preimage_iff ?_).2 h.2.1.isCompact
  intro x hx
  exact ⟨(h.2.2 hx).unit, rfl⟩

theorem eq_zero_of_notMem_supportSet {F : GL (Fin n) 𝕜 → ℂ} {x : GL (Fin n) 𝕜} (hx : x ∉ SupportPreimage F) : F x = 0 := by
  rw [← extendZero_toMatrix F x]; exact image_eq_zero_of_notMem_tsupport hx

theorem measurableSet_SS (F : GL (Fin n) 𝕜 → ℂ) : MeasurableSet (SupportPreimage F) := ((isClosed_tsupport _).preimage isOpenEmbedding_vl₂.continuous).measurableSet

theorem f_cont {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : Continuous F :=
  (h.1.comp isOpenEmbedding_vl₂.continuous).congr fun x => extendZero_toMatrix F x

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

def lS (F : GL (Fin n) 𝕜 → ℂ) : Measure (GL (Fin n) 𝕜) := (GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam μ).restrict (SupportPreimage F)

theorem isFiniteMeasure_lS [μ.IsAddHaarMeasure] {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : IsFiniteMeasure (lS μ F) := by
  have : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  refine ⟨?_⟩
  rw [lS, Measure.restrict_apply_univ, GeneralLinearForms.Proofs₂.SmoothVectorIntegrals.lam, measurableEmbedding_vl.comap_apply]
  exact ((isCompact_SS₂ h).image isOpenEmbedding_vl₂.continuous).measure_lt_top

theorem ae_lS_mem_SS (F : GL (Fin n) 𝕜 → ℂ) : ∀ᵐ x ∂lS μ F, x ∈ SupportPreimage F := ae_restrict_mem (measurableSet_SS F)

theorem groupIntegral_eq_integral_weighted (F G : GL (Fin n) 𝕜 → ℂ) (hz : ∀ x ∉ SupportPreimage F, G x = 0) (a : GL (Fin n) 𝕜 → ℂ) : GeneralLinearIntegral μ (fun x => G x * a x) = ∫ x, cw G x * a x ∂lS μ F := by
  rw [tr_int, lS, setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [cw]; ring
  · intro x hx; simp [cw, hz x hx]

theorem weighted_conj (F : GL (Fin n) 𝕜 → ℂ) (x : GL (Fin n) 𝕜) : cw (fun y => conj (F y)) x = conj (cw F x) := by
  simp only [cw, map_div₀, map_pow, Complex.conj_ofReal]

theorem continuous_groupIntegral_translate [μ.IsAddHaarMeasure] {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) {φ : GL (Fin n) 𝕜 → ℂ} (hφ : Continuous φ) :
    Continuous fun g => GeneralLinearIntegral μ fun x => F x * φ (g * x) := by
  have := isFiniteMeasure_lS μ h
  have h1 := continuous_parametric_integral_of_continuous (μ := lS μ F) (f := fun g x : GL (Fin n) 𝕜 => cw F x * φ (g * x))
    (((continuous_weighted (f_cont h)).comp continuous_snd).mul (hφ.comp (continuous_fst.mul continuous_snd))) (isCompact_SS₂ h)
  refine h1.congr fun g => ?_
  rw [groupIntegral_eq_integral_weighted μ F F (fun x hx => eq_zero_of_notMem_supportSet hx), lS, Measure.restrict_restrict (measurableSet_SS F), Set.inter_self]

theorem cpt_conj {κ : Mx n 𝕜 → ℂ} (h : Cpt κ) : Cpt fun x => conj (κ x) := by
  have e : tsupport (fun x => conj (κ x)) = tsupport κ := by
    unfold tsupport; congr 1; ext x; simp
  exact ⟨Complex.continuous_conj.comp h.1, by unfold HasCompactSupport; rw [e]; exact h.2.1, by rw [e]; exact h.2.2⟩

theorem kernelCondition_conj_inv (higv : GroupIntegralInversionInvariant) (hμ : μ.IsAddHaarMeasure) {F : GL (Fin n) 𝕜 → ℂ} (h : Cpt (ex0 F)) : IsRapidlyIntegrableKernel μ fun x => conj (F x⁻¹) := by
  refine ⟨Complex.continuous_conj.comp ((f_cont h).comp continuous_inv), fun r => ?_⟩
  have h1 : IGc μ (fun x : GL (Fin n) 𝕜 => (fun X => conj (ex0 F X)) x.val * ((bn x ^ r : ℝ) : ℂ)) :=
    GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.integrableGL_compactSupport_mul μ _ (cpt_conj h) _ (continuous_ofReal.comp (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.continuous_groupNorm₂.pow r))
  have e : (fun x : GL (Fin n) 𝕜 => conj (F x⁻¹) * ((bn x ^ r : ℝ) : ℂ)) =
      fun x => (fun y : GL (Fin n) 𝕜 => (fun X => conj (ex0 F X)) y.val * ((bn y ^ r : ℝ) : ℂ)) x⁻¹ := by
    funext x
    show _ = conj (ex0 F (vl x⁻¹)) * _
    rw [extendZero_toMatrix, groupSize_inv_eq]
  rw [e]
  exact (higv 𝕜 μ n _ hμ).2.2 h1

end GeneralLinearForms.Proofs₂.InducedPairingConvolution
