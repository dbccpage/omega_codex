import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.WeightedDomination
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.MellinTransform.Fubini
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.IntegrandEnds

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerMellinFubini
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (Hyp groupNorm_ge_one Bn_bn_self groupNorm_continuous continuous_of_smoothAt_id)
open GeneralLinearForms.Proofs₂.WhittakerCutoffKernel (bn_le_of_Bn₂ bn_mul_left_le_const_mul)
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (lam cw tr_int IGc_iff_integrable_cw vl isOpenEmbedding_vl₂ measurableEmbedding_vl)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (a1_cont whittakerVector_mul)
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem sigmaFinite_groupMeasure₃ [μ.IsAddHaarMeasure] : SigmaFinite (lam μ : Measure (GL (Fin n) 𝕜)) := by
  haveI : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  haveI : IsFiniteMeasureOnCompacts (lam μ : Measure (GL (Fin n) 𝕜)) := .comap' _ isOpenEmbedding_vl₂.continuous measurableEmbedding_vl
  haveI : LocallyCompactSpace (GL (Fin n) 𝕜) := isOpenEmbedding_vl₂.locallyCompactSpace
  infer_instance

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {l : ℕ} {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}
  {ℓ : X →ₗ[ℂ] ℂ} {z : ℂ}

theorem Phi_cont (hR : SmoothVectorSpace R 𝒱 𝔑) (hct : Ctv 𝔑 𝒱 ℓ) {e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜} (he : Continuous e) (v : X) (hv : v ∈ 𝒱) :
    Continuous fun q : GL (Fin (1 + l)) 𝕜 × 𝕜ˣ => TwistedWhittakerCoefficient R ℓ z (R (e q.1) v) (a1 q.2) := by
  have h1 := continuous_of_smoothAt_id (hR.smoothAtAndDerivativeEq ℓ hct v hv).1
  have h2 : Continuous fun q : GL (Fin (1 + l)) 𝕜 × 𝕜ˣ => ℓ (R (a1 q.2 * e q.1) v) :=
    h1.comp ((a1_cont.comp continuous_snd).mul (he.comp continuous_fst))
  have h3 : Continuous fun q : GL (Fin (1 + l)) 𝕜 × 𝕜ˣ => mp (dt (a1 q.2 : GL (Fin (1 + l)) 𝕜)).val z :=
    (GeneralLinearForms.Proofs₂.GodementJacquetLocalEquation.mp_cont z).comp (a1_cont.comp continuous_snd)
  refine (h2.mul h3).congr fun q => ?_
  show ℓ (R (a1 q.2 * e q.1) v) * mp _ z = _
  unfold TwistedWhittakerCoefficient
  rw [map_mul]
  rfl

theorem fubini_mellin (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) [μ.IsAddHaarMeasure] [BorelSpace 𝕜ˣ] (ν : Measure 𝕜ˣ) [ν.IsHaarMeasure] (hIU : ∀ k : 𝕜ˣ → ℂ, (IUc μ k ↔ Integrable k ν) ∧ UnitsIntegral μ k = ∫ t, k t ∂ν)
    (hR : SmoothVectorSpace R 𝒱 𝔑) (hct : Ctv 𝔑 𝒱 ℓ) (σ : ℝ) (N : ℕ) (C : ℝ)
    (hA : ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → IUc μ (fun t => ((‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)) ∧ ‖UnitsIntegral μ fun t => ((‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)‖ ≤ C * B)
    {e : GL (Fin (1 + l)) 𝕜 → GL (Fin (1 + l)) 𝕜} {w : GL (Fin (1 + l)) 𝕜 → ℂ} (W : IsIntegrableWeight μ e w) (v : X) (hv : v ∈ 𝒱) (i : ℤ) (s : ℂ) (hs : s.re = σ) :
    ∫ x, w x * DiagonalMellinTransform μ R ℓ z (R (e x) v) (i, s) ∂lam μ = ∫ t, ch (i, s) t * ∫ x, w x * TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t) ∂lam μ ∂ν := by
  haveI := sigmaFinite_groupMeasure₃ (n := 1 + l) μ
  haveI : SigmaFinite ν := GeneralLinearForms.Proofs₂.MellinTransformFubini.sf ν
  obtain ⟨K, M, hK⟩ := hR.ng N
  obtain ⟨B, hB⟩ := hR.nb v hv N
  have hn : ∀ t : 𝕜ˣ, ‖ch (i, s) t‖ = md t.val ^ σ := fun t => by
    rw [← hs]; exact (((hch 𝕜).2.2.2.1 (i, s)).2.2 t t).2.2.2.2.1
  have hcc : Continuous (ch (i, s) : 𝕜ˣ → ℂ) := ((hch 𝕜).2.2.2.1 (i, s)).1
  have hP := Phi_cont (z := z) hR hct W.ce v hv
  have hx : ∀ x, IUc μ (fun t => ((‖TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)) ∧
      ‖UnitsIntegral μ fun t => ((‖TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)‖ ≤ C * (K * bn (e x) ^ M * B) := fun x =>
    hA _ (hR.tr v hv _) _ (hK v hv B (e x) (bn (e x)) (groupNorm_ge_one _) (Bn_bn_self _) hB)
  have e0 : ∀ x, DiagonalMellinTransform μ R ℓ z (R (e x) v) (i, s) = ∫ t, TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t) * ch (i, s) t ∂ν := fun x => (hIU _).2
  simp only [e0]
  refine swap (lam μ) ν w (fun x t => TwistedWhittakerCoefficient R ℓ z (R (e x) v) (a1 t)) (ch (i, s)) ?_ ?_ ?_ (fun x => C * K * B * bn (e x) ^ M) ?_ (W.ib μ _ M)
  · exact (W.wm μ).comp_fst.mul (hP.mul (hcc.comp continuous_snd)).aestronglyMeasurable
  · intro x
    exact ((hP.comp (Continuous.prodMk_right x)).mul hcc).aestronglyMeasurable
  · intro x
    have := ((hIU _).1.1 (hx x).1).re
    simp only [hn]
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp
  · intro x
    have h1 := (hx x).2
    rw [(hIU _).2, integral_complex_ofReal, Complex.norm_real] at h1
    simp only [hn]
    calc _ ≤ _ := le_abs_self _
      _ ≤ _ := h1
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerMellinFubini
