import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityCommutation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (vl measurableEmbedding_vl lam cw tr_int IGc_iff_integrable_cw continuous_weighted continuous_archPlaceEmbedding)
open GeneralLinearForms.Proofs₂.RealClassPreservation (sigmaFinite_groupMeasure₂)
open GeneralLinearForms.Proofs₂.GodementJacquetCoefficients (commute_place_embedding continuous_place_embedding)

variable {k : Type} [Field k] [NumberField k] {𝕜 : Type} [RCLike 𝕜] {ι : Type} [Fintype ι] {n : ℕ}
variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem convolutionWeight_mul (F c : GL (Fin n) 𝕜 → ℂ) (h : GL (Fin n) 𝕜) : cw (fun x => F x * c x) h = cw F h * c h := by
  unfold cw; ring

theorem placeConvolution_eq_integral_weight (A : UniformInfinitePlaces k 𝕜 ι) (i : ι) (F : GL (Fin n) 𝕜 → ℂ) (v : G k n → ℂ) (g : G k n) :
    cJ μ A i F v g = ∫ h, cw F h * v (g * jA A i h) ∂lam μ := by
  unfold cJ
  rw [tr_int]
  simp only [convolutionWeight_mul]

theorem int_b [μ.IsAddHaarMeasure] {β : Mx n 𝕜 → ℝ} (hβ : IsSymmetricBumpKernel β) : Integrable (cw fun x : GL (Fin n) 𝕜 => (β x.val : ℂ)) (lam μ) := by
  have h := (GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.admissibleKernel_of_compactSupport_matrix μ hβ.1).2 0
  simp only [pow_zero, Complex.ofReal_one, mul_one] at h
  exact (IGc_iff_integrable_cw μ _).1 h

theorem swap [μ.IsAddHaarMeasure] (A : UniformInfinitePlaces k 𝕜 ι) {i i' : ι} (hi : i ≠ i') {a b : GL (Fin n) 𝕜 → ℂ} (ha : Integrable a (lam μ)) (hb : Integrable b (lam μ))
    (φ : AdelicBoundedContinuous k n) (g : G k n) :
    ∫ h, a h * ∫ o, b o * φ (g * jA A i h * jA A i' o) ∂lam μ ∂lam μ = ∫ o, b o * ∫ h, a h * φ (g * jA A i' o * jA A i h) ∂lam μ ∂lam μ := by
  have := sigmaFinite_groupMeasure₂ (n := n) μ
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun o => integral_congr_ae (Eventually.of_forall fun h => ?_))
    show a h * (b o * φ (g * jA A i h * jA A i' o)) = b o * (a h * φ (g * jA A i' o * jA A i h))
    rw [mul_assoc g, (commute_place_embedding A hi h o).eq, ← mul_assoc g]
    ring
  · have h1 : Integrable (fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => a p.1 * b p.2) ((lam μ : Measure (GL (Fin n) 𝕜)).prod (lam μ : Measure (GL (Fin n) 𝕜))) := ha.mul_prod hb
    have hc : Continuous fun p : GL (Fin n) 𝕜 × GL (Fin n) 𝕜 => φ (g * jA A i p.1 * jA A i' p.2) :=
      φ.continuous.comp ((continuous_const.mul ((continuous_place_embedding A i).comp continuous_fst)).mul ((continuous_place_embedding A i').comp continuous_snd))
    have h2 := h1.mul_bdd (c := ‖φ‖) hc.aestronglyMeasurable (Eventually.of_forall fun p => φ.norm_coe_le_norm _)
    refine h2.congr (Eventually.of_forall fun p => ?_)
    show a p.1 * b p.2 * φ (g * jA A i p.1 * jA A i' p.2) = a p.1 * (b p.2 * φ (g * jA A i p.1 * jA A i' p.2))
    ring

theorem main : BumpOperatorsCommute := by
  intro k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u i i' β β' hμ hi hβ hβ' φ
  funext g
  rw [placeConvolution_eq_integral_weight, placeConvolution_eq_integral_weight]
  simp only [placeConvolution_eq_integral_weight]
  exact swap μ A hi (int_b μ hβ) (int_b μ hβ') φ g

end GeneralLinearForms.Proofs₂.AdmissibilityCommutation
