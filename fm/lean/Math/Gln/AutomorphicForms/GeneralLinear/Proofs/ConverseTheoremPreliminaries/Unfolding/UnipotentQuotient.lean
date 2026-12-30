import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.UnfoldingMellinInversion

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentUnfolding
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_base → UnfoldingNonnegative → UnfoldingIntegrable := by
  intro _ hu k _ _ _ m B hB hBi hBint
  obtain ⟨hcount, P1⟩ := hu k m
  have hum : ∀ ξ : RationalUnipotentCosets k m, Measurable (fun g : G k m => rat ξ.out * g) :=
    fun ξ => (continuous_const_mul _).measurable
  have hF : ∀ ξ : RationalUnipotentCosets k m, Measurable (fun g => B (rat ξ.out * g)) := fun ξ => hB.comp (hum ξ)
  let μ' : Measure (G k m) := Measure.sum fun ξ : RationalUnipotentCosets k m => (qm k m m).map (fun g => rat ξ.out * g)
  have L : ∀ f : G k m → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μ' = ∫⁻ g, ∑' ξ : RationalUnipotentCosets k m, f (rat ξ.out * g) ∂qm k m m := by
    intro f hf
    have hfu : ∀ ξ : RationalUnipotentCosets k m, Measurable (fun g => f (rat ξ.out * g)) := fun ξ => hf.comp (hum ξ)
    rw [lintegral_sum_measure, lintegral_tsum (fun ξ => (hfu ξ).aemeasurable)]
    congr 1; funext ξ; exact lintegral_map hf (hum ξ)
  have I1 : ∫⁻ g, ∑' ξ : RationalUnipotentCosets k m, ‖B (rat ξ.out * g)‖ₑ ∂qm k m m = ∫⁻ g, ‖B g‖ₑ ∂qm k m 0 :=
    (P1 _ hB.enorm (fun γ g hγ => by simp only [hBi γ g hγ])).symm
  have fin : ∫⁻ g, ‖B g‖ₑ ∂qm k m 0 < ⊤ := hasFiniteIntegral_iff_enorm.1 hBint.2
  have hSm : Measurable fun g => ∑' ξ : RationalUnipotentCosets k m, B (rat ξ.out * g) := Measurable.tsum fun ξ => hF ξ
  have hSi : Integrable (fun g => ∑' ξ : RationalUnipotentCosets k m, B (rat ξ.out * g)) (qm k m m) :=
    ⟨hSm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
      (lt_of_le_of_lt (lintegral_mono fun g => enorm_tsum_le_tsum_enorm) (I1 ▸ fin))⟩
  refine ⟨hSi, ?_⟩
  have hBμ : Integrable B μ' :=
    ⟨hB.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (by rw [L _ hB.enorm, I1]; exact fin)⟩
  have key : ∀ U : Set ℂ, MeasurableSet U → qm k m 0 (B ⁻¹' U) = μ' (B ⁻¹' U) := by
    intro U hU
    have hmU := hB hU
    have hI : Measurable ((B ⁻¹' U).indicator (1 : G k m → ℝ≥0∞)) := measurable_one.indicator hmU
    rw [← lintegral_indicator_one hmU, ← lintegral_indicator_one hmU, L _ hI]
    exact P1 _ hI (fun γ g hγ => by simp only [Set.indicator_apply, Set.mem_preimage, hBi γ g hγ, Pi.one_apply])
  have T : ∫ g, B g ∂qm k m 0 = ∫ g, B g ∂μ' := by
    let m0 : MeasurableSpace (G k m) := MeasurableSpace.comap B inferInstance
    have hm0 : m0 ≤ _ := hB.comap_le
    have hBs : StronglyMeasurable[m0] B := (comap_measurable B).stronglyMeasurable
    rw [integral_trim hm0 hBs, integral_trim hm0 hBs (μ := μ')]
    congr 1
    refine @Measure.ext _ m0 _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm0 hs, trim_measurableSet_eq hm0 hs]
    obtain ⟨U, hU, rfl⟩ := hs
    exact key U hU
  show ∫ g, ∑' ξ : RationalUnipotentCosets k m, B (rat ξ.out * g) ∂qm k m m = _
  rw [integral_tsum (fun ξ => (hF ξ).aestronglyMeasurable)
    (by rw [← lintegral_tsum (fun ξ => (hF ξ).enorm.aemeasurable), I1]; exact fin.ne), T, integral_sum_measure hBμ]
  congr 1; funext ξ
  exact (integral_map (hum ξ).aemeasurable hB.aestronglyMeasurable).symm

end GeneralLinearForms.Proofs₂.UnipotentUnfolding
