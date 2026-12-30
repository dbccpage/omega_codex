import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Unfolding.MirabolicStep

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnfoldingCount
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem main : St_mat → St_rep → ReductionTheoryDef4 → St_unf := by
  intro hm hr hq k _ _ _ n p h hp
  have P1 := fun f hf hi => part1 (k := k) hm hr hq h hp f hf hi
  refine ⟨P1, ?_⟩
  intro A B hB hBi hBint hRel
  have := nz_count (k := k) hm hr hq h hp
  have hum : ∀ ξ : NonzeroVector k p, Measurable (fun g : G k n => rat (up h (rep ξ.1)) * g) :=
    fun ξ => (continuous_const_mul _).measurable
  have hF : ∀ ξ : NonzeroVector k p, Measurable (fun g => B (rat (up h (rep ξ.1)) * g)) := fun ξ => hB.comp (hum ξ)
  let μ' : Measure (G k n) := Measure.sum fun ξ : NonzeroVector k p => (qm k n p).map (fun g => rat (up h (rep ξ.1)) * g)
  have L : ∀ f : G k n → ℝ≥0∞, Measurable f →
      ∫⁻ g, f g ∂μ' = ∫⁻ g, ∑' ξ : NonzeroVector k p, f (rat (up h (rep ξ.1)) * g) ∂qm k n p := by
    intro f hf
    have hfu : ∀ ξ : NonzeroVector k p, Measurable (fun g => f (rat (up h (rep ξ.1)) * g)) := fun ξ => hf.comp (hum ξ)
    rw [lintegral_sum_measure, lintegral_tsum (fun ξ => (hfu ξ).aemeasurable)]
    congr 1; funext ξ; exact lintegral_map hf (hum ξ)
  have I1 : ∫⁻ g, ∑' ξ : NonzeroVector k p, ‖B (rat (up h (rep ξ.1)) * g)‖ₑ ∂qm k n p = ∫⁻ g, ‖B g‖ₑ ∂qm k n (p - 1) :=
    (P1 _ hB.enorm (fun γ g hγ => by simp only [hBi γ g hγ])).symm
  have fin : ∫⁻ g, ‖B g‖ₑ ∂qm k n (p - 1) < ⊤ := hasFiniteIntegral_iff_enorm.1 hBint.2
  have ae : ∀ᵐ g ∂qm k n p, ∑' ξ : NonzeroVector k p, ‖B (rat (up h (rep ξ.1)) * g)‖ₑ < ⊤ :=
    ae_lt_top (Measurable.tsum fun ξ => (hF ξ).enorm) (I1 ▸ fin.ne)
  have hA : A =ᵐ[qm k n p] fun g => ∑' ξ : NonzeroVector k p, B (rat (up h (rep ξ.1)) * g) := by
    filter_upwards [ae] with g hg
    have s1 : Summable fun ξ : NonzeroVector k p => ‖B (rat (up h (rep ξ.1)) * g)‖₊ :=
      (ENNReal.tsum_coe_ne_top_iff_summable (f := fun ξ : NonzeroVector k p => ‖B (rat (up h (rep ξ.1)) * g)‖₊)).1 hg.ne
    exact (hRel g (NNReal.summable_coe.2 s1)).tsum_eq.symm
  have hSm : Measurable fun g => ∑' ξ : NonzeroVector k p, B (rat (up h (rep ξ.1)) * g) := Measurable.tsum fun ξ => hF ξ
  have hSi : Integrable (fun g => ∑' ξ : NonzeroVector k p, B (rat (up h (rep ξ.1)) * g)) (qm k n p) :=
    ⟨hSm.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2
      (lt_of_le_of_lt (lintegral_mono fun g => enorm_tsum_le_tsum_enorm) (I1 ▸ fin))⟩
  refine ⟨hSi.congr hA.symm, ?_⟩
  have hBμ : Integrable B μ' :=
    ⟨hB.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.2 (by rw [L _ hB.enorm, I1]; exact fin)⟩
  have key : ∀ U : Set ℂ, MeasurableSet U → qm k n (p - 1) (B ⁻¹' U) = μ' (B ⁻¹' U) := by
    intro U hU
    have hmU := hB hU
    have hI : Measurable ((B ⁻¹' U).indicator (1 : G k n → ℝ≥0∞)) := measurable_one.indicator hmU
    rw [← lintegral_indicator_one hmU, ← lintegral_indicator_one hmU, L _ hI]
    exact P1 _ hI (fun γ g hγ => by simp only [Set.indicator_apply, Set.mem_preimage, hBi γ g hγ, Pi.one_apply])
  have T : ∫ g, B g ∂qm k n (p - 1) = ∫ g, B g ∂μ' := by
    let m0 : MeasurableSpace (G k n) := MeasurableSpace.comap B inferInstance
    have hm0 : m0 ≤ _ := hB.comap_le
    have hBs : StronglyMeasurable[m0] B := (comap_measurable B).stronglyMeasurable
    rw [integral_trim hm0 hBs, integral_trim hm0 hBs (μ := μ')]
    congr 1
    refine @Measure.ext _ m0 _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm0 hs, trim_measurableSet_eq hm0 hs]
    obtain ⟨U, hU, rfl⟩ := hs
    exact key U hU
  rw [integral_congr_ae hA, integral_tsum (fun ξ => (hF ξ).aestronglyMeasurable)
    (by rw [← lintegral_tsum (fun ξ => (hF ξ).enorm.aemeasurable), I1]; exact fin.ne), T, integral_sum_measure hBμ]
  congr 1; funext ξ
  exact (integral_map (hum ξ).aemeasurable hB.aestronglyMeasurable).symm

end GeneralLinearForms.Proofs₂.UnfoldingCount
