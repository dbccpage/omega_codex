import Gln.AutomorphicForms.GeneralLinear.Proofs.AdelicAnalysis.IdeleIntegral.DyadicBounds

open NumberField IsDedekindDomain Filter RamanujanSelberg MeasureTheory NumberField.mixedEmbedding NumberField.InfinitePlace
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleIntegralInfinitePlaces
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis

theorem main : St_bas → AllIdeleLogNormProperties → St_cpt → DyadicProductSummable → ArchimedeanDecayIntegralFinite := by
  intro hbas _ hcpt hs k _ _ _ σ hσ
  obtain ⟨N₀, hN⟩ := hs (InfinitePlace k) σ (fun w => mult w) hσ
    (fun w => ⟨by unfold mult; split_ifs <;> norm_num, by unfold mult; split_ifs <;> norm_num⟩)
  refine ⟨N₀ * Fintype.card (InfinitePlace k), ?_⟩
  set μ : Measure (Ad k)ˣ := Measure.haar with hμ
  set T : (InfinitePlace k → ℤ) → ℝ := fun j =>
    ∏ w : InfinitePlace k, (2 : ℝ) ^ (σ * (mult w : ℕ) * ((j w : ℝ) + 1)) / (1 + (2 : ℝ) ^ (j w)) ^ N₀ with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => Finset.prod_nonneg fun w _ => by positivity
  have hA0 : μ (DyadicPiece (k := k) 0) < ⊤ := lt_of_le_of_lt (measure_mono A0_sub) (hcpt k 2 0).measure_lt_top
  have hAj : ∀ j, μ (DyadicPiece (k := k) j) ≤ μ (DyadicPiece (k := k) 0) := fun j => by
    obtain ⟨s, hs⟩ := shift (hbas k) j
    exact (measure_mono hs).trans (measure_preimage_mul μ s _).le
  calc ∫⁻ a in H0 k, ENNReal.ofReal (((1 + ‖pinf a.val‖) ^ (N₀ * Fintype.card (InfinitePlace k)))⁻¹ * Real.exp (σ * ln a)) ∂μ
      ≤ ∫⁻ a in ⋃ j, DyadicPiece (k := k) j,
          ENNReal.ofReal (((1 + ‖pinf a.val‖) ^ (N₀ * Fintype.card (InfinitePlace k)))⁻¹ * Real.exp (σ * ln a)) ∂μ :=
        lintegral_mono_set fun a h => cover a h
    _ ≤ ∑' j, ∫⁻ a in DyadicPiece (k := k) j,
          ENNReal.ofReal (((1 + ‖pinf a.val‖) ^ (N₀ * Fintype.card (InfinitePlace k)))⁻¹ * Real.exp (σ * ln a)) ∂μ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (T j) * μ (DyadicPiece (k := k) 0) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        calc _ ≤ ∫⁻ _ in DyadicPiece (k := k) j, ENNReal.ofReal (T j) ∂μ :=
              setLIntegral_mono measurable_const fun a h => ENNReal.ofReal_le_ofReal (bound σ hσ N₀ j h)
          _ = ENNReal.ofReal (T j) * μ (DyadicPiece (k := k) j) := setLIntegral_const _ _
          _ ≤ _ := mul_le_mul_right (hAj j) _
    _ = ENNReal.ofReal (∑' j, T j) * μ (DyadicPiece (k := k) 0) := by
        rw [ENNReal.tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg hT0 hN]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA0

end GeneralLinearForms.Proofs₂.IdeleIntegralInfinitePlaces
