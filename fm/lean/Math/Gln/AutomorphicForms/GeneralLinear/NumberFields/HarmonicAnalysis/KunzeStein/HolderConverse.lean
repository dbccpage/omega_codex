import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Basic
open Filter MeasureTheory Topology
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.KunzeStein
namespace Dual
variable {X : Type} [MeasurableSpace X] {m : Measure X} {p p' : ℝ} {C : ℝ≥0∞}

theorem fin {Ψ : X → ℝ≥0∞} {B : ℝ≥0∞} {t : ℝ} (ht : 0 < t) (hB : B < ∞) (hb : ∀ x, Ψ x ≤ B) {S : Set X} (hS : MeasurableSet S) (hm : m S < ∞)
    (hs : ∀ x ∉ S, Ψ x = 0) : ∫⁻ x, Ψ x ^ t ∂m < ∞ := by
  calc ∫⁻ x, Ψ x ^ t ∂m ≤ ∫⁻ x, S.indicator (fun _ => B ^ t) x ∂m := lintegral_mono fun x => by
        by_cases hx : x ∈ S
        · simpa [hx] using ENNReal.rpow_le_rpow (hb x) ht.le
        · simp [hs x hx, ht]
    _ < ∞ := by
        rw [lintegral_indicator_const hS]
        exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ht.le hB.ne) hm

theorem strong [SigmaFinite m] {Φ : X → ℝ≥0∞} (hp : p.HolderConjugate p') (hΦ : Measurable Φ)
    (h : ∀ F : X → ℝ≥0∞, Measurable F → (∃ B < ∞, ∀ x, F x ≤ B) → (∃ S, MeasurableSet S ∧ m S < ∞ ∧ ∀ x ∉ S, F x = 0) →
      ∫⁻ x, F x ^ p ∂m ≤ 1 → ∫⁻ x, F x * Φ x ∂m ≤ C) : ∫⁻ x, Φ x ^ p' ∂m ≤ C ^ p' := by
  have h0 := hp.pos
  have h0' := hp.symm.pos
  have h1' := hp.symm.sub_one_pos
  let Ψ : ℕ → X → ℝ≥0∞ := fun k => (spanningSets m k).indicator fun x => min (Φ x) k
  have hΨ : ∀ k, Measurable (Ψ k) := fun k => (hΦ.min measurable_const).indicator (measurableSet_spanningSets m k)
  have hle : ∀ k x, Ψ k x ≤ min (Φ x) k := fun k x => Set.indicator_le_self _ _ x
  have hz : ∀ k, ∀ x ∉ spanningSets m k, Ψ k x = 0 := fun k x hx => Set.indicator_of_notMem hx _
  have key : ∀ k, ∫⁻ x, Ψ k x ^ p' ∂m ≤ C ^ p' := by
    intro k
    have hI : ∫⁻ x, Ψ k x ^ p' ∂m < ∞ := fin h0' (ENNReal.natCast_lt_top k) (fun x => (hle k x).trans (min_le_right _ _))
      (measurableSet_spanningSets m k) (measure_spanningSets_lt_top m k) (hz k)
    generalize hIe : ∫⁻ x, Ψ k x ^ p' ∂m = I at hI
    rcases eq_or_ne I 0 with rfl | hI0
    · exact zero_le
    have hc : I ^ (-p⁻¹) ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hI0 hI.ne
    have := h (fun x => I ^ (-p⁻¹) * Ψ k x ^ (p' - 1)) (((hΨ k).pow_const _).const_mul _)
      ⟨I ^ (-p⁻¹) * (k : ℝ≥0∞) ^ (p' - 1), ENNReal.mul_lt_top hc.lt_top (ENNReal.rpow_lt_top_of_nonneg h1'.le (ENNReal.natCast_ne_top k)),
        fun x => by gcongr; exact (hle k x).trans (min_le_right _ _)⟩
      ⟨_, measurableSet_spanningSets m k, measure_spanningSets_lt_top m k, fun x hx => by simp [hz k x hx, h1']⟩
      (by
        simp only [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ← ENNReal.rpow_mul]
        rw [hp.symm.sub_one_mul_conj, lintegral_const_mul _ ((hΨ k).pow_const _), hIe, neg_mul, inv_mul_cancel₀ h0.ne', ENNReal.rpow_neg_one,
          ENNReal.inv_mul_cancel hI0 hI.ne])
    have h2 : I ^ p'⁻¹ ≤ C := by
      refine le_trans ?_ this
      calc I ^ p'⁻¹ = I ^ (-p⁻¹) * I := by
            rw [← hp.one_sub_inv, sub_eq_neg_add, ENNReal.rpow_add _ _ hI0 hI.ne, ENNReal.rpow_one]
        _ = ∫⁻ x, I ^ (-p⁻¹) * Ψ k x ^ p' ∂m := by rw [lintegral_const_mul _ ((hΨ k).pow_const _), hIe]
        _ ≤ _ := lintegral_mono fun x => by
            have e : Ψ k x ^ p' = Ψ k x ^ (p' - 1) * Ψ k x := by
              have := ENNReal.rpow_add_of_nonneg (x := Ψ k x) (p' - 1) 1 h1'.le zero_le_one
              rwa [sub_add_cancel, ENNReal.rpow_one] at this
            simp only [e, mul_assoc]
            gcongr
            exact (hle k x).trans (min_le_left _ _)
    have := ENNReal.rpow_le_rpow h2 h0'.le
    rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ h0'.ne', ENNReal.rpow_one] at this
  have ht : ∀ x, Tendsto (fun k => Ψ k x ^ p') atTop (𝓝 (Φ x ^ p')) := fun x => by
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    have : Tendsto (fun k : ℕ => min (Φ x) k) atTop (𝓝 (min (Φ x) ∞)) := tendsto_const_nhds.min ENNReal.tendsto_nat_nhds_top
    rw [min_eq_left le_top] at this
    exact this.congr' ((eventually_mem_spanningSets m x).mono fun k hk => (Set.indicator_of_mem hk (fun x => min (Φ x) k)).symm)
  calc ∫⁻ x, Φ x ^ p' ∂m = ∫⁻ x, liminf (fun k => Ψ k x ^ p') atTop ∂m := lintegral_congr fun x => (ht x).liminf_eq.symm
    _ ≤ liminf (fun k => ∫⁻ x, Ψ k x ^ p' ∂m) atTop := lintegral_liminf_le fun k => (hΨ k).pow_const _
    _ ≤ C ^ p' := liminf_le_of_frequently_le' (Frequently.of_forall key)
end Dual

theorem dual : St_dual := fun _ _ _ _ _ _ _ _ hp hΦ h => Dual.strong hp hΦ fun F hF _ _ h1 => h F hF h1
end GeneralLinearForms.KunzeStein
