import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalIntertwining.ShellIntegral.ShellVolume

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]
variable {μ : Measure K} [μ.IsAddHaarMeasure] {Q : ℝ} {χ : K → ℂ} {ρ : ℝ}

theorem isCompact_Bl (Q : ℝ) (j : ℤ) : IsCompact (NormPowerBall K Q j) := by
  have : NormPowerBall K Q j = Metric.closedBall 0 (Q ^ j) := by ext; simp [NormPowerBall]
  rw [this]; exact isCompact_closedBall _ _

theorem inner (H : Hy μ Q χ ρ) (d : ℤ) (hd : ∀ l : ℤ, Q ^ (-l) ≤ ρ ↔ d ≤ l) (l : ℤ) (y : K) (hy : y ∈ NormShell₂ K Q l) :
    ∫ u in NormShell₂ K Q 0, conj (χ (u * y⁻¹)) ∂μ = (if d ≤ l then 1 else 0) - ((Q⁻¹ : ℝ) : ℂ) * (if d ≤ l + 1 then 1 else 0) := by
  have hn : ‖y⁻¹‖ = Q ^ (-l) := by rw [norm_inv, show ‖y‖ = Q ^ l from hy, _root_.zpow_neg]
  have hc : Continuous fun u => conj (χ (u * y⁻¹)) := continuous_conj.comp (H.cont.comp (continuous_id.mul continuous_const))
  have e1 : Q ^ (0 : ℤ) * ‖y⁻¹‖ ≤ ρ ↔ d ≤ l := by rw [zpow_zero, one_mul, hn]; exact hd l
  have e2 : Q ^ ((0 : ℤ) - 1) * ‖y⁻¹‖ ≤ ρ ↔ d ≤ l + 1 := by
    rw [hn, ← zpow_add₀ H.Q0.ne', show (0 : ℤ) - 1 + -l = -(l + 1) by ring]; exact hd _
  rw [sl_eq H 0, integral_diff (measurableSet_Bl _ _) (hc.continuousOn.integrableOn_compact (isCompact_Bl Q 0)) (normPowerBall_pred_subset H 0), orth H, orth H,
    if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  split_ifs <;> simp

theorem outer (H : Hy μ Q χ ρ) (l : ℤ) (u : K) (hu : u ∈ NormShell₂ K Q 0) :
    ∫ y in NormShell₂ K Q l, conj (χ (u * y⁻¹)) ∂μ = ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) ∂μ := by
  have hu1 : ‖u‖ = 1 := by rw [show ‖u‖ = Q ^ (0 : ℤ) from hu, zpow_zero]
  rw [← integral_indicator (sl_meas Q l), ← integral_indicator (sl_meas Q l), ← scal H u⁻¹ (by rw [norm_inv, hu1, inv_one]) ((NormShell₂ K Q l).indicator fun y => conj (χ y⁻¹))]
  congr 1; funext y
  have hm : u⁻¹ * y ∈ NormShell₂ K Q l ↔ y ∈ NormShell₂ K Q l := by
    show ‖u⁻¹ * y‖ = _ ↔ ‖y‖ = _
    rw [norm_mul, norm_inv, hu1, inv_one, one_mul]
  by_cases hy : y ∈ NormShell₂ K Q l
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hm.2 hy), mul_inv, inv_inv]
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun q => hy (hm.1 q)]

theorem sl_top (H : Hy μ Q χ ρ) (j : ℤ) : μ (NormShell₂ K Q j) < ⊤ :=
  lt_of_le_of_lt (measure_mono fun y hy => (show ‖y‖ = Q ^ j from hy).le) (measure_normPowerBall_ne_top H j).lt_top

theorem fubini_integral_shell_conj_char_inv (H : Hy μ Q χ ρ) (d : ℤ) (hd : ∀ l : ℤ, Q ^ (-l) ≤ ρ ↔ d ≤ l) (l : ℤ) :
    (Q ^ (0 : ℤ) * (1 - Q⁻¹)) • ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) ∂μ = (Q ^ l * (1 - Q⁻¹)) • ((if d ≤ l then 1 else 0) - ((Q⁻¹ : ℝ) : ℂ) * (if d ≤ l + 1 then 1 else 0) : ℂ) := by
  haveI : IsFiniteMeasure (μ.restrict (NormShell₂ K Q 0)) := ⟨by rw [Measure.restrict_apply_univ]; exact sl_top H 0⟩
  haveI : IsFiniteMeasure (μ.restrict (NormShell₂ K Q l)) := ⟨by rw [Measure.restrict_apply_univ]; exact sl_top H l⟩
  have hm : Measurable (Function.uncurry fun u y : K => conj (χ (u * y⁻¹))) :=
    continuous_conj.measurable.comp (H.cont.measurable.comp (measurable_fst.mul measurable_snd.inv))
  have hint : Integrable (Function.uncurry fun u y : K => conj (χ (u * y⁻¹))) ((μ.restrict (NormShell₂ K Q 0)).prod (μ.restrict (NormShell₂ K Q l))) :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => by simp [Function.uncurry, H.nrm])
  have sw := integral_integral_swap hint
  rw [setIntegral_congr_fun (sl_meas Q 0) (fun u hu => outer H l u hu), setIntegral_const,
    setIntegral_congr_fun (sl_meas Q l) (fun y hy => inner H d hd l y hy), setIntegral_const, measureReal_shell H, measureReal_shell H] at sw
  exact sw

theorem exists_int_zpow_neg_le_iff (hQ : 1 < Q) (hρ : 0 < ρ) : ∃ d : ℤ, ∀ l : ℤ, Q ^ (-l) ≤ ρ ↔ d ≤ l :=
  ⟨⌈-(Real.log ρ / Real.log Q)⌉, fun l => by
    have hl : 0 < Real.log Q := Real.log_pos hQ
    rw [Int.ceil_le, ← Real.log_le_log_iff (zpow_pos (by linarith) _) hρ, Real.log_zpow, neg_le, le_div_iff₀ hl]
    push_cast; rfl⟩

theorem pure (H : Hy μ Q χ ρ) : ∃ d : ℤ, ∀ l : ℤ, ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ =
    if d ≤ l then 1 - 1 / (Q : ℂ) else if l + 1 = d then -1 / (Q : ℂ) else 0 := by
  obtain ⟨d, hd⟩ := exists_int_zpow_neg_le_iff H.Q1 H.pos
  refine ⟨d, fun l => ?_⟩
  have e : ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((‖y‖⁻¹ : ℝ) : ℂ) ∂μ = ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) * ((Q ^ (-l) : ℝ) : ℂ) ∂μ :=
    setIntegral_congr_fun (sl_meas Q l) fun y hy => by
      rw [show ‖y‖ = Q ^ l from hy, _root_.zpow_neg]
  rw [e, integral_mul_const]
  have sw := fubini_integral_shell_conj_char_inv H d hd l
  rw [Complex.real_smul, Complex.real_smul, zpow_zero, one_mul] at sw
  have ha : (((1 - Q⁻¹ : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 (inv_lt_one_of_one_lt₀ H.Q1)).ne'
  have hI : ∫ y in NormShell₂ K Q l, conj (χ y⁻¹) ∂μ = ((Q ^ l : ℝ) : ℂ) * ((if d ≤ l then 1 else 0) - ((Q⁻¹ : ℝ) : ℂ) * (if d ≤ l + 1 then 1 else 0)) := by
    apply mul_left_cancel₀ ha
    rw [sw, Complex.ofReal_mul]; ring
  rw [hI, mul_right_comm, ← Complex.ofReal_mul, ← zpow_add₀ H.Q0.ne', add_neg_cancel, zpow_zero, Complex.ofReal_one, one_mul]
  by_cases h1 : d ≤ l
  · rw [if_pos h1, if_pos h1, if_pos (by omega : d ≤ l + 1)]; simp
  · by_cases h2 : l + 1 = d
    · rw [if_neg h1, if_neg h1, if_pos h2, if_pos h2.ge]; simp [neg_div]
    · rw [if_neg h1, if_neg h1, if_neg h2, if_neg (by omega : ¬ d ≤ l + 1)]; simp

end GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum
