import Gln.AutomorphicForms.GeneralLinear.LocalIntertwining.WhittakerFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K]

structure Hy (μ : Measure K) (Q : ℝ) (χ : K → ℂ) (ρ : ℝ) : Prop where
  Q1 : 1 < Q
  sc : ∀ a : K, a ≠ 0 → μ.map (a * ·) = ENNReal.ofReal ‖a‖⁻¹ • μ
  ul : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖
  val : ∀ x : K, x ≠ 0 → ∃ j : ℤ, ‖x‖ = Q ^ j
  ex : ∀ j : ℤ, ∃ x : K, ‖x‖ = Q ^ j
  m1 : μ {y | ‖y‖ ≤ 1} = 1
  cont : Continuous χ
  nrm : ∀ x, ‖χ x‖ = 1
  pos : 0 < ρ
  add : ∀ x y, χ (x + y) = χ x * χ y
  one : ∀ x, ‖x‖ ≤ ρ → χ x = 1
  non : ∀ x, ρ < ‖x‖ → ∃ y, ‖y‖ ≤ 1 ∧ χ (x * y) ≠ 1

def NormPowerBall (K : Type) [NormedField K] (Q : ℝ) (j : ℤ) : Set K := {y | ‖y‖ ≤ Q ^ j}
def NormShell₂ (K : Type) [NormedField K] (Q : ℝ) (j : ℤ) : Set K := {y | ‖y‖ = Q ^ j}

theorem measurableSet_Bl (Q : ℝ) (j : ℤ) : MeasurableSet (NormPowerBall K Q j) := (isClosed_le continuous_norm continuous_const).measurableSet
theorem sl_meas (Q : ℝ) (j : ℤ) : MeasurableSet (NormShell₂ K Q j) := (isClosed_eq continuous_norm continuous_const).measurableSet

variable {μ : Measure K} [μ.IsAddHaarMeasure] {Q : ℝ} {χ : K → ℂ} {ρ : ℝ}

theorem Hy.Q0 (H : Hy μ Q χ ρ) : 0 < Q := zero_lt_one.trans H.Q1

theorem vol (H : Hy μ Q χ ρ) (j : ℤ) : μ (NormPowerBall K Q j) = ENNReal.ofReal (Q ^ j) := by
  obtain ⟨c, hc⟩ := H.ex j
  have c0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc; exact (zpow_pos H.Q0 j).ne hc
  have hB : MeasurableSet {y : K | ‖y‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have := congrArg (fun m => m {y : K | ‖y‖ ≤ 1}) (H.sc c⁻¹ (inv_ne_zero c0))
  rw [Measure.map_apply (measurable_const_mul _) hB, Measure.smul_apply, H.m1, smul_eq_mul, mul_one, norm_inv, inv_inv, hc] at this
  rw [← this]; congr 1; ext y
  simp only [NormPowerBall, Set.mem_preimage, Set.mem_setOf_eq, norm_mul, norm_inv, hc]
  rw [inv_mul_le_iff₀ (zpow_pos H.Q0 j), mul_one]

theorem measureReal_ball_eq_zpow (H : Hy μ Q χ ρ) (j : ℤ) : μ.real (NormPowerBall K Q j) = Q ^ j := by
  rw [measureReal_def, vol H, ENNReal.toReal_ofReal (zpow_pos H.Q0 j).le]

theorem scal (H : Hy μ Q χ ρ) (a : K) (ha : ‖a‖ = 1) (f : K → ℂ) : ∫ y, f (a * y) ∂μ = ∫ y, f y ∂μ := by
  have a0 : a ≠ 0 := by intro h; simp [h] at ha
  have h1 : μ.map (a * ·) = μ := by rw [H.sc a a0, ha]; simp
  conv_rhs => rw [← h1]
  exact ((Homeomorph.mulLeft₀ a a0).measurableEmbedding.integral_map f).symm

theorem add_mem_normPowerBall_iff (H : Hy μ Q χ ρ) (j : ℤ) {u u₀ : K} (h0 : u₀ ∈ NormPowerBall K Q j) : u + u₀ ∈ NormPowerBall K Q j ↔ u ∈ NormPowerBall K Q j := by
  constructor
  · intro h
    have := (H.ul (u + u₀) (-u₀)).trans (max_le h (by rw [norm_neg]; exact h0))
    rwa [add_neg_cancel_right] at this
  · intro h; exact (H.ul u u₀).trans (max_le h h0)

theorem orth (H : Hy μ Q χ ρ) (j : ℤ) (z : K) : ∫ u in NormPowerBall K Q j, conj (χ (u * z)) ∂μ = if Q ^ j * ‖z‖ ≤ ρ then ((Q ^ j : ℝ) : ℂ) else 0 := by
  split_ifs with h
  · have : ∀ u ∈ NormPowerBall K Q j, conj (χ (u * z)) = 1 := fun u hu => by
      rw [H.one _ (by rw [norm_mul]; exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans h), map_one]
    rw [setIntegral_congr_fun (measurableSet_Bl Q j) this, setIntegral_const, measureReal_ball_eq_zpow H, Complex.real_smul, mul_one]
  · obtain ⟨c, hc⟩ := H.ex j
    obtain ⟨y, hy, hne⟩ := H.non (c * z) (by rw [norm_mul, hc]; exact not_le.1 h)
    have h0 : c * y ∈ NormPowerBall K Q j := by
      show ‖c * y‖ ≤ _
      rw [norm_mul, hc]; exact mul_le_of_le_one_right (zpow_pos H.Q0 j).le hy
    have e : ∀ u, (NormPowerBall K Q j).indicator (fun u => conj (χ (u * z))) (u + c * y) = conj (χ (c * y * z)) * (NormPowerBall K Q j).indicator (fun u => conj (χ (u * z))) u := fun u => by
      by_cases hu : u ∈ NormPowerBall K Q j
      · rw [Set.indicator_of_mem ((add_mem_normPowerBall_iff H j h0).2 hu), Set.indicator_of_mem hu, add_mul, H.add, map_mul, mul_comm]
      · rw [Set.indicator_of_notMem (fun q => hu ((add_mem_normPowerBall_iff H j h0).1 q)), Set.indicator_of_notMem hu, mul_zero]
    have := integral_add_right_eq_self (μ := μ) ((NormPowerBall K Q j).indicator (fun u => conj (χ (u * z)))) (c * y)
    simp_rw [e] at this
    rw [integral_const_mul, integral_indicator (measurableSet_Bl Q j)] at this
    by_contra hJ
    have h1 := mul_right_cancel₀ hJ (this.trans (one_mul _).symm)
    have h2 := congrArg conj h1
    rw [Complex.conj_conj, map_one, mul_right_comm] at h2
    exact hne h2

theorem sl_eq (H : Hy μ Q χ ρ) (j : ℤ) : NormShell₂ K Q j = NormPowerBall K Q j \ NormPowerBall K Q (j - 1) := by
  ext y; constructor
  · intro h
    have h' : ‖y‖ = Q ^ j := h
    refine ⟨h'.le, fun q => ?_⟩
    have q' : ‖y‖ ≤ Q ^ (j - 1) := q
    rw [h', zpow_le_zpow_iff_right₀ H.Q1] at q'; omega
  · rintro ⟨h1, h2⟩
    have h1' : ‖y‖ ≤ Q ^ j := h1
    have h2' : ¬ ‖y‖ ≤ Q ^ (j - 1) := h2
    have y0 : y ≠ 0 := by rintro rfl; exact h2' (by rw [norm_zero]; exact (zpow_pos H.Q0 _).le)
    obtain ⟨i, hi⟩ := H.val y y0
    rw [hi, zpow_le_zpow_iff_right₀ H.Q1] at h1' h2'
    show ‖y‖ = _
    rw [hi, show i = j by omega]

theorem normPowerBall_pred_subset (H : Hy μ Q χ ρ) (j : ℤ) : NormPowerBall K Q (j - 1) ⊆ NormPowerBall K Q j := fun y hy =>
  le_trans (show ‖y‖ ≤ Q ^ (j - 1) from hy) ((zpow_le_zpow_iff_right₀ H.Q1).2 (by omega))

theorem measure_normPowerBall_ne_top (H : Hy μ Q χ ρ) (j : ℤ) : μ (NormPowerBall K Q j) ≠ ⊤ := by rw [vol H]; exact ENNReal.ofReal_ne_top

theorem measureReal_shell (H : Hy μ Q χ ρ) (j : ℤ) : μ.real (NormShell₂ K Q j) = Q ^ j * (1 - Q⁻¹) := by
  rw [sl_eq H, measureReal_diff (normPowerBall_pred_subset H j) (measurableSet_Bl Q _) (measure_normPowerBall_ne_top H j), measureReal_ball_eq_zpow H, measureReal_ball_eq_zpow H, zpow_sub_one₀ H.Q0.ne']; ring

end GeneralLinearForms.Proofs₂.LocalIntertwiningGaussSum
