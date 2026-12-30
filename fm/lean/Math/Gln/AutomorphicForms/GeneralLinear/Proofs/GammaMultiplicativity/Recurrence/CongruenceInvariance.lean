import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.Recurrence.LocalRelation
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.UnitMeans.Basic
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.SupportCutting.SquareZeroUnipotents

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical Topology
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.GodementJacquet GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.LocalZetaFunction GeneralLinearForms.IwahoriForms GeneralLinearForms.Proofs₂.TorusLaurentExpansion GeneralLinearForms.Proofs₂.L_k37

namespace GeneralLinearForms.Proofs₂.GammaRecurrenceRelation

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem integrableOn_units_comp_ai_mul (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (i : ℕ) (τ : (v.adicCompletion k)ˣ) (g : GL (Fin n) (v.adicCompletion k)) :
    IntegrableOn (fun x : v.adicCompletion k => if hx : x = 0 then 0 else F (ai n i (τ * Units.mk0 x hx) * g)) {x | ‖x‖ = 1} μ := by
  have := GeneralLinearForms.Proofs₂.SupportCuttingStep.proper (hb k) v
  have hK : IsCompact {x : v.adicCompletion k | ‖x‖ = 1} := by
    have : {x : v.adicCompletion k | ‖x‖ = 1} = Metric.sphere 0 1 := by ext x; simp
    rw [this]; exact isCompact_sphere _ _
  refine ContinuousOn.integrableOn_compact hK fun x₀ hx₀ => ?_
  obtain ⟨t, ht, hl⟩ := hF g
  have hn₀ : ‖x₀‖ = 1 := hx₀
  have h0 : x₀ ≠ 0 := ne0 hn₀
  refine (continuousWithinAt_const (b := F (ai n i (τ * Units.mk0 x₀ h0) * g))).congr_of_eventuallyEq ?_ (by simp [h0])
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x₀ (norm_pos_iff.2 ht)), self_mem_nhdsWithin] with x hx hx1
  have hx0 : x ≠ 0 := ne0 hx1
  rw [dif_neg hx0]
  have e : τ * Units.mk0 x hx0 = τ * Units.mk0 x₀ h0 * ((Units.mk0 x₀ h0)⁻¹ * Units.mk0 x hx0) := by
    rw [mul_assoc, mul_inv_cancel_left]
  rw [e, singleEntryDiagonal_mul hm]
  refine hl _ (ai_mem_Kl_of_norm_sub_one_le hc i _ t ?_ ?_) _
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, norm_mul, norm_inv]
    rw [hx1, hn₀]; simp
  · simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    have : x₀⁻¹ * x - 1 = x₀⁻¹ * (x - x₀) := by field_simp
    rw [this, norm_mul, norm_inv, hn₀, inv_one, one_mul]
    simpa [dist_eq_norm] using hx

theorem sum_mul_unitMean_exponents_eq_zero (hb : St_bas) (hc : St_cmp) (hm : St_mat) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] {F : GL (Fin n) (v.adicCompletion k) → ℂ} (hF : Mid F)
    (ϖ : (v.adicCompletion k)ˣ) (i : ℕ) (s : Finset ℕ) (c : ℕ → ℂ) (J : ℕ → ℕ) (g : GL (Fin n) (v.adicCompletion k))
    (h : ∀ u : (v.adicCompletion k)ˣ, ‖u.val‖ = 1 → ∑ a ∈ s, c a * F (ai n i (ϖ ^ J a * u) * g) = 0) : ∑ a ∈ s, c a * ak v μ ϖ i F g (J a) = 0 := by
  unfold ak
  simp only [← mul_div_assoc, ← Finset.sum_div, ← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (integrableOn_units_comp_ai_mul hb hc hm μ hF i (ϖ ^ J a) g).const_mul (c a)]
  have hms : MeasurableSet {x : v.adicCompletion k | ‖x‖ = 1} := measurableSet_eq_fun continuous_norm.measurable measurable_const
  rw [setIntegral_congr_fun (g := fun _ => (0 : ℂ)) hms fun x hx => ?_]
  · simp
  · have hx0 : x ≠ 0 := ne0 hx
    simp only [dif_neg hx0]
    exact h (Units.mk0 x hx0) hx

theorem small_pow (hb : St_bas) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) (B : ℝ) (hB : 0 ≤ B) : ∃ N : ℕ, ‖ϖ.val‖ ^ N * B ≤ 1 := by
  obtain ⟨w0, w1⟩ := nrm_lt hb v hϖ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (B + 1) by positivity) w1
  refine ⟨N, ?_⟩
  have : ‖ϖ.val‖ ^ N * (B + 1) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hN
  have h3 : 0 ≤ ‖ϖ.val‖ ^ N := by positivity
  nlinarith

theorem mid_of (hb : St_bas) (hc : St_cmp) {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {t : v.adicCompletion k} (t0 : t ≠ 0) (t1 : ‖t‖ ≤ 1)
    {F : GL (Fin n) (v.adicCompletion k) → ℂ} (h : ∀ κ' ∈ PrincipalCongruenceSubgroup₉ v n t, ∀ g, F (g * κ') = F g) : Mid F := by
  intro g
  obtain ⟨N, hN⟩ := small_pow hb hϖ (localMatrixSize v g * localMatrixSize v g) (mul_self_nonneg _)
  refine ⟨t * ϖ.val ^ N, mul_ne_zero t0 (pow_ne_zero _ ϖ.ne_zero), fun κ hκ x => ?_⟩
  have := h _ (Kl_conj hb hc v hκ g (szv_nonneg v g) (norm_entry_le_localMatrixSize v g) (norm_inv_entry_le_localMatrixSize v g) (t := t) ?_ t1) (x * g)
  · rw [← this]; congr 1; group
  · rw [norm_mul, norm_pow]
    calc _ = ‖t‖ * (‖ϖ.val‖ ^ N * (localMatrixSize v g * localMatrixSize v g)) := by ring
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hN (norm_nonneg _)
      _ = ‖t‖ := mul_one _

end GeneralLinearForms.Proofs₂.GammaRecurrenceRelation
