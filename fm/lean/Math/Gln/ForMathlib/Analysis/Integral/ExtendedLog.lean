import Gln.ForMathlib.Compatibility02.Lemmas

theorem ENNReal.log_enorm_of_ne_zero {F : Type*} [NormedAddCommGroup F] {a : F}
    (ha : a ≠ 0) : ENNReal.log ‖a‖ₑ = Real.log ‖a‖ := by
  rw [← ofReal_norm, ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr ha)]

namespace Real

noncomputable def extendedLog (r : ℝ) : EReal := ENNReal.log (ENNReal.ofReal r)

variable {a r : ℝ}

theorem extendedLog_of_pos (hr : 0 < r) : r.extendedLog = r.log := ENNReal.log_ofReal_of_pos hr

theorem extendedLog_of_nonpos (hr : r ≤ 0) : r.extendedLog = ⊥ := by
  simp [extendedLog, hr]

theorem extendedLog_ne_top (r : ℝ) : r.extendedLog ≠ ⊤ := by
  simp [extendedLog, -ENNReal.log_ofReal]

theorem extendedLog_exp (a : ℝ) : a.exp.extendedLog = a := by
  rw [extendedLog_of_pos a.exp_pos, log_exp]

theorem extendedLog_le_coe_iff : r.extendedLog ≤ (a : EReal) ↔ r ≤ a.exp := by
  rw [← extendedLog_exp, extendedLog, extendedLog, ENNReal.log_le_log_iff, ENNReal.ofReal_le_ofReal_iff a.exp_nonneg]

theorem continuous_extendedLog : Continuous extendedLog :=
  ENNReal.continuous_log.comp ENNReal.continuous_ofReal

end Real
