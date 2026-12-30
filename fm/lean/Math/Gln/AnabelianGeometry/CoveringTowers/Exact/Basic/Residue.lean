import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact

variable {p : ℕ} [Fact p.Prime]

theorem toZMod_eq_zero_iff {c : ℤ_[p]} : c.toZMod = 0 ↔ (p : ℤ_[p]) ∣ c := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]

@[fun_prop]
theorem continuous_toZMod : Continuous (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  refine continuous_of_continuousAt_zero _ (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Metric.ball_mem_nhds 0 one_pos] with c hc
  rwa [map_zero, toZMod_eq_zero_iff, ← PadicInt.norm_lt_one_iff_dvd, ← mem_ball_zero_iff]

end MainClauses.AnabelianReciprocity.Tower.Exact
