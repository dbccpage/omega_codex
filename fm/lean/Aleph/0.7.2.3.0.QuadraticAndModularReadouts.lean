import Aleph.«1.2.0.0.67.StagingBridge»
import Aleph.«0.4.4.0.99.PresentationRelativity»

/-! Integer readouts use the existing OmegaCodex owners. The lookup price uses a supplied grid size and cost. -/
set_option autoImplicit false

namespace Anomalon.Quadratic
export OmegaCodex.Recovery
  (int_sq_nonneg sq_sum_le_twice BitClause chsh_sq_le_eight_of_bitClause
   counting_table_violates_bitClause all_agree_table_meets_bitClause counting_table_capacity_eight)
export OmegaCodex.Bridge
  (Rt2 sqrt2 rt2add rt2sub rt2mul rt2conj rt2double rt2pos rt2lt sqrt2_squares_to_two
   conj_involutive sqrt2_times rt2double_add gQuad gConj gMid2 cmpPlus cmpMinus cross_identity
   polarization_identity sum_sq_identity quadratic_readout_sqrt2_homogeneous quadratic_readout_conserves
   rt2mul_comm rt2conj_mul rt2mul_assoc gConj_mul quartic_rival_not_conserved c1 c2
   conjugate_state_divergence conjugate_readout_reverses_order gMid_not_multiplicative
   no_integer_scalar_squares_to_two shared_part_has_no_integer_normalizer)

-- Scaling by sqrt2 gives four times the original total; no probability normalization.
theorem quadratic_readout_conserves_scaled (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) :=
  OmegaCodex.Bridge.quadratic_readout_conserves_normalized x y

end Anomalon.Quadratic

namespace Anomalon.Modular
export OmegaCodex.ReadoutDescent
  (modRead mod_descends_of_dvd mod_not_descends mod_descends_iff_general mod_descends_without_dvd_N
   fixture_twelve_four_two fixture_twelve_four_three)
end Anomalon.Modular

namespace Anomalon.WrittenPrice
-- Arithmetic for a declared formula; no algorithm or measured lookup cost is supplied.
def rounds (n m : Nat) : Nat := n * m - 1
def lookupBudget (n m c : Nat) : Nat := rounds n m * (n * m * (1 + c))
theorem rounds_lt_of_pos (n m : Nat) (h : 0 < n * m) : rounds n m < n * m := by
  unfold rounds
  omega
theorem price_arith (a c : Nat) : a + (a - 1) * (a * (1 + c)) ≤ a * (a * (1 + c)) := by
  cases a with
  | zero => simp
  | succ a' =>
    have hb : a' + 1 ≤ (a' + 1) * (1 + c) := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.add_sub_cancel, Nat.succ_mul a' ((a' + 1) * (1 + c))]
    omega
theorem price_written (n m c : Nat) :
    n * m + lookupBudget n m c ≤ n * m * (n * m * (1 + c)) := by
  unfold lookupBudget rounds
  exact price_arith (n * m) c
end Anomalon.WrittenPrice
