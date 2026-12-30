import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.IntermediateStatements

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padicInt_norm_p_sq : ‖((p : ℤ_[p]) ^ 2)‖ = (p : ℝ) ^ (-2 : ℤ) := by
  rw [PadicInt.norm_p_pow]; norm_num

theorem tendsto_p_sq_pow_zero : Tendsto (fun n : ℕ => ((p : ℤ_[p]) ^ 2) ^ n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [padicInt_norm_p_sq]
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  exact zpow_lt_one_of_neg₀ hp (by norm_num)

def onePlusPSqExp : ℤ_[p] → ℤ_[p] := fun t =>
  (PadicInt.addChar_of_value_at_one (p := p) ((p : ℤ_[p]) ^ 2) (tendsto_p_sq_pow_zero p) : AddChar ℤ_[p] ℤ_[p]) t

theorem onePlusPSqExp_one : onePlusPSqExp p 1 = 1 + (p : ℤ_[p]) ^ 2 :=
  PadicInt.addChar_of_value_at_one_def _

theorem continuous_onePlusPSqExp : Continuous (onePlusPSqExp p) :=
  PadicInt.continuous_addChar_of_value_at_one _

theorem onePlusPSqExp_natCast (n : ℕ) : onePlusPSqExp p n = (1 + (p : ℤ_[p]) ^ 2) ^ n := by
  have : (n : ℤ_[p]) = n • (1 : ℤ_[p]) := by simp
  rw [this, onePlusPSqExp, AddChar.map_nsmul_eq_pow, ← onePlusPSqExp, onePlusPSqExp_one]

theorem isExp_onePlusPSqExp : IsExp p (onePlusPSqExp p) ∧ onePlusPSqExp p 1 = 1 + (p : ℤ_[p]) ^ 2 := by
  have hp := (Fact.out : p.Prime)
  refine ⟨⟨continuous_onePlusPSqExp p, fun s t => AddChar.map_add_eq_mul _ s t, fun t => ?_, ?_⟩, onePlusPSqExp_one p⟩
  · have hcl : IsClosed {u : ℤ_[p] | ‖u - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)} :=
      isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
    refine PadicInt.denseRange_natCast.induction_on (p := fun t => onePlusPSqExp p t ∈ U2 p) t
      (hcl.preimage (continuous_onePlusPSqExp p)) fun n => ?_
    show ‖onePlusPSqExp p n - 1‖ ≤ (p : ℝ) ^ (-2 : ℤ)
    obtain ⟨c, hc⟩ := sub_dvd_pow_sub_pow (1 + (p : ℤ_[p]) ^ 2) 1 n
    rw [one_pow] at hc
    rw [onePlusPSqExp_natCast, hc, add_sub_cancel_left, norm_mul, padicInt_norm_p_sq]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one c)
  · rw [onePlusPSqExp_one]
    intro h
    have h2 : (p : ℤ_[p]) ^ 2 = 0 := by linear_combination h
    exact pow_ne_zero 2 (Nat.cast_ne_zero.2 hp.ne_zero) h2

end
end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism
