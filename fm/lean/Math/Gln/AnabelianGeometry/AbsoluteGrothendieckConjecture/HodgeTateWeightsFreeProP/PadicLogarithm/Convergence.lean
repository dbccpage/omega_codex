import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

variable {p : ℕ} [Fact p.Prime]

def logOneAddCoeff (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ_[p] :=
  if k = 0 then 0 else (-1) ^ (k + 1) / (k : ℂ_[p])

theorem norm_natCast_prime_padicComplex_eq_inv : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' (p := p) (p : ℚ_[p])
  rw [Padic.norm_p] at h
  simpa using h

theorem norm_logOneAddCoeff_le (k : ℕ) : ‖logOneAddCoeff p k‖ ≤ k := by
  unfold logOneAddCoeff
  split_ifs with h
  · simp
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact inv_norm_natCast_le_self (Cp := ℂ_[p]) norm_natCast_prime_padicComplex_eq_inv h

theorem summable_natCast_mul_geometric {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
  have := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (by rwa [Real.norm_eq_abs, abs_of_nonneg h0])
  simpa using this

theorem summable_norm_logOneAddCoeff_mul_pow {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => ‖logOneAddCoeff p k * x ^ k‖) := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_natCast_mul_geometric (norm_nonneg x) hx)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_logOneAddCoeff_le k) (by positivity)

theorem summable_logOneAddCoeff_mul_pow {x : ℂ_[p]} (hx : ‖x‖ < 1) :
    Summable (fun k : ℕ => logOneAddCoeff p k * x ^ k) :=
  (summable_norm_logOneAddCoeff_mul_pow hx).of_norm

theorem padicLogSeries_eq {u : ℂ_[p]} (hu : ‖u - 1‖ < 1) :
    padicLogSeries p u = ∑' k : ℕ, logOneAddCoeff p k * (u - 1) ^ k := by
  rw [(summable_logOneAddCoeff_mul_pow hu).tsum_eq_zero_add]
  unfold padicLogSeries
  simp only [logOneAddCoeff, if_true, zero_mul, zero_add, Nat.add_one_ne_zero, if_false]
  congr 1
  funext k
  push_cast
  ring

theorem add_two_mul_quarter_pow_le_half (k : ℕ) : ((k : ℝ) + 2) * (1 / 4) ^ (k + 1) ≤ 1 / 2 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have h : ((k : ℝ) + 1 + 2) * (1 / 4) ^ (k + 1 + 1) ≤ ((k : ℝ) + 2) * (1 / 4) ^ (k + 1) := by
      rw [pow_succ]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hq : (0 : ℝ) ≤ (1 / 4) ^ (k + 1) := by positivity
      nlinarith
    linarith

set_option maxHeartbeats 1000000 in
theorem norm_tsum_logOneAddCoeff_eq (x : ℂ_[p]) (hx4 : ‖x‖ ≤ 1 / 4) :
    ‖∑' k : ℕ, logOneAddCoeff p k * x ^ k‖ = ‖x‖ := by
  have hx1 : ‖x‖ < 1 := by linarith
  have hs := summable_logOneAddCoeff_mul_pow (p := p) hx1
  have hs1 : Summable (fun k : ℕ => logOneAddCoeff p (k + 1) * x ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr hs
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  have hc0 : logOneAddCoeff p 0 = 0 := by unfold logOneAddCoeff; exact if_pos rfl
  have hc1 : logOneAddCoeff p 1 = 1 := by
    unfold logOneAddCoeff
    rw [if_neg one_ne_zero, Nat.cast_one, div_one, pow_succ, pow_one, neg_mul_neg, mul_one]
  rw [hc0, hc1, zero_mul, zero_add, zero_add, one_mul, pow_one]
  have hTle : ‖∑' k : ℕ, logOneAddCoeff p (k + 1 + 1) * x ^ (k + 1 + 1)‖ ≤ ‖x‖ / 2 := by
    apply IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity)
    intro k
    rw [norm_mul, norm_pow]
    have h1 : ‖logOneAddCoeff p (k + 1 + 1)‖ ≤ (k : ℝ) + 2 := by
      have := norm_logOneAddCoeff_le (p := p) (k + 1 + 1)
      push_cast at this
      linarith
    have h2 : ‖x‖ ^ (k + 1) ≤ (1 / 4) ^ (k + 1) :=
      pow_le_pow_left₀ (norm_nonneg _) hx4 _
    have h3 := add_two_mul_quarter_pow_le_half k
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hxn : 0 ≤ ‖x‖ := norm_nonneg x
    have hp1 : 0 ≤ ‖x‖ ^ (k + 1) := by positivity
    rw [pow_succ]
    calc ‖logOneAddCoeff p (k + 1 + 1)‖ * (‖x‖ ^ (k + 1) * ‖x‖)
        ≤ ((k : ℝ) + 2) * (‖x‖ ^ (k + 1) * ‖x‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ((k : ℝ) + 2) * ((1 / 4) ^ (k + 1) * ‖x‖) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          exact mul_le_mul_of_nonneg_right h2 hxn
      _ = (((k : ℝ) + 2) * (1 / 4) ^ (k + 1)) * ‖x‖ := by ring
      _ ≤ (1 / 2) * ‖x‖ := mul_le_mul_of_nonneg_right h3 hxn
      _ = ‖x‖ / 2 := by ring
  by_cases hx0 : x = 0
  · have hT0 : ‖∑' k : ℕ, logOneAddCoeff p (k + 1 + 1) * x ^ (k + 1 + 1)‖ ≤ 0 := by
      simp [hx0]
    rw [hx0, zero_add, norm_zero]
    rw [hx0] at hT0
    exact le_antisymm hT0 (norm_nonneg _)
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlt : ‖∑' k : ℕ, logOneAddCoeff p (k + 1 + 1) * x ^ (k + 1 + 1)‖ < ‖x‖ := by linarith
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]

theorem prime_zpow_neg_two_le_quarter : (p : ℝ) ^ (-2 : ℤ) ≤ 1 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  rw [zpow_neg, zpow_two, one_div]
  apply inv_anti₀ (by norm_num)
  nlinarith

theorem LogNorm_thm : padicLogNormEq p := by
  intro u hu
  have hx4 : ‖u - 1‖ ≤ 1 / 4 := hu.trans prime_zpow_neg_two_le_quarter
  rw [padicLogSeries_eq (by linarith), norm_tsum_logOneAddCoeff_eq _ hx4]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
