import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt
  AbsoluteGrothendieck.SenDataFromTilt.Arch MvPowerSeries Filter Topology

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem prime_rpow_neg_half_le_torsionPointRadius_atEveryPrime (hp3 : 2 ≤ p) (n : ℕ) :
    (p : ℝ) ^ (-(1 / 2 : ℝ)) ≤ torsionPointRadius p n := by
  unfold torsionPointRadius
  apply Real.rpow_le_rpow_of_exponent_le (p_gt_one p).le
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hn := pow_succ_mul_sub_one_pos p n
  have h1 : (p : ℝ) ≤ (p : ℝ) ^ (n + 1) := le_self_pow₀ (by linarith) n.succ_ne_zero
  have h2 : (2 : ℝ) ≤ (p : ℝ) ^ (n + 1) * ((p : ℝ) - 1) := by nlinarith
  rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hn (by norm_num)]
  linarith

theorem levelRadius_le_torsionPointRadius_atEveryPrime (hp3 : 2 ≤ p) (n : ℕ) : AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n ≤ torsionPointRadius p n := by
  unfold torsionPointRadius AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius
  apply Real.rpow_le_rpow_of_exponent_le (p_gt_one p).le
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast hp3
  have h0 : (0 : ℝ) < (p : ℝ) ^ (n + 1) := pow_pos (by linarith) _
  push_cast
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (pow_succ_mul_sub_one_pos p n) h0]
  nlinarith
variable {p}

theorem tiltRadiiCofinal_holds_atEveryPrime : tiltRadiiCofinalAtEveryPrime := by
  intro p _ hp3 Cb _ _ _ _ _ _ TD
  have h1 := p_gt_one p
  have hvp := TD.norm_eps_sub_one
  refine ⟨?_, ?_, fun n => norm_sharpRadiusElement_eps_eq_rho TD n, levelRadius_le_torsionPointRadius_atEveryPrime p hp3, ?_, cyclotomicRadius_mono p, ?_⟩
  · rw [hvp]; exact Real.rpow_pos_of_pos (by linarith) _
  · rw [hvp]
    apply Real.rpow_lt_one_of_one_lt_of_neg h1
    have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (p : ℝ) / ((p : ℝ) - 1) := div_pos (by linarith) this
    linarith
  · intro n
    exact ⟨prime_rpow_neg_half_le_torsionPointRadius_atEveryPrime p hp3 n, rho_lt_one p n,
      sharpRadiusElement p TD (TD.eps 0 - 1) n, norm_sharpRadiusElement_eps_eq_rho TD n⟩
  · intro r hr
    exact ((tendsto_cyclotomicRadius_one p).eventually (lt_mem_nhds hr.2.1)).exists.imp fun _ h => h.le

end

end AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator
