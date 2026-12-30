import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SenMatrix.GaussNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.SpectralNorms.ClosedFiniteExtensions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.B

open AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem rho_succ_pow (n : ℕ) : torsionPointRadius p (n + 1) ^ p = torsionPointRadius p n := by
  unfold torsionPointRadius
  have hp0 : (0 : ℝ) ≤ p := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hp0]
  congr 1
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h3 : (0 : ℝ) < (p : ℝ) ^ (n + 1) := by positivity
  rw [pow_succ]
  field_simp

theorem rpow_neg_one_div_sub_one_le_levelRadius (n : ℕ) : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ≤ torsionPointRadius p n := by
  unfold torsionPointRadius
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  apply Real.rpow_le_rpow_of_exponent_le h1.le
  have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have h3 : (1 : ℝ) ≤ (p : ℝ) ^ (n + 1) := one_le_pow₀ h1.le
  rw [neg_div, neg_div, neg_le_neg_iff, div_le_div_iff₀ (by positivity) h2]
  nlinarith

theorem norm_one_add_pow_sub_one_sub_pow_le {w : ℂ_[p]} (hw : ‖w‖ ≤ 1) :
    ‖(1 + w) ^ p - 1 - w ^ p‖ ≤ (p : ℝ)⁻¹ * ‖w‖ := by
  have hp := (Fact.out : p.Prime)
  have e : (1 + w) ^ p - 1 - w ^ p =
      ∑ k ∈ Finset.Ioo 0 p, w ^ k * (p.choose k : ℂ_[p]) := by
    rw [add_comm, add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hp.pos]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, mul_one]
    rw [Finset.Ico_add_one_left_eq_Ioo]
    ring
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk => ?_
  obtain ⟨hk0, hkp⟩ := Finset.mem_Ioo.1 hk
  obtain ⟨m, hm⟩ := hp.dvd_choose_self hk0.ne' hkp
  rw [hm, Nat.cast_mul, norm_mul, norm_mul, AbsoluteGrothendieck.PadicGaloisTowers.SpectralNorms.norm_prime_padicComplex₉, norm_pow]
  have h1 : ‖(m : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one ℂ_[p] m
  have h2 : ‖w‖ ^ k ≤ ‖w‖ := by
    calc ‖w‖ ^ k ≤ ‖w‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg _) hw hk0
      _ = ‖w‖ := pow_one _
  have h3 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  calc ‖w‖ ^ k * ((p : ℝ)⁻¹ * ‖(m : ℂ_[p])‖) ≤ ‖w‖ * ((p : ℝ)⁻¹ * 1) := by
        gcongr
    _ = (p : ℝ)⁻¹ * ‖w‖ := by ring

theorem torsion_norm_le_levelRadius_of_one_add_pow_eq_one (n : ℕ) : ∀ w : ℂ_[p], (1 + w) ^ (p ^ n) = 1 → ‖w‖ ≤ torsionPointRadius p n := by
  induction n with
  | zero =>
    intro w hw
    rw [pow_zero, pow_one, add_eq_left] at hw
    rw [hw, norm_zero]
    unfold torsionPointRadius
    positivity
  | succ n ih =>
    intro w hw
    have hw1 : ‖w‖ < 1 := by
      have := AbsoluteGrothendieck.SenOperatorRankOne.Inst.norm_sub_one_lt_one_of_pow_prime_pow_eq_one₂ (n + 1) (1 + w) hw
      rwa [add_sub_cancel_left] at this
    have hih : ‖(1 + w) ^ p - 1‖ ≤ torsionPointRadius p n := by
      apply ih
      rw [add_sub_cancel, ← pow_mul, ← pow_succ']
      exact hw
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hpos : 0 < ‖w‖ := lt_of_le_of_lt (by unfold torsionPointRadius; positivity) hlt
    have hwp : torsionPointRadius p n < ‖w‖ ^ p := by
      rw [← rho_succ_pow p n]
      exact pow_lt_pow_left₀ hlt (by unfold torsionPointRadius; positivity) (Fact.out : p.Prime).ne_zero
    have hge : (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) < ‖w‖ := (rpow_neg_one_div_sub_one_le_levelRadius p (n + 1)).trans_lt hlt
    have hdom : (p : ℝ)⁻¹ * ‖w‖ < ‖w‖ ^ p := by
      have hp1 : (1 : ℕ) ≤ p := (Fact.out : p.Prime).one_lt.le
      have e1 : ‖w‖ ^ p = ‖w‖ ^ (p - 1) * ‖w‖ := by
        rw [← pow_succ, Nat.sub_add_cancel hp1]
      rw [e1]
      refine mul_lt_mul_of_pos_right ?_ hpos
      have h2 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have e2 : ((p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))) ^ (p - 1) = (p : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_sub hp1, Nat.cast_one]
        rw [div_mul_cancel₀ _ h2.ne', Real.rpow_neg_one]
      rw [← e2]
      have hp1' : p - 1 ≠ 0 := by
        have := (Fact.out : p.Prime).two_le
        omega
      exact pow_lt_pow_left₀ hge (by positivity) hp1'
    have hb := norm_one_add_pow_sub_one_sub_pow_le p hw1.le
    have hle : ‖w ^ p‖ ≤ max ‖(1 + w) ^ p - 1‖ ‖(1 + w) ^ p - 1 - w ^ p‖ :=
      calc ‖w ^ p‖ = ‖((1 + w) ^ p - 1) + -((1 + w) ^ p - 1 - w ^ p)‖ := by congr 1; ring
        _ ≤ max ‖(1 + w) ^ p - 1‖ ‖-((1 + w) ^ p - 1 - w ^ p)‖ :=
          IsUltrametricDist.norm_add_le_max _ _
        _ = max ‖(1 + w) ^ p - 1‖ ‖(1 + w) ^ p - 1 - w ^ p‖ := by rw [norm_neg]
    rw [norm_pow] at hle
    rcases le_max_iff.1 hle with h | h <;> linarith

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.B
