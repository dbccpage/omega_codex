import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Closure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.ContractingElement

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem two_mul_mul_sq_le_of_mul_le {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {t M : ℝ} (_ht : 0 ≤ t) (hM : 0 ≤ M)
    (htM : t * M ≤ ((p : ℝ) ^ 2)⁻¹) : 2 * t * M ^ 2 ≤ M := by
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have h9 : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 9 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  nlinarith [mul_nonneg _ht hM]

theorem diffQuotCauchy_holds : diffQuotCauchy := by
  intro p _ hp3 R m0 U hG
  have hcont := cocycleOperatorTendstoOne_holds
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨a0, hyp360, ha0G, ha02, -, hBase⟩ := contractingElementExists_holds p hp3 R m0 U hG
  set u0 := ‖a0 - 1‖ with hyp497
  have hu0 : 0 < u0 := norm_pos_iff.mpr (sub_ne_zero.mpr hyp360)
  have hu02 : u0 ≤ ((p : ℝ) ^ 2)⁻¹ := norm_of_gam ha02
  have hpp : ((p : ℝ) ^ 2)⁻¹ ≤ (p : ℝ)⁻¹ :=
    inv_anti₀ hp0 (by nlinarith)
  have hu0p : u0 ≤ (p : ℝ)⁻¹ := hu02.trans hpp
  have hu01 : u0 ≤ 1 := hu0p.trans (inv_le_one_of_one_le₀ hp1.le)
  refine ⟨1 + Real.logb p (1 / u0), fun n => ?_⟩
  set an := a0 ^ p ^ (n + 3) with han
  set r := AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n with hr
  have hr0 : (p : ℝ)⁻¹ ≤ r := inv_prime_le_levelRadius n
  have hr1 : r < 1 := (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius_bounds (Fact.out : p.Prime) n).2
  have hrn : 0 ≤ r := le_trans (by positivity) hr0
  have hanG : isOneModPow p m0 an := isOneModPow_pow ha0G _
  have hαn : ‖an - 1‖ = ((p : ℝ) ^ (n + 3))⁻¹ * u0 := by
    rw [han, AbsoluteGrothendieck.SenOperatorRankOne.A.normPowSubOneEq_holds p hp3 a0 hu0p (p ^ (n + 3)), Nat.cast_pow, norm_pow,
      PadicInt.norm_p, inv_pow]
  set M := (p : ℝ) ^ (n + 1) / u0 with hM
  have hMc : (p : ℝ) ^ ((n : ℝ) + (1 + Real.logb p (1 / u0))) = M := by
    rw [Real.rpow_add hp0, Real.rpow_natCast, Real.rpow_add hp0, Real.rpow_one,
      Real.rpow_logb hp0 hp1.ne' (by positivity), hM, pow_succ]
    field_simp
  have hpn : (1 : ℝ) ≤ (p : ℝ) ^ (n + 1) := one_le_pow₀ hp1.le
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ hu0, one_mul]; linarith
  have hαnpos : 0 < ‖an - 1‖ := by rw [hαn]; positivity
  have han1 : an ≠ 1 := fun h => by
    rw [h, sub_self, norm_zero] at hαnpos; exact lt_irrefl _ hαnpos
  have htM : ‖an - 1‖ * M = ((p : ℝ) ^ 2)⁻¹ := by
    rw [hαn, hM, show n + 3 = (n + 1) + 2 by ring, pow_add]
    field_simp
  have hαnp : ‖an - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [hαn]
    refine le_trans ?_ hu0p
    refine mul_le_of_le_one_left hu0.le (inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le))
  have hD : hasOperatorNormLe p r M (cocycleDiffQuotOperator p U an) := by
    have h := hasOperatorNormLe_smul ((rankOneBaseCp p).ι (an - 1))⁻¹ (hBase n)
    refine hasOperatorNormLe_mono h (le_of_eq ?_)
    rw [norm_inv, iota_norm, ← htM]
    field_simp
  have hsmall : ∀ a : ℤ_[p], ‖a - 1‖ ≤ ‖an - 1‖ → 2 * ‖a - 1‖ * M ^ 2 ≤ M := fun a ha =>
    two_mul_mul_sq_le_of_mul_le hp3 (norm_nonneg _) (by positivity)
      (le_trans (mul_le_mul_of_nonneg_right ha (by positivity)) htM.le)
  refine ⟨‖an - 1‖, hαnpos, fun b hb1 hb => ?_, fun ε hε => ?_⟩
  · rw [hMc]
    have h := hasOperatorNormLe_cocycleDiffQuotOperator_sub hcont hp3 hG an hanG han1 hαnp M r hM1 (htM.le.trans hpp) hr0 hr1
      hD b hb1 hb
    have h2 := hasOperatorNormLe_add hrn h hD
    rw [sub_add_cancel] at h2
    exact hasOperatorNormLe_mono h2 (max_le (hsmall an le_rfl) le_rfl)
  · set C := 2 * ‖an - 1‖ * M ^ 2 with hC
    have hC0 : 0 ≤ C := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (C + 1) by positivity)
      (inv_lt_one_of_one_lt₀ hp1)
    set aK := an ^ p ^ K with haK
    have hαK : ‖aK - 1‖ = ((p : ℝ) ^ K)⁻¹ * ‖an - 1‖ := by
      rw [haK, AbsoluteGrothendieck.SenOperatorRankOne.A.normPowSubOneEq_holds p hp3 an hαnp (p ^ K), Nat.cast_pow, norm_pow,
        PadicInt.norm_p, inv_pow]
    have hKle : ((p : ℝ) ^ K)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
    have hαKle : ‖aK - 1‖ ≤ ‖an - 1‖ := by
      rw [hαK]; exact mul_le_of_le_one_left (norm_nonneg _) hKle
    have hαKpos : 0 < ‖aK - 1‖ := by rw [hαK]; positivity
    have haK1 : aK ≠ 1 := fun h => by
      rw [h, sub_self, norm_zero] at hαKpos; exact lt_irrefl _ hαKpos
    have haKG : isOneModPow p m0 aK := isOneModPow_pow hanG _
    have hpK : 1 ≤ p ^ K := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
    have hDK : hasOperatorNormLe p r M (cocycleDiffQuotOperator p U aK) := by
      have h := AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.diffQuot_pow_norm_le p hp3 R m0 U hG an hanG han1 hαnp M r hM1
        (htM.le.trans hpp) hrn hr1 hD (p ^ K) hpK
      have h2 := hasOperatorNormLe_add hrn h hD
      rw [sub_add_cancel] at h2
      exact hasOperatorNormLe_mono h2 (max_le (hsmall an le_rfl) le_rfl)
    have htMK : ‖aK - 1‖ * M ≤ (p : ℝ)⁻¹ :=
      le_trans (mul_le_mul_of_nonneg_right hαKle (by positivity)) (htM.le.trans hpp)
    refine ⟨‖aK - 1‖, hαKpos, fun b b' hb hb' hbd hbd' => ?_⟩
    have h1 := hasOperatorNormLe_cocycleDiffQuotOperator_sub hcont hp3 hG aK haKG haK1 (hαKle.trans hαnp) M r hM1 htMK hr0 hr1
      hDK b hb hbd
    have h1' := hasOperatorNormLe_cocycleDiffQuotOperator_sub hcont hp3 hG aK haKG haK1 (hαKle.trans hαnp) M r hM1 htMK hr0 hr1
      hDK b' hb' hbd'
    have h3 := hasOperatorNormLe_sub hrn h1 h1'
    rw [max_self, sub_sub_sub_cancel_right] at h3
    refine hasOperatorNormLe_mono h3 ?_
    rw [hαK]
    have hK' : ((p : ℝ) ^ K)⁻¹ ≤ ε / (C + 1) := by rw [← inv_pow]; exact hK.le
    calc 2 * (((p : ℝ) ^ K)⁻¹ * ‖an - 1‖) * M ^ 2 = ((p : ℝ) ^ K)⁻¹ * C := by rw [hC]; ring
      _ ≤ ε / (C + 1) * C := mul_le_mul_of_nonneg_right hK' hC0
      _ ≤ ε := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
