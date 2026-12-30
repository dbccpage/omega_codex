import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.BinomialNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PowerNorm

namespace AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries

noncomputable section

theorem one_add_smul_pow_sub_eq_sum_choose {K 𝒜 : Type*} [Field K] [Ring 𝒜] [Algebra K 𝒜] (α : K) (D : 𝒜) (x : ℕ)
    (hx : 1 ≤ x) :
    (1 + α • D) ^ x - 1 - ((1 + α) ^ x - 1) • D =
      ∑ k ∈ Finset.Ico 2 (x + 1), ((x.choose k : K) * α ^ k) • (D ^ k - D) := by
  have h1 : (1 + α • D) ^ x = ∑ k ∈ Finset.range (x + 1), ((x.choose k : K) * α ^ k) • D ^ k := by
    rw [add_comm, (Commute.one_right _).add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul K, smul_smul]
  have h2 : (1 + α) ^ x = ∑ k ∈ Finset.range (x + 1), (x.choose k : K) * α ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one, mul_comm]
  have hsplit : ∀ f : ℕ → 𝒜, ∑ k ∈ Finset.range (x + 1), f k =
      f 0 + f 1 + ∑ k ∈ Finset.Ico 2 (x + 1), f k := by
    intro f
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [zero_add, Nat.reduceAdd, add_assoc]
  rw [h1, h2]
  have h3 : (∑ k ∈ Finset.range (x + 1), ((x.choose k : K) * α ^ k) • D ^ k) - 1 -
      ((∑ k ∈ Finset.range (x + 1), (x.choose k : K) * α ^ k) - 1) • D =
      (∑ k ∈ Finset.range (x + 1), ((x.choose k : K) * α ^ k) • (D ^ k - D)) - 1 + D := by
    rw [sub_smul, one_smul, Finset.sum_smul]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [h3, hsplit]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_smul, pow_one, sub_self,
    smul_zero, add_zero]
  abel

variable {p : ℕ} [Fact p.Prime] {R : ℕ}

theorem isOneModPow_mul {m0 : ℕ} {a b : ℤ_[p]} (ha : isOneModPow p m0 a) (hb : isOneModPow p m0 b) :
    isOneModPow p m0 (a * b) := by
  unfold isOneModPow at *
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_left ha b) hb

theorem isOneModPow_pow {m0 : ℕ} {a : ℤ_[p]} (ha : isOneModPow p m0 a) :
    ∀ y : ℕ, isOneModPow p m0 (a ^ y)
  | 0 => by unfold isOneModPow; rw [pow_zero, sub_self]; exact dvd_zero _
  | y + 1 => by rw [pow_succ]; exact isOneModPow_mul (isOneModPow_pow ha y) ha

theorem cocycleOperator_pow {m0 : ℕ} {U : ℤ_[p] → Matrix (Fin R) (Fin R) (padicIntSeries p)}
    (hG : isGammaModuleCocycle p R m0 U) {a : ℤ_[p]} (ha : isOneModPow p m0 a) (y : ℕ) (hy : 1 ≤ y) :
    cocycleOperator p U (a ^ y) = cocycleOperator p U a ^ y := by
  induction y, hy using Nat.le_induction with
  | base => rw [pow_one, pow_one]
  | succ y hy ih =>
      rw [pow_succ, cocycleOperator_mul hG _ _ (isOneModPow_pow ha y) ha, ih, pow_succ]

theorem add_two_mul_pow_le_two (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 3) :
    ∀ j : ℕ, ((j : ℝ) + 2) * t ^ j ≤ 2
  | 0 => by simp
  | j + 1 => by
      have ih := add_two_mul_pow_le_two t ht0 ht j
      have h1 : t ^ j ≤ 1 := pow_le_one₀ ht0 (by linarith)
      have h0 : 0 ≤ t ^ j := pow_nonneg ht0 j
      rw [pow_succ]
      push_cast
      nlinarith [mul_nonneg ht0 h0]

theorem natCast_iota (n : ℕ) : ‖(n : ℂ_[p])‖ = ‖(n : ℤ_[p])‖ := by
  rw [← map_natCast (rankOneBaseCp p).ι n, iota_norm]

theorem diffQuot_pow_norm_le : diffQuotPowNormLe := by
  intro p _ hp3 R m0 U hG a ha ha1 hα M r hM htM hr0 hr1 hD x hx
  set α : ℂ_[p] := (rankOneBaseCp p).ι (a - 1) with hαdef
  set β : ℂ_[p] := (rankOneBaseCp p).ι (a ^ x - 1) with hβdef
  set D := cocycleDiffQuotOperator p U a with hDdef
  have hαn : ‖α‖ = ‖a - 1‖ := iota_norm _
  have hxn : ‖((x : ℕ) : ℤ_[p])‖ ≠ 0 := by
    rw [norm_ne_zero_iff]; exact_mod_cast (show x ≠ 0 by omega)
  have hu0 : ‖a - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha1)
  have hβn : ‖β‖ = ‖(x : ℤ_[p])‖ * ‖a - 1‖ := by
    rw [hβdef, iota_norm]; exact AbsoluteGrothendieck.SenOperatorRankOne.A.normPowSubOneEq_holds p hp3 a hα x
  have hα0 : α ≠ 0 := by rw [← norm_ne_zero_iff, hαn]; exact hu0
  have hβ0 : β ≠ 0 := by rw [← norm_ne_zero_iff, hβn]; exact mul_ne_zero hxn hu0
  have hA : cocycleOperator p U a = 1 + α • D := by
    rw [hDdef, cocycleDiffQuotOperator, smul_smul, mul_inv_cancel₀ hα0, one_smul]; abel
  have hιa : (rankOneBaseCp p).ι a = 1 + α := by rw [hαdef, map_sub, map_one]; ring
  have hβe : β = (1 + α) ^ x - 1 := by rw [hβdef, map_sub, map_pow, map_one, hιa]
  have hdqx : cocycleDiffQuotOperator p U (a ^ x) = β⁻¹ • ((1 + α • D) ^ x - 1) := by
    rw [cocycleDiffQuotOperator, ← hβdef, cocycleOperator_pow hG ha x hx, hA]
  have hid : cocycleDiffQuotOperator p U (a ^ x) - D = ∑ k ∈ Finset.Ico 2 (x + 1),
      (β⁻¹ * ((x.choose k : ℂ_[p]) * α ^ k)) • (D ^ k - D) := by
    rw [hdqx]
    have hb := one_add_smul_pow_sub_eq_sum_choose α D x hx
    rw [← hβe] at hb
    have e2 : β⁻¹ • ((1 + α • D) ^ x - 1) - D = β⁻¹ • ((1 + α • D) ^ x - 1 - β • D) := by
      rw [smul_sub (β⁻¹) _ (β • D), smul_smul, inv_mul_cancel₀ hβ0, one_smul]
    rw [e2, hb, Finset.smul_sum]
    simp only [smul_smul]
  rw [hid]
  have hB : 0 ≤ 2 * ‖a - 1‖ * M ^ 2 := by positivity
  refine hasOperatorNormLe_sum hr0 hB _ _ fun k hk => ?_
  obtain ⟨hk2, hkx⟩ := Finset.mem_Ico.mp hk
  have hDk : hasOperatorNormLe p r (M ^ k) (D ^ k - D) := by
    have h := hasOperatorNormLe_sub hr0 (hasOperatorNormLe_pow (by linarith) hD k) hD
    refine hasOperatorNormLe_mono h (max_le le_rfl ?_)
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ k := pow_le_pow_right₀ hM (by omega)
  refine hasOperatorNormLe_mono (hasOperatorNormLe_smul _ hDk) ?_
  rw [norm_mul, norm_mul, norm_inv, norm_pow, hβn, hαn, natCast_iota]
  have hC := choose_norm_le (p := p) x k (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  set u := ‖a - 1‖ with hu
  set X := ‖(x : ℤ_[p])‖ with hX
  have hu0' : 0 < u := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hu0)
  have hX0 : 0 < X := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxn)
  have ht : u * M ≤ 1 / 3 := by
    refine htM.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hp3)
  have hj := add_two_mul_pow_le_two (u * M) (by positivity) ht j
  calc (X * u)⁻¹ * (‖(((x.choose (j + 2)) : ℕ) : ℤ_[p])‖ * u ^ (j + 2)) * M ^ (j + 2)
      ≤ (X * u)⁻¹ * (((j + 2 : ℕ) : ℝ) * X * u ^ (j + 2)) * M ^ (j + 2) := by gcongr
    _ = (((j : ℝ) + 2) * (u * M) ^ j) * (u * M ^ 2) := by
        push_cast
        field_simp
        ring
    _ ≤ 2 * (u * M ^ 2) := by gcongr
    _ = 2 * u * M ^ 2 := by ring

end

end AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients
