import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.BaseData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormalFormUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.NormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.ComponentDecomposition.Translation.ExponentialSeries

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.ComponentTranslation Finset Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]

def invPrimeCubeRadius (p : ℕ) : ℝ := ((p : ℝ)⁻¹) ^ 3

theorem one_lt_prime_cast_real₅ : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem inv_prime_cast_real_pos : (0 : ℝ) < (p : ℝ)⁻¹ :=
  inv_pos.2 (lt_trans zero_lt_one (one_lt_prime_cast_real₅ (p := p)))

theorem inv_prime_cast_real_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_prime_cast_real₅ (p := p))

theorem p_mul_q : (p : ℝ) * (p : ℝ)⁻¹ = 1 :=
  mul_inv_cancel₀ (ne_of_gt (lt_trans zero_lt_one (one_lt_prime_cast_real₅ (p := p))))

theorem invPrimeCubeRadius_pos : 0 < invPrimeCubeRadius p := pow_pos inv_prime_cast_real_pos 3

theorem invPrimeCubeRadius_le_q : invPrimeCubeRadius p ≤ (p : ℝ)⁻¹ := by
  unfold invPrimeCubeRadius
  have h0 := inv_prime_cast_real_pos (p := p)
  have h1 := inv_prime_cast_real_lt_one (p := p)
  calc ((p : ℝ)⁻¹) ^ 3 = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) := by ring
    _ ≤ (p : ℝ)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ h0.le
        nlinarith
    _ = (p : ℝ)⁻¹ := mul_one _

theorem inv_prime_le_expConvergenceRadius : (p : ℝ)⁻¹ ≤ expConvergenceRadius p := by
  have hp1 := one_lt_prime_cast_real₅ (p := p)
  unfold expConvergenceRadius
  rw [← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le hp1.le ?_
  have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    linarith
  rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
  exact h1

theorem invPrimeCubeRadius_lt_expConvergenceRadius : invPrimeCubeRadius p < expConvergenceRadius p := by
  have h0 := inv_prime_cast_real_pos (p := p)
  have h1 := inv_prime_cast_real_lt_one (p := p)
  refine lt_of_lt_of_le ?_ inv_prime_le_expConvergenceRadius
  unfold invPrimeCubeRadius
  calc ((p : ℝ)⁻¹) ^ 3 = (p : ℝ)⁻¹ * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) := by ring
    _ < (p : ℝ)⁻¹ * 1 := by
        refine mul_lt_mul_of_pos_left ?_ h0
        nlinarith
    _ = (p : ℝ)⁻¹ := mul_one _

theorem norm_lt_expConvergenceRadius_of_le {x : Cp} (hx : ‖x‖ ≤ invPrimeCubeRadius p) : ‖x‖ < expConvergenceRadius p :=
  lt_of_le_of_lt hx invPrimeCubeRadius_lt_expConvergenceRadius

theorem prime_mul_norm_le_inv_sq {x : Cp} (hx : ‖x‖ ≤ invPrimeCubeRadius p) : (p : ℝ) * ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have hp0 : (0 : ℝ) ≤ p := by positivity
  calc (p : ℝ) * ‖x‖ ≤ (p : ℝ) * ((p : ℝ)⁻¹ ^ 3) := mul_le_mul_of_nonneg_left hx hp0
    _ = ((p : ℝ) * (p : ℝ)⁻¹) * (p : ℝ)⁻¹ ^ 2 := by ring
    _ = (p : ℝ)⁻¹ ^ 2 := by rw [p_mul_q, one_mul]

theorem prime_mul_norm_le_one {x : Cp} (hx : ‖x‖ ≤ invPrimeCubeRadius p) : (p : ℝ) * ‖x‖ ≤ 1 :=
  (prime_mul_norm_le_inv_sq hx).trans (pow_le_one₀ inv_prime_cast_real_pos.le inv_prime_cast_real_lt_one.le)

theorem norm_pow_div_factorial_le_prime_mul_pow (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (x : Cp) (n : ℕ) :
    ‖x ^ n / (n.factorial : Cp)‖ ≤ ((p : ℝ) * ‖x‖) ^ n := by
  refine (norm_pow_div_factorial_le_div_radius_pow hpC x n).trans (pow_le_pow_left₀ (div_nonneg (norm_nonneg _)
    AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1.le) ?_ n)
  rw [div_le_iff₀ AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1]
  have h := mul_le_mul_of_nonneg_left (inv_prime_le_expConvergenceRadius (p := p))
    (mul_nonneg (by positivity : (0 : ℝ) ≤ p) (norm_nonneg x))
  calc ‖x‖ = (p : ℝ) * ‖x‖ * (p : ℝ)⁻¹ := by
        rw [mul_comm (p : ℝ), mul_assoc, p_mul_q, mul_one]
    _ ≤ (p : ℝ) * ‖x‖ * expConvergenceRadius p := h

theorem normedFieldExpSeries_eq_one_add_add_tsum (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ < expConvergenceRadius p) :
    normedFieldExpSeries x = 1 + x + ∑' n : ℕ, x ^ (n + 2) / ((n + 2).factorial : Cp) := by
  have hs := summable_pow_div_factorial_of_lt_radius hpC hx
  have hs1 : Summable fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : Cp) :=
    hs.comp_injective (add_left_injective 1)
  unfold normedFieldExpSeries
  rw [hs.tsum_eq_zero_add, hs1.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one,
    Nat.factorial_one]
  ring_nf

theorem exp_sub_one_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp}
    (hx : ‖x‖ ≤ invPrimeCubeRadius p) : ‖normedFieldExpSeries x - 1‖ ≤ (p : ℝ) * ‖x‖ := by
  have hxo := norm_lt_expConvergenceRadius_of_le hx
  have hq0 : 0 ≤ (p : ℝ) * ‖x‖ := mul_nonneg (by positivity) (norm_nonneg _)
  have hq1 := prime_mul_norm_le_one hx
  have hs := summable_pow_div_factorial_of_lt_radius hpC hxo
  have hs1 : Summable fun n : ℕ => x ^ (n + 1) / ((n + 1).factorial : Cp) :=
    hs.comp_injective (add_left_injective 1)
  have hsplit : normedFieldExpSeries x = 1 + ∑' n : ℕ, x ^ (n + 1) / ((n + 1).factorial : Cp) := by
    unfold normedFieldExpSeries
    rw [hs.tsum_eq_zero_add]
    simp
  rw [hsplit, add_sub_cancel_left]
  refine ultrametric_norm_tsum_le_of_forall_le hs1 hq0 fun n => (norm_pow_div_factorial_le_prime_mul_pow hpC x (n + 1)).trans ?_
  rw [pow_succ]
  exact mul_le_of_le_one_left hq0 (pow_le_one₀ hq0 hq1)

theorem exp_sub_one_sub_le (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp}
    (hx : ‖x‖ ≤ invPrimeCubeRadius p) : ‖normedFieldExpSeries x - 1 - x‖ ≤ ((p : ℝ) * ‖x‖) ^ 2 := by
  have hxo := norm_lt_expConvergenceRadius_of_le hx
  have hq0 : 0 ≤ (p : ℝ) * ‖x‖ := mul_nonneg (by positivity) (norm_nonneg _)
  have hq1 := prime_mul_norm_le_one hx
  have hs := summable_pow_div_factorial_of_lt_radius hpC hxo
  have hs2 : Summable fun n : ℕ => x ^ (n + 2) / ((n + 2).factorial : Cp) :=
    hs.comp_injective (add_left_injective 2)
  rw [normedFieldExpSeries_eq_one_add_add_tsum hpC hxo, show ∀ a b : Cp, 1 + a + b - 1 - a = b by intros; ring]
  refine ultrametric_norm_tsum_le_of_forall_le hs2 (pow_nonneg hq0 2) fun n =>
    (norm_pow_div_factorial_le_prime_mul_pow hpC x (n + 2)).trans ?_
  rw [pow_add]
  exact mul_le_of_le_one_left (pow_nonneg hq0 2) (pow_le_one₀ hq0 hq1)

theorem ultrametric_norm_sub_le_of_le₄ {a b : Cp} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  have := IsUltrametricDist.norm_add_le_max a (-b)
  rw [← sub_eq_add_neg, norm_neg] at this
  exact this.trans (max_le ha hb)

theorem ultrametric_norm_add_le_of_le₅ {a b : Cp} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

theorem lipschitz_norm_normedFieldExpSeries_sub_le_prime_mul (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {a b : Cp} (ha : ‖a‖ ≤ invPrimeCubeRadius p)
    (hb : ‖b‖ ≤ invPrimeCubeRadius p) : ‖normedFieldExpSeries a - normedFieldExpSeries b‖ ≤ (p : ℝ) * ‖a - b‖ := by
  have hab := ultrametric_norm_sub_le_of_le₄ ha hb
  have he : normedFieldExpSeries a = normedFieldExpSeries b * normedFieldExpSeries (a - b) := by
    rw [← normedFieldExpSeries_add hpC (norm_lt_expConvergenceRadius_of_le hb) (norm_lt_expConvergenceRadius_of_le hab), add_sub_cancel]
  rw [he, show normedFieldExpSeries b * normedFieldExpSeries (a - b) - normedFieldExpSeries b =
    normedFieldExpSeries b * (normedFieldExpSeries (a - b) - 1) by ring, norm_mul,
    norm_normedFieldExpSeries hpC (norm_lt_expConvergenceRadius_of_le hb), one_mul]
  exact exp_sub_one_le hpC hab

theorem normedFieldExpSeries_natCast_mul (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ ≤ invPrimeCubeRadius p)
    (k : ℕ) : normedFieldExpSeries ((k : Cp) * x) = normedFieldExpSeries x ^ k := by
  induction k with
  | zero => simp [normedFieldExpSeries_zero]
  | succ k ih =>
    have hkx : ‖(k : Cp) * x‖ ≤ invPrimeCubeRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one Cp k)).trans hx
    rw [Nat.cast_succ, add_mul, one_mul, normedFieldExpSeries_add hpC (norm_lt_expConvergenceRadius_of_le hkx)
      (norm_lt_expConvergenceRadius_of_le hx), ih, pow_succ]

theorem normedFieldExpSeries_intCast_mul (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {x : Cp} (hx : ‖x‖ ≤ invPrimeCubeRadius p)
    (k : ℤ) : normedFieldExpSeries ((k : Cp) * x) = normedFieldExpSeries x ^ k := by
  cases k with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast, normedFieldExpSeries_natCast_mul hpC hx]
  | negSucc k =>
    have hkx : ‖((k + 1 : ℕ) : Cp) * x‖ ≤ invPrimeCubeRadius p := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_natCast_le_one Cp (k + 1))).trans hx
    have h1 := normedFieldExpSeries_mul_neg hpC (norm_lt_expConvergenceRadius_of_le hkx)
    rw [normedFieldExpSeries_natCast_mul hpC hx] at h1
    rw [zpow_negSucc, Int.cast_negSucc, neg_mul]
    exact (eq_inv_of_mul_eq_one_right h1)

theorem normedFieldExpSeries_sum₂ (hpC : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {ι : Type*} (s : Finset ι) (a : ι → Cp)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ invPrimeCubeRadius p) :
    normedFieldExpSeries (∑ i ∈ s, a i) = ∏ i ∈ s, normedFieldExpSeries (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [normedFieldExpSeries_zero]
  | insert i s hi ih =>
    have hs : ‖∑ j ∈ s, a j‖ ≤ invPrimeCubeRadius p :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg invPrimeCubeRadius_pos.le
        fun j hj => ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.prod_insert hi, normedFieldExpSeries_add hpC
      (norm_lt_expConvergenceRadius_of_le (ha i (Finset.mem_insert_self i s))) (norm_lt_expConvergenceRadius_of_le hs),
      ih fun j hj => ha j (Finset.mem_insert_of_mem hj)]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.SmallCharacters
