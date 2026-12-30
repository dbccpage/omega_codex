import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.TorsionValues.WeightZero.Logarithm.Lemmas

namespace AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
open Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem inv_prime_lt_one₈ : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_pow_prime_pow_sub_one_le₆ (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) : ‖x ^ (p ^ k) - 1‖ ≤ ‖x - 1‖ * (p : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hv : ‖x ^ (p ^ k) - 1‖ ≤ (p : ℝ)⁻¹ := ih.trans ((mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) inv_prime_lt_one₈.le)).trans hx)
    rw [pow_succ p, pow_mul, pow_succ, ← mul_assoc]
    generalize x ^ p ^ k = y at *
    rw [show y ^ p - 1 = (p : ℂ_[p]) * (y - 1) + ((1 + (y - 1)) ^ p - 1 - (p : ℂ_[p]) * (y - 1)) by rw [add_sub_cancel, add_sub_cancel]]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ((max_le ?_ ((norm_one_add_pow_prime_sub_linear_term_le _ (hv.trans inv_prime_lt_one₈.le)).trans ?_)).trans (mul_le_mul_of_nonneg_right ih (by positivity)))
    · rw [norm_mul, norm_prime_padicComplex₅, mul_comm]
    · rw [sq]; exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)

theorem norm_padicLogSeq_succ_sub_le₂ (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) (k : ℕ) :
    ‖padicLogSeq x (k + 1) - padicLogSeq x k‖ ≤ p * ‖x - 1‖ ^ 2 * (p : ℝ)⁻¹ ^ k := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hp1.le
  have hpc : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  set v := x ^ (p ^ k) - 1 with hvdef
  have hvn : ‖v‖ ≤ ‖x - 1‖ * (p : ℝ)⁻¹ ^ k := norm_pow_prime_pow_sub_one_le₆ x hx k
  have e1 : x ^ (p ^ (k + 1)) = (1 + v) ^ p := by
    rw [hvdef, pow_succ, pow_mul]; ring
  have e : padicLogSeq x (k + 1) - padicLogSeq x k =
      ((p : ℂ_[p]) ^ (k + 1))⁻¹ * ((1 + v) ^ p - 1 - (p : ℂ_[p]) * v) := by
    rw [padicLogSeq, padicLogSeq, e1, ← hvdef]
    field_simp
    ring
  rw [e, norm_mul, padicComplex_norm_inv_prime_pow]
  have hw := norm_one_add_pow_prime_sub_linear_term_le v (hvn.trans (mul_le_one₀ (hx.trans hr1) (by positivity) (pow_le_one₀ hr0.le hr1)))
  refine (mul_le_mul_of_nonneg_left (hw.trans (pow_le_pow_left₀ (norm_nonneg _) hvn 2)) (by positivity)).trans_eq ?_
  have key : ∀ r T : ℝ, r ≠ 0 → (r ^ (k + 1))⁻¹ * (T * r ^ k) ^ 2 = r⁻¹ * T ^ 2 * r ^ k := by
    intro r T hr; field_simp; ring
  rw [key _ _ hr0.ne', inv_inv]

theorem tendsto_padicLogSeq_atEveryPrime (hp : 2 ≤ p) (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    Tendsto (fun k : ℕ => padicLogSeq x k) atTop (𝓝 (padicLogLimit p x)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hc : CauchySeq (fun k : ℕ => padicLogSeq x k) :=
    cauchySeq_of_le_geometric ((p : ℝ)⁻¹) _ hr1 fun k => by rw [dist_eq_norm, norm_sub_rev]; exact norm_padicLogSeq_succ_sub_le₂ x hx k
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  exact tendsto_nhds_limUnder ⟨L, hL⟩

theorem norm_padicLogLimit_sub_linear_term_le (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) :
    ‖padicLogLimit p x - (x - 1)‖ ≤ p * ‖x - 1‖ ^ 2 := by
  refine le_of_tendsto' ((tendsto_padicLogSeq_atEveryPrime (Fact.out : p.Prime).two_le x hx).sub_const (x - 1)).norm fun k => ?_
  induction k with
  | zero => rw [padicLogSeq, pow_zero, pow_zero, pow_one, inv_one, one_mul, sub_self, norm_zero]; positivity
  | succ k ih =>
    rw [← sub_add_sub_cancel _ (padicLogSeq x k)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_padicLogSeq_succ_sub_le₂ x hx k).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) inv_prime_lt_one₈.le))) ih)

theorem prime_mul_sq_le_mul_of_le_mul_inv_prime {t c : ℝ} (h0 : 0 ≤ t) (h : t ≤ c * (p : ℝ)⁻¹) : p * t ^ 2 ≤ c * t := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by rwa [← div_eq_mul_inv, le_div_iff₀' hp0] at h) h0

theorem norm_padicLogLimit_le_norm_sub_one (x : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹) : ‖padicLogLimit p x‖ ≤ ‖x - 1‖ := by
  rw [← sub_add_cancel (padicLogLimit p x) (x - 1)]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_padicLogLimit_sub_linear_term_le x hx).trans ((prime_mul_sq_le_mul_of_le_mul_inv_prime (c := 1) (norm_nonneg _) (by rwa [one_mul])).trans_eq (one_mul _))) le_rfl)

theorem padicLogLimit_mul_atEveryPrime (hp : 2 ≤ p) (x y : ℂ_[p]) (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) :
    padicLogLimit p (x * y) = padicLogLimit p x + padicLogLimit p y := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have hr1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hS : ‖y - 1‖ ≤ 1 := hy.trans hr1.le
  have hy0 : Tendsto (fun k : ℕ => y ^ (p ^ k) - 1) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
    exact (norm_pow_prime_pow_sub_one_le₆ y hy k).trans (mul_le_of_le_one_left (by positivity) hS)
  have hsum : Tendsto (fun k : ℕ => padicLogSeq x k + padicLogSeq y k +
      padicLogSeq x k * (y ^ (p ^ k) - 1)) atTop
      (𝓝 (padicLogLimit p x + padicLogLimit p y + padicLogLimit p x * 0)) :=
    ((tendsto_padicLogSeq_atEveryPrime (Fact.out : p.Prime).two_le x hx).add (tendsto_padicLogSeq_atEveryPrime (Fact.out : p.Prime).two_le y hy)).add
      ((tendsto_padicLogSeq_atEveryPrime (Fact.out : p.Prime).two_le x hx).mul hy0)
  have hfun : (fun k : ℕ => padicLogSeq x k + padicLogSeq y k +
      padicLogSeq x k * (y ^ (p ^ k) - 1)) =
      fun k : ℕ => ((p : ℂ_[p]) ^ k)⁻¹ * ((x * y) ^ (p ^ k) - 1) := by
    funext k
    rw [padicLogSeq, padicLogSeq, mul_pow]
    ring
  rw [hfun, mul_zero, add_zero] at hsum
  exact hsum.limUnder_eq

end

end AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
