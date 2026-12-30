import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PadicNormCongruence

variable {p : ℕ} [Fact p.Prime]

local notation "𝕂" => PadicAlgCl p

theorem ultrametric_norm_add_le_max₄ (a b : 𝕂) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := IsUltrametricDist.norm_add_le_max a b

theorem ultrametric_norm_sub_le_max₁₅ (a b : 𝕂) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]; simpa using ultrametric_norm_add_le_max₄ a (-b)

theorem norm_natCast_le_one_nonarch (n : ℕ) : ‖(n : 𝕂)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one 𝕂 n

theorem norm_p_lt : ‖(p : 𝕂)‖ < 1 := by
  have h : (p : 𝕂) = algebraMap ℚ_[p] 𝕂 (p : ℚ_[p]) := (map_natCast _ _).symm
  rw [h, norm_algebraMap']
  exact Padic.norm_p_lt_one

theorem norm_p_pos : 0 < ‖(p : 𝕂)‖ := by
  rw [norm_pos_iff]; exact_mod_cast (Fact.out : p.Prime).ne_zero

theorem pow_sub_le {a b : 𝕂} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have hs : ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity)
        (pow_le_one₀ (norm_nonneg _) hb)
  calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ = _ := one_mul _

theorem add_pow_p' {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖(x + y) ^ p - x ^ p - y ^ p‖ ≤ ‖(p : 𝕂)‖ * ‖y‖ := by
  rw [add_pow_prime_eq (Fact.out : p.Prime) x y]
  set S := ∑ k ∈ Finset.Ioo 0 p, x ^ (k - 1) * y ^ (p - k - 1) * ((p.choose k / p : ℕ) : 𝕂)
  have hS : ‖S‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hx) (by positivity)
        (pow_le_one₀ (norm_nonneg _) hy)) (norm_nonneg _) (norm_natCast_le_one_nonarch _)
  have he : x ^ p + y ^ p + (p : 𝕂) * x * y * S - x ^ p - y ^ p = (p : 𝕂) * y * (x * S) := by ring
  rw [he, norm_mul, norm_mul, norm_mul]
  have h1 : ‖x‖ * ‖S‖ ≤ 1 := mul_le_one₀ hx (norm_nonneg _) hS
  calc ‖(p : 𝕂)‖ * ‖y‖ * (‖x‖ * ‖S‖) ≤ ‖(p : 𝕂)‖ * ‖y‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := mul_one _

theorem norm_add_pow_prime_pow_sub_le {x y : 𝕂} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (r : ℕ) :
    ‖(x + y) ^ (p ^ r) - x ^ (p ^ r) - y ^ (p ^ r)‖ ≤ ‖(p : 𝕂)‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul]
    have ha : ‖x ^ p ^ r‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    have hb : ‖y ^ p ^ r‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy
    have hab : ‖x ^ p ^ r + y ^ p ^ r‖ ≤ 1 := (ultrametric_norm_add_le_max₄ _ _).trans (max_le ha hb)
    have hA : ‖(x + y) ^ p ^ r‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((ultrametric_norm_add_le_max₄ _ _).trans (max_le hx hy))
    have e : ((x + y) ^ p ^ r) ^ p - (x ^ p ^ r) ^ p - (y ^ p ^ r) ^ p =
        (((x + y) ^ p ^ r) ^ p - (x ^ p ^ r + y ^ p ^ r) ^ p) +
        ((x ^ p ^ r + y ^ p ^ r) ^ p - (x ^ p ^ r) ^ p - (y ^ p ^ r) ^ p) := by ring
    rw [e]
    refine (ultrametric_norm_add_le_max₄ _ _).trans (max_le ?_ ?_)
    · refine (pow_sub_le hA hab p).trans ?_
      rw [← sub_sub]; exact ih
    · exact (add_pow_p' ha hb).trans (by
        calc ‖(p : 𝕂)‖ * ‖y ^ p ^ r‖ ≤ ‖(p : 𝕂)‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
          _ = _ := mul_one _)

theorem pow_p_step {a b : 𝕂} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (h : ‖a - b‖ ≤ ‖(p : 𝕂)‖ ^ j) : ‖a ^ p - b ^ p‖ ≤ ‖(p : 𝕂)‖ ^ (j + 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  set d := a - b with hd
  have hdn : ‖d‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ a b).trans (max_le ha hb)
  have hba : b + d = a := by rw [hd]; ring
  have e : a ^ p - b ^ p = ((b + d) ^ p - b ^ p - d ^ p) + d ^ p := by rw [hba]; ring
  rw [e]
  have hp1 : ‖(p : 𝕂)‖ ≤ 1 := le_of_lt norm_p_lt
  refine (ultrametric_norm_add_le_max₄ _ _).trans (max_le ?_ ?_)
  · refine (add_pow_p' hb hdn).trans ?_
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  · rw [norm_pow]
    calc ‖d‖ ^ p ≤ (‖(p : 𝕂)‖ ^ j) ^ p := pow_le_pow_left₀ (norm_nonneg _) h p
      _ = ‖(p : 𝕂)‖ ^ (j * p) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (norm_nonneg _) hp1 (by nlinarith)

theorem norm_pow_prime_pow_sub_le₅ {a b : 𝕂} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {j : ℕ} (hj : 1 ≤ j)
    (h : ‖a - b‖ ≤ ‖(p : 𝕂)‖ ^ j) (r : ℕ) : ‖a ^ (p ^ r) - b ^ (p ^ r)‖ ≤ ‖(p : 𝕂)‖ ^ (j + r) := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, ← add_assoc]
    exact pow_p_step (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb) (by omega) ih

theorem upgrade {α β : 𝕂} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {r : ℕ} (hr : 1 ≤ r)
    (hαQ : α ^ (p ^ r) = α) (hβQ : ‖β ^ (p ^ r) - β‖ ≤ ‖(p : 𝕂)‖) (hlt : ‖β - α‖ < 1) :
    ‖β - α‖ ≤ ‖(p : 𝕂)‖ := by
  set δ := β - α with hδ
  have hdn : ‖δ‖ ≤ 1 := (ultrametric_norm_sub_le_max₁₅ β α).trans (max_le hβ hα)
  have hb : α + δ = β := by rw [hδ]; ring
  have h3 := norm_add_pow_prime_pow_sub_le hα hdn r
  have key : δ - δ ^ (p ^ r) = ((α + δ) ^ (p ^ r) - α ^ (p ^ r) - δ ^ (p ^ r)) - (β ^ (p ^ r) - β) := by
    rw [hb, hαQ, hδ]; ring
  have hk : ‖δ - δ ^ (p ^ r)‖ ≤ ‖(p : 𝕂)‖ := by
    rw [key]; exact (ultrametric_norm_sub_le_max₁₅ _ _).trans (max_le h3 hβQ)
  by_contra hc0
  have hc := not_le.mp hc0
  have hpos : 0 < ‖δ‖ := lt_trans norm_p_pos hc
  have hQ : 1 < p ^ r := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  have hlt2 : ‖δ ^ (p ^ r)‖ < ‖δ‖ := by
    rw [norm_pow]; exact pow_lt_self_of_lt_one₀ hpos hlt hQ
  have e : δ = (δ - δ ^ (p ^ r)) + δ ^ (p ^ r) := by ring
  have := ultrametric_norm_add_le_max₄ (δ - δ ^ (p ^ r)) (δ ^ (p ^ r))
  rw [← e] at this
  rcases le_max_iff.mp this with h | h
  · linarith
  · linarith

theorem mul_congr {a a' b b' : 𝕂} (ha : ‖a‖ ≤ 1) (hb' : ‖b'‖ ≤ 1) {ε : ℝ}
    (h1 : ‖a - b‖ ≤ ε) (h2 : ‖a' - b'‖ ≤ ε) : ‖a * a' - b * b'‖ ≤ ε := by
  have e : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [e]
  refine (ultrametric_norm_add_le_max₄ _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    calc ‖a‖ * ‖a' - b'‖ ≤ 1 * ε := mul_le_mul ha h2 (norm_nonneg _) zero_le_one
      _ = ε := one_mul _
  · rw [norm_mul]
    calc ‖a - b‖ * ‖b'‖ ≤ ε * 1 := mul_le_mul h1 hb' (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = ε := mul_one _

end PadicNormCongruence
end Hzk
end G
end PadicSections
