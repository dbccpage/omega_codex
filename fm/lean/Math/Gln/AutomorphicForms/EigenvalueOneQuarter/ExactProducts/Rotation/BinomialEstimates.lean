import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Real.Sqrt

open Finset
open scoped NNReal

namespace ExactProducts

def binomialCoeff (n j : ℕ) : ℕ := n.choose j

def shiftedBinomialCoeff (n j : ℕ) : ℕ := (n + 1).choose j - n.choose j

def doubleBinomialCoeff (n j k : ℕ) : ℕ := binomialCoeff n j * binomialCoeff n k

def shiftedDoubleBinomialCoeff (n j k : ℕ) : ℕ := shiftedBinomialCoeff n j * binomialCoeff n k + binomialCoeff n j * shiftedBinomialCoeff n k

noncomputable def normalisedMonomial (c₀ c₁ : ℝ≥0) (n j k : ℕ) : ℝ≥0 :=
  c₀ ^ j * c₁ ^ k / NNReal.sqrt ((1 + c₀ ^ 2) * (1 + c₁ ^ 2)) ^ n

theorem shiftedBinomialCoeff_zero (n : ℕ) : shiftedBinomialCoeff n 0 = 0 := by simp [shiftedBinomialCoeff]

theorem shiftedBinomialCoeff_succ (n j : ℕ) : shiftedBinomialCoeff n (j + 1) = n.choose j := by
  simp [shiftedBinomialCoeff, Nat.choose_succ_succ']

noncomputable def binomWt (N : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  (N.choose j : ℝ) * x ^ j * (1 - x) ^ (N - j)

theorem binomWt_nonneg (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (j : ℕ) :
    0 ≤ binomWt N x j := by
  have : 0 ≤ 1 - x := by linarith
  unfold binomWt
  positivity

theorem sum_binomWt (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ j ∈ range (N + 1), binomWt N x j = 1 := by
  have h := bernstein.probability N ⟨x, h0, h1⟩
  rw [Finset.sum_range]
  simpa only [bernstein_apply, binomWt] using h

theorem sum_sq_mul_binomWt {N : ℕ} (hN : N ≠ 0) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ∑ j ∈ range (N + 1), (x - (j : ℝ) / N) ^ 2 * binomWt N x j = x * (1 - x) / N := by
  have h := bernstein.variance hN ⟨x, h0, h1⟩
  rw [Finset.sum_range]
  simpa only [bernstein_apply, binomWt, bernstein.z] using h

theorem choose_mul_pow_div {q : ℝ} (hq : 0 ≤ q) {n j : ℕ} (hj : j ≤ n + 1) :
    ((n + 1).choose j : ℝ) * (q ^ j / (1 + q) ^ n) =
      (1 + q) * binomWt (n + 1) (q / (1 + q)) j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hj
  have hpos : 0 < 1 + q := by linarith
  have h1 : 1 - q / (1 + q) = 1 / (1 + q) := by field_simp; ring
  have h2 : n + 1 - j = m := by omega
  have e : (1 + q) ^ n = (1 + q) ^ j * (1 + q) ^ m / (1 + q) := by
    rw [← pow_add, ← hm, pow_succ]; field_simp
  rw [binomWt, h1, h2, div_pow, div_pow, one_pow, e]
  field_simp

theorem binomialCoeff_cast {n j : ℕ} (hj : j ≤ n + 1) :
    (binomialCoeff n j : ℝ) = ((n + 1).choose j : ℝ) * (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have h : ((n.choose j * (n + 1) : ℕ) : ℝ) = (((n + 1).choose j * (n + 1 - j) : ℕ) : ℝ) := by
    rw [Nat.choose_mul_succ_eq]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hj] at h
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [binomialCoeff]
  field_simp
  linarith

theorem shiftedBinomialCoeff_cast {n j : ℕ} (hj : j ≤ n + 1) :
    (shiftedBinomialCoeff n j : ℝ) = ((n + 1).choose j : ℝ) * ((j : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have h := binomialCoeff_cast hj
  rw [binomialCoeff] at h
  rw [shiftedBinomialCoeff, Nat.cast_sub (Nat.choose_le_succ n j), h]
  ring

theorem normalisedMonomial_sq (c₀ c₁ : ℝ≥0) (n j k : ℕ) :
    (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 =
      (((c₀ : ℝ) ^ 2) ^ j / (1 + (c₀ : ℝ) ^ 2) ^ n) *
        (((c₁ : ℝ) ^ 2) ^ k / (1 + (c₁ : ℝ) ^ 2) ^ n) := by
  have h : (normalisedMonomial c₀ c₁ n j k) ^ 2 =
      ((c₀ ^ 2) ^ j / (1 + c₀ ^ 2) ^ n) * ((c₁ ^ 2) ^ k / (1 + c₁ ^ 2) ^ n) := by
    rw [normalisedMonomial, div_pow, ← pow_mul, mul_comm n 2, pow_mul, NNReal.sq_sqrt, mul_pow, mul_pow,
      div_mul_div_comm, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm k 2]
  exact_mod_cast h

theorem choose_mul_normalisedMonomial_sq (c₀ c₁ : ℝ≥0) {n j k : ℕ} (hj : j ≤ n + 1) (hk : k ≤ n + 1) :
    ((n + 1).choose j : ℝ) * ((n + 1).choose k : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 =
      (1 + (c₀ : ℝ) ^ 2) * (1 + (c₁ : ℝ) ^ 2) *
        (binomWt (n + 1) ((c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2)) j *
          binomWt (n + 1) ((c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2)) k) := by
  rw [normalisedMonomial_sq, mul_mul_mul_comm, choose_mul_pow_div (sq_nonneg _) hj,
    choose_mul_pow_div (sq_nonneg _) hk]
  ring

theorem div_one_add_le_one {q : ℝ} (hq : 0 ≤ q) : q / (1 + q) ≤ 1 := by
  rw [div_le_one (by linarith)]; linarith

theorem choose_mul_normalisedMonomial_sq_le {c₀ c₁ : ℝ≥0} (hc : c₀ ^ 2 + c₁ ^ 2 = 1) {n j k : ℕ}
    (hj : j ≤ n + 1) (hk : k ≤ n + 1) :
    ((n + 1).choose j : ℝ) * ((n + 1).choose k : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤
      4 * (binomWt (n + 1) ((c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2)) j *
          binomWt (n + 1) ((c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2)) k) := by
  have hc' : (c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 = 1 := by exact_mod_cast hc
  rw [choose_mul_normalisedMonomial_sq c₀ c₁ hj hk]
  have h0 := sq_nonneg (c₀ : ℝ)
  have h1 := sq_nonneg (c₁ : ℝ)
  refine mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg ?_ ?_)
  · exact binomWt_nonneg _ (by positivity) (div_one_add_le_one h0) _
  · exact binomWt_nonneg _ (by positivity) (div_one_add_le_one h1) _

theorem cast_div_mem {n j : ℕ} (hj : j ≤ n + 1) :
    0 ≤ (j : ℝ) / ((n + 1 : ℕ) : ℝ) ∧ (j : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
  ⟨by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast hj⟩

theorem sum_doubleBinomialCoeff_le_four {c₀ c₁ : ℝ≥0} (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (n : ℕ) :
    ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
      (doubleBinomialCoeff n j k : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤ 4 := by
  have h0 := sq_nonneg (c₀ : ℝ)
  have h1 := sq_nonneg (c₁ : ℝ)
  calc _ ≤ ∑ j ∈ range (n + 1 + 1), ∑ k ∈ range (n + 1 + 1),
        4 * (binomWt (n + 1) ((c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2)) j *
          binomWt (n + 1) ((c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2)) k) := by
        refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
        have hj' : j ≤ n + 1 := by have := mem_range.1 hj; omega
        have hk' : k ≤ n + 1 := by have := mem_range.1 hk; omega
        refine le_trans ?_ (choose_mul_normalisedMonomial_sq_le hc hj' hk')
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [doubleBinomialCoeff, binomialCoeff, binomialCoeff]
        exact_mod_cast Nat.mul_le_mul (Nat.choose_le_succ n j) (Nat.choose_le_succ n k)
    _ = 4 := by
        simp only [← mul_sum]
        rw [sum_binomWt _ (by positivity) (div_one_add_le_one h1)]
        simp only [mul_one]
        rw [sum_binomWt _ (by positivity) (div_one_add_le_one h0), mul_one]

theorem abs_bilinear_le {u u' p p' δ : ℝ} (hu0 : 0 ≤ u') (hu1 : u' ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (h : 1 - 2 * p - 2 * p' + 3 * p * p' = 0) (hδ : 0 < δ) :
    |(1 - u) * (1 - u') - (u * (1 - u') + (1 - u) * u')| ≤
      2 * δ + ((p - u) ^ 2 + (p' - u') ^ 2) / δ := by
  have e : (1 - u) * (1 - u') - (u * (1 - u') + (1 - u) * u') =
      (2 - 3 * u') * (p - u) + (2 - 3 * p) * (p' - u') := by linear_combination h
  have key : ∀ a x : ℝ, |a| ≤ 2 → |a * x| ≤ δ + x ^ 2 / δ := by
    intro a x ha
    have h2 : 2 * |x| ≤ δ + x ^ 2 / δ := by
      have : δ + x ^ 2 / δ - 2 * |x| = (δ - |x|) ^ 2 / δ := by
        rw [← sq_abs x]; field_simp; ring
      have : 0 ≤ (δ - |x|) ^ 2 / δ := by positivity
      linarith
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg x)).trans h2
  rw [e, add_div]
  have k1 := key (2 - 3 * u') (p - u) (abs_le.2 ⟨by linarith, by linarith⟩)
  have k2 := key (2 - 3 * p) (p' - u') (abs_le.2 ⟨by linarith, by linarith⟩)
  have k3 := abs_add_le ((2 - 3 * u') * (p - u)) ((2 - 3 * p) * (p' - u'))
  linarith

theorem sum_abs_doubleBinomialCoeff_sub_le {c₀ c₁ : ℝ≥0} (hc : c₀ ^ 2 + c₁ ^ 2 = 1) (n : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hn : 1 ≤ ((n : ℝ) + 1) * δ ^ 2) :
    ∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
      |(doubleBinomialCoeff n j k : ℝ) - (shiftedDoubleBinomialCoeff n j k : ℝ)| * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤ 16 * δ := by
  have hc' : (c₀ : ℝ) ^ 2 + (c₁ : ℝ) ^ 2 = 1 := by exact_mod_cast hc
  have h0 := sq_nonneg (c₀ : ℝ)
  have h1 := sq_nonneg (c₁ : ℝ)
  have hT := fun j k => choose_mul_normalisedMonomial_sq_le hc (n := n) (j := j) (k := k)
  have hp0 : 0 ≤ (c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2) := by positivity
  have hq0 : 0 ≤ (c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2) := by positivity
  have hp1 := div_one_add_le_one h0
  have hq1 := div_one_add_le_one h1
  have hH : 1 - 2 * ((c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2)) - 2 * ((c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2)) +
      3 * ((c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2)) * ((c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2)) = 0 := by
    field_simp
    linear_combination (-1 : ℝ) * hc'
  generalize (c₀ : ℝ) ^ 2 / (1 + (c₀ : ℝ) ^ 2) = p at hT hp0 hp1 hH
  generalize (c₁ : ℝ) ^ 2 / (1 + (c₁ : ℝ) ^ 2) = q at hT hq0 hq1 hH
  have hvar : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∑ j ∈ range (n + 1 + 1),
      (x - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 * binomWt (n + 1) x j ≤ δ ^ 2 := by
    intro x hx0 hx1
    rw [sum_sq_mul_binomWt (Nat.succ_ne_zero n) hx0 hx1, div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have sp := sum_binomWt (n + 1) hp0 hp1
  have sq := sum_binomWt (n + 1) hq0 hq1
  calc _ ≤ ∑ j ∈ range (n + 1 + 1), ∑ k ∈ range (n + 1 + 1),
        (8 * δ * (binomWt (n + 1) p j * binomWt (n + 1) q k) +
          4 / δ * ((p - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 * binomWt (n + 1) p j *
            binomWt (n + 1) q k) +
          4 / δ * (binomWt (n + 1) p j *
            ((q - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 * binomWt (n + 1) q k))) := by
        refine sum_le_sum fun j hj => sum_le_sum fun k hk => ?_
        have hj' : j ≤ n + 1 := by have := mem_range.1 hj; omega
        have hk' : k ≤ n + 1 := by have := mem_range.1 hk; omega
        have hb := abs_bilinear_le (u := (j : ℝ) / ((n + 1 : ℕ) : ℝ))
          (cast_div_mem hk').1 (cast_div_mem hk').2 hp0 hp1 hH hδ
        have e : (doubleBinomialCoeff n j k : ℝ) - (shiftedDoubleBinomialCoeff n j k : ℝ) =
            ((n + 1).choose j : ℝ) * ((n + 1).choose k : ℝ) *
              ((1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) * (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) -
                ((j : ℝ) / ((n + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) +
                  (1 - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) * ((k : ℝ) / ((n + 1 : ℕ) : ℝ)))) := by
          rw [doubleBinomialCoeff, shiftedDoubleBinomialCoeff, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
            binomialCoeff_cast hj', binomialCoeff_cast hk', shiftedBinomialCoeff_cast hj', shiftedBinomialCoeff_cast hk']
          ring
        rw [e, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤
          ((n + 1).choose j : ℝ) * ((n + 1).choose k : ℝ)), mul_right_comm]
        refine (mul_le_mul (hT j k hj' hk') hb (abs_nonneg _) (mul_nonneg (by norm_num)
          (mul_nonneg (binomWt_nonneg _ hp0 hp1 _) (binomWt_nonneg _ hq0 hq1 _)))).trans_eq ?_
        ring
    _ = 8 * δ + 4 / δ * (∑ j ∈ range (n + 1 + 1),
          (p - (j : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 * binomWt (n + 1) p j) +
          4 / δ * (∑ k ∈ range (n + 1 + 1),
          (q - (k : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ 2 * binomWt (n + 1) q k) := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul, sp, sq, mul_one, one_mul]
    _ ≤ 8 * δ + 4 / δ * δ ^ 2 + 4 / δ * δ ^ 2 := by
        have := hvar p hp0 hp1
        have := hvar q hq0 hq1
        gcongr
    _ = 16 * δ := by field_simp; ring

theorem exists_rot_numbers {c₀ c₁ : ℝ≥0} (hc : c₀ ^ 2 + c₁ ^ 2 = 1) {η : ℝ} (hη : 0 < η) :
    ∃ n : ℕ,
      (∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
        ((min (doubleBinomialCoeff n j k) (shiftedDoubleBinomialCoeff n j k) : ℕ) : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤ 4) ∧
      (∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
        ((doubleBinomialCoeff n j k - shiftedDoubleBinomialCoeff n j k : ℕ) : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤ η) ∧
      (∑ j ∈ range (n + 2), ∑ k ∈ range (n + 2),
        ((shiftedDoubleBinomialCoeff n j k - doubleBinomialCoeff n j k : ℕ) : ℝ) * (normalisedMonomial c₀ c₁ n j k : ℝ) ^ 2 ≤ η) := by
  have hδ : 0 < η / 16 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (η / 16) ^ 2)
  have hn' : 1 ≤ ((n : ℝ) + 1) * (η / 16) ^ 2 := by
    rw [div_le_iff₀ (by positivity)] at hn
    nlinarith [sq_nonneg (η / 16)]
  have h := sum_abs_doubleBinomialCoeff_sub_le hc n hδ hn'
  have h16 : 16 * (η / 16) = η := by ring
  rw [h16] at h
  have hsub : ∀ a b : ℕ, ((a - b : ℕ) : ℝ) ≤ |(a : ℝ) - b| := by
    intro a b
    rcases le_total b a with hab | hab
    · rw [Nat.cast_sub hab]; exact le_abs_self _
    · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero]; exact abs_nonneg _
  refine ⟨n, le_trans ?_ (sum_doubleBinomialCoeff_le_four hc n), le_trans ?_ h, le_trans ?_ h⟩ <;>
    refine sum_le_sum fun j _ => sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  · exact_mod_cast min_le_left _ _
  · exact hsub _ _
  · rw [abs_sub_comm]; exact hsub _ _

end ExactProducts
