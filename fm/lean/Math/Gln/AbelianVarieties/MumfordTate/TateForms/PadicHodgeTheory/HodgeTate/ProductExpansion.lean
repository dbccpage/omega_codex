import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.AxSenTate.AxLemma

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n} {p : ℕ} [Fact p.Prime]

theorem padic_norm_natCast_le_one₃ (k : ℕ) : ‖(k : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) (k : ℤ)

theorem padic_norm_one_add_pow_sub_linear_le (z : ℚ_[p]) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖(1 + z) ^ k - 1 - k * z‖ ≤ ‖z‖ ^ 2 := by
  induction k with
  | zero =>
    simp only [pow_zero, sub_self, Nat.cast_zero, zero_mul, norm_zero]
    positivity
  | succ k ih =>
    have h1 : ‖1 + z‖ ≤ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) hz)
    have e : (1 + z) ^ (k + 1) - 1 - ((k + 1 : ℕ) : ℚ_[p]) * z
        = ((1 + z) ^ k - 1 - k * z) * (1 + z) + k * z ^ 2 := by push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖(1 + z) ^ k - 1 - k * z‖ * ‖1 + z‖ ≤ ‖z‖ ^ 2 * 1 :=
            mul_le_mul ih h1 (norm_nonneg _) (by positivity)
        _ = ‖z‖ ^ 2 := mul_one _
    · rw [norm_mul, norm_pow]
      calc ‖(k : ℚ_[p])‖ * ‖z‖ ^ 2 ≤ 1 * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (padic_norm_natCast_le_one₃ k) (by positivity)
        _ = ‖z‖ ^ 2 := one_mul _

theorem inv_prime_pow_sq_le (b : ℕ) (hb : 1 ≤ b) :
    (((p : ℝ) ^ b)⁻¹) ^ 2 ≤ ((p : ℝ) ^ (b + 1))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [inv_pow, ← pow_mul]
  exact (inv_le_inv₀ (pow_pos hp0 _) (pow_pos hp0 _)).2 (pow_le_pow_right₀ hp1.le (by omega))

theorem inv_prime_pow_sq_lt (b : ℕ) (hb : 2 ≤ b) :
    (((p : ℝ) ^ b)⁻¹) ^ 2 < ((p : ℝ) ^ (b + 1))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rw [inv_pow, ← pow_mul]
  exact (inv_lt_inv₀ (pow_pos hp0 _) (pow_pos hp0 _)).2 (pow_lt_pow_right₀ hp1 (by omega))

theorem padic_norm_one_add_pow_prime_sub_one (z : ℚ_[p]) (b : ℕ) (hb : 2 ≤ b) (hz : ‖z‖ = ((p : ℝ) ^ b)⁻¹) :
    ‖(1 + z) ^ p - 1‖ = ((p : ℝ) ^ (b + 1))⁻¹ := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hz1 : ‖z‖ ≤ 1 := by rw [hz]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
  have hE := padic_norm_one_add_pow_sub_linear_le z hz1 p
  have hpz : ‖(p : ℚ_[p]) * z‖ = ((p : ℝ) ^ (b + 1))⁻¹ := by
    rw [norm_mul, Padic.norm_p, hz, pow_succ, mul_inv, mul_comm]
  have hlt : ‖(1 + z) ^ p - 1 - p * z‖ < ‖(p : ℚ_[p]) * z‖ := by
    rw [hpz]
    calc ‖(1 + z) ^ p - 1 - p * z‖ ≤ ‖z‖ ^ 2 := hE
      _ = (((p : ℝ) ^ b)⁻¹) ^ 2 := by rw [hz]
      _ < _ := inv_prime_pow_sq_lt b hb
  have e : (1 + z) ^ p - 1 = (p : ℚ_[p]) * z + ((1 + z) ^ p - 1 - p * z) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hpz]

theorem padic_norm_one_add_pow_sub_one_of_lt_prime (z : ℚ_[p]) (b : ℕ) (hb : 1 ≤ b) (hz : ‖z‖ = ((p : ℝ) ^ b)⁻¹)
    (k : ℕ) (hk0 : 0 < k) (hkp : k < p) : ‖(1 + z) ^ k - 1‖ = ((p : ℝ) ^ b)⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hz1' : ‖z‖ < 1 := by rw [hz]; exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by omega))
  have hz0 : 0 < ‖z‖ := by rw [hz]; exact inv_pos.2 (pow_pos hp0 _)
  have hE := padic_norm_one_add_pow_sub_linear_le z hz1'.le k
  have hk : ‖(k : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hk0 hkp))
  have hkz : ‖(k : ℚ_[p]) * z‖ = ‖z‖ := by rw [norm_mul, hk, one_mul]
  have hlt : ‖(1 + z) ^ k - 1 - k * z‖ < ‖(k : ℚ_[p]) * z‖ := by
    rw [hkz]; nlinarith
  have e : (1 + z) ^ k - 1 = (k : ℚ_[p]) * z + ((1 + z) ^ k - 1 - k * z) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hkz, hz]

theorem ultrametric_norm_sub_le_max₁₂ {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (x y : E) :
    ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem exists_lt_prime_norm_sub_one_add_pow_le (v z : ℚ_[p]) (b : ℕ) (hb : 1 ≤ b) (hz : ‖z‖ = ((p : ℝ) ^ b)⁻¹)
    (hv : ‖v‖ ≤ ((p : ℝ) ^ b)⁻¹) :
    ∃ n : ℕ, n < p ∧ ‖v - ((1 + z) ^ n - 1)‖ ≤ ((p : ℝ) ^ (b + 1))⁻¹ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 < ((p : ℝ) ^ b)⁻¹ := inv_pos.2 (pow_pos hp0 _)
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hz1 : ‖z‖ ≤ 1 := by rw [hz]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
  have hq : ‖v / z‖ ≤ 1 := by
    rw [norm_div, hz, div_le_one hr0]; exact hv
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ_[p], (Q : ℚ_[p]) = v / z := ⟨⟨v / z, hq⟩, rfl⟩
  obtain ⟨n, hnp, hn⟩ := PadicInt.exists_mem_range Q
  have hn1 : ‖Q - (n : ℤ_[p])‖ < 1 := by
    rwa [IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits] at hn
  have hn2 : ‖v / z - n‖ ≤ (p : ℝ)⁻¹ := by
    have := (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one _ 0).1 (by simpa using hn1)
    rw [PadicInt.norm_def, PadicInt.coe_sub, hQ, PadicInt.coe_natCast] at this
    simpa using this
  refine ⟨n, hnp, ?_⟩
  have hE := padic_norm_one_add_pow_sub_linear_le z hz1 n
  have hzv : z * (v / z) = v := by field_simp
  have e : v - ((1 + z) ^ n - 1) = z * (v / z - n) - ((1 + z) ^ n - 1 - n * z) := by
    rw [mul_sub, hzv]; ring
  rw [e]
  refine (ultrametric_norm_sub_le_max₁₂ _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, hz, pow_succ, mul_inv]
    exact mul_le_mul_of_nonneg_left hn2 hr0.le
  · calc ‖(1 + z) ^ n - 1 - n * z‖ ≤ ‖z‖ ^ 2 := hE
      _ = (((p : ℝ) ^ b)⁻¹) ^ 2 := by rw [hz]
      _ ≤ _ := inv_prime_pow_sq_le b hb

theorem norm_prod_one_add_sub_one_sub_sum_le (f : ℕ → PadicAlgCl p) (δ : ℝ) (hδ : δ ≤ 1) (hf : ∀ i, ‖f i‖ ≤ δ)
    (N : ℕ) :
    ‖∏ i ∈ Finset.range N, (1 + f i) - 1‖ ≤ δ ∧
    ‖∏ i ∈ Finset.range N, (1 + f i) - 1 - ∑ i ∈ Finset.range N, f i‖ ≤ δ ^ 2 := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hf 0)
  induction N with
  | zero =>
    simp only [Finset.prod_range_zero, Finset.sum_range_zero, sub_self, norm_zero]
    exact ⟨hδ0, by positivity⟩
  | succ N ih =>
    obtain ⟨ih1, ih2⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hP : ‖∏ i ∈ Finset.range N, (1 + f i)‖ ≤ 1 := by
      have e : ∏ i ∈ Finset.range N, (1 + f i)
          = 1 + (∏ i ∈ Finset.range N, (1 + f i) - 1) := by ring
      rw [e]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (ih1.trans hδ))
    constructor
    · have e : (∏ i ∈ Finset.range N, (1 + f i)) * (1 + f N) - 1
          = (∏ i ∈ Finset.range N, (1 + f i) - 1) + (∏ i ∈ Finset.range N, (1 + f i)) * f N := by
        ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih1 ?_)
      rw [norm_mul]
      calc ‖∏ i ∈ Finset.range N, (1 + f i)‖ * ‖f N‖ ≤ 1 * δ :=
            mul_le_mul hP (hf N) (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
    · have e : (∏ i ∈ Finset.range N, (1 + f i)) * (1 + f N) - 1
            - (∑ i ∈ Finset.range N, f i + f N)
          = (∏ i ∈ Finset.range N, (1 + f i) - 1 - ∑ i ∈ Finset.range N, f i)
            + (∏ i ∈ Finset.range N, (1 + f i) - 1) * f N := by
        ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih2 ?_)
      rw [norm_mul, sq]
      exact mul_le_mul ih1 (hf N) (norm_nonneg _) hδ0

end MumfordTateTateForms
