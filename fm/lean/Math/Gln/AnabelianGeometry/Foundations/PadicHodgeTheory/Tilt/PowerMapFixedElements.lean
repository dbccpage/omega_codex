import Mathlib
open Finset
namespace PadicSections.G.LocalCurveModels
section
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem norm_sum_le_of_forall_le {s : Finset ℕ} {f : ℕ → C} {c : ℝ} (h0 : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) :
    ‖∑ i ∈ s, f i‖ ≤ c := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h0 h

theorem norm_pow_le_one₂ {a : C} (ha : ‖a‖ ≤ 1) (m : ℕ) : ‖a ^ m‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha

theorem norm_pow_sub_pow_le₃ {a b : C} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) : ‖a ^ m - b ^ m‖ ≤ ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  have : ‖∑ i ∈ range m, a ^ i * b ^ (m - 1 - i)‖ ≤ 1 := by
    apply norm_sum_le_of_forall_le zero_le_one
    intro i _
    rw [norm_mul]
    exact mul_le_one₀ (norm_pow_le_one₂ ha _) (norm_nonneg _) (norm_pow_le_one₂ hb _)
  calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := one_mul _

theorem norm_geom_sum_sub_mul_pow_le {a b : C} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖(∑ i ∈ range m, a ^ i * b ^ (m - 1 - i)) - (m : C) * b ^ (m - 1)‖ ≤ ‖a - b‖ := by
  have e : (m : C) * b ^ (m - 1) = ∑ i ∈ range m, b ^ i * b ^ (m - 1 - i) := by
    rw [Finset.sum_congr rfl (g := fun _ => b ^ (m - 1))]
    · simp
    · intro i hi
      rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
  rw [e, ← Finset.sum_sub_distrib]
  apply norm_sum_le_of_forall_le (norm_nonneg _)
  intro i _
  rw [← sub_mul, norm_mul]
  calc _ ≤ ‖a - b‖ * 1 := mul_le_mul (norm_pow_sub_pow_le₃ ha hb i) (norm_pow_le_one₂ hb _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem norm_pow_sub_pow_le_max_mul {a b : C} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (m : ℕ) :
    ‖a ^ m - b ^ m‖ ≤ max ‖a - b‖ ‖(m : C)‖ * ‖a - b‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  set S := ∑ i ∈ range m, a ^ i * b ^ (m - 1 - i)
  have h1 := norm_geom_sum_sub_mul_pow_le ha hb m
  have h2 : ‖(m : C) * b ^ (m - 1)‖ ≤ ‖(m : C)‖ := by
    rw [norm_mul]
    calc _ ≤ ‖(m : C)‖ * 1 := mul_le_mul_of_nonneg_left (norm_pow_le_one₂ hb _) (norm_nonneg _)
      _ = _ := mul_one _
  calc ‖S‖ = ‖(S - (m : C) * b ^ (m - 1)) + (m : C) * b ^ (m - 1)‖ := by rw [sub_add_cancel]
    _ ≤ max ‖S - (m : C) * b ^ (m - 1)‖ ‖(m : C) * b ^ (m - 1)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ _ := max_le_max h1 h2
end
end PadicSections.G.LocalCurveModels

namespace PadicSections.G.LocalCurveModels
def IsPowerPeriodic {R : Type} [Monoid R] (l : ℕ) (z : R) : Prop := ∃ f, 0 < f ∧ z ^ l ^ f = z

theorem pow_pow_mul_eq_self_of_pow_pow_eq_self₇ {R : Type} [Monoid R] {l f : ℕ} {z : R} (h : z ^ l ^ f = z) (k : ℕ) : z ^ l ^ (f * k) = z := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem exists_common_period_of_isPowerPeriodic {R : Type} [Monoid R] {l : ℕ} {z z' : R} (h : IsPowerPeriodic l z) (h' : IsPowerPeriodic l z') :
    ∃ F, 0 < F ∧ z ^ l ^ F = z ∧ z' ^ l ^ F = z' := by
  obtain ⟨f, hf, e⟩ := h; obtain ⟨f', hf', e'⟩ := h'
  refine ⟨f * f', Nat.mul_pos hf hf', pow_pow_mul_eq_self_of_pow_pow_eq_self₇ e f', ?_⟩
  rw [Nat.mul_comm]; exact pow_pow_mul_eq_self_of_pow_pow_eq_self₇ e' f

section
variable {C : Type} [NormedField C] [IsUltrametricDist C]

theorem norm_le_one_of_pow_pow_eq_self {l F : ℕ} (hl : 1 < l) (hF : 0 < F) {z : C} (h : z ^ l ^ F = z) : ‖z‖ ≤ 1 := by
  by_contra hc
  have hc' : 1 < ‖z‖ := not_le.mp hc
  have hq : 1 < l ^ F := Nat.one_lt_pow hF.ne' hl
  have h2 : ‖z‖ ^ 1 < ‖z‖ ^ (l ^ F) := pow_lt_pow_right₀ hc' hq
  have h3 : ‖z‖ ^ (l ^ F) = ‖z‖ := by rw [← norm_pow, h]
  rw [h3, pow_one] at h2
  exact lt_irrefl _ h2

theorem eq_of_isPowerPeriodic_of_norm_sub_lt_one {l : ℕ} (hl : 1 < l) (hn : ‖(l : C)‖ < 1) {z z' : C} (h : IsPowerPeriodic l z) (h' : IsPowerPeriodic l z')
    (hd : ‖z - z'‖ < 1) : z = z' := by
  obtain ⟨F, hF, e, e'⟩ := exists_common_period_of_isPowerPeriodic h h'
  have hz := norm_le_one_of_pow_pow_eq_self hl hF e
  have hz' := norm_le_one_of_pow_pow_eq_self hl hF e'
  have hc := norm_pow_sub_pow_le_max_mul hz hz' (l ^ F)
  rw [e, e'] at hc
  have hq : ‖((l ^ F : ℕ) : C)‖ < 1 := by
    rw [Nat.cast_pow, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hn hF.ne'
  have hM : max ‖z - z'‖ ‖((l ^ F : ℕ) : C)‖ < 1 := max_lt hd hq
  have h0 : ‖z - z'‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z - z'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    have := mul_lt_of_lt_one_left hpos hM
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

theorem norm_pow_pow_sub_le₂ {l : ℕ} (hl1 : ‖(l : C)‖ ≤ 1) {a b : C} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hd : ‖a - b‖ ≤ ‖(l : C)‖) (n : ℕ) : ‖a ^ l ^ n - b ^ l ^ n‖ ≤ ‖(l : C)‖ ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hA : ‖a ^ l ^ n‖ ≤ 1 := norm_pow_le_one₂ ha _
    have hB : ‖b ^ l ^ n‖ ≤ 1 := norm_pow_le_one₂ hb _
    have hle : ‖a ^ l ^ n - b ^ l ^ n‖ ≤ ‖(l : C)‖ := by
      calc _ ≤ ‖(l : C)‖ ^ n * ‖a - b‖ := ih
        _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hl1) (norm_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact hd
    have hc := norm_pow_sub_pow_le_max_mul hA hB l
    rw [max_eq_right hle, ← pow_mul, ← pow_mul, ← pow_succ] at hc
    calc _ ≤ ‖(l : C)‖ * ‖a ^ l ^ n - b ^ l ^ n‖ := hc
      _ ≤ ‖(l : C)‖ * (‖(l : C)‖ ^ n * ‖a - b‖) := mul_le_mul_of_nonneg_left ih (norm_nonneg _)
      _ = _ := by ring
end
end PadicSections.G.LocalCurveModels
