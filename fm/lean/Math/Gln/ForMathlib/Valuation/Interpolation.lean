import Gln.ForMathlib.Compatibility02.Lemmas

open Finset

variable {R A Γ ι κ : Type*} [CommRing R] [Monoid A] [LinearOrderedCommGroupWithZero Γ] [Fintype ι]

theorem Valuation.exists_map_mul_prod_sub_le (v : Valuation R Γ) {χ : ι → A →* R}
    (integral : ∀ i a, v (χ i a) ≤ 1) {c : ι → R} {r : Γ}
    (sum_le : ∀ a, v (∑ i, c i * χ i a) ≤ r) (i₀ : ι) {T : Set κ} {x : κ → A} {y : κ → R}
    (covers : ∀ i ≠ i₀, (∀ a, v (χ i a - χ i₀ a) < 1) → ∃ k ∈ T, χ i (x k) = y k) :
    ∃ s : Finset κ, ↑s ⊆ T ∧ v (c i₀) * ∏ k ∈ s, v (χ i₀ (x k) - y k) ≤ r := by
  classical
  let Small (c : ι → R) := ∀ a, v (∑ i, c i * χ i a) ≤ r
  let multipliers : Submonoid (ι → R) :=
    { carrier := {φ | ∀ c, Small c → Small (c * φ)}
      mul_mem' hφ hψ c hc := by simpa only [mul_assoc] using hψ _ (hφ c hc)
      one_mem' := by simp }
  have factor (x) {y} (hy : v y ≤ 1) : (χ · x - y) ∈ multipliers := fun c small a ↦
    calc v (∑ i, c i * (χ i x - y) * χ i a)
      _ = v (∑ i, c i * χ i (x * a) - y * ∑ i, c i * χ i a) := by
        simp [mul_sum, mul_sub, sub_mul, mul_assoc, mul_left_comm y]
      _ ≤ r := v.map_sub_le (small (x * a)) (by grw [map_mul, hy, small a, one_mul])
  let far : Finset ι := {j | ∃ a, 1 ≤ v (χ j a - χ i₀ a)}
  choose! z separates using fun j (hj : j ∈ far) ↦ (mem_filter.1 hj).2
  let Ψ := ∏ j ∈ far, (χ · (z j) - χ j (z j))
  have Ψ_mem : Ψ ∈ multipliers := prod_mem fun j _ ↦ factor (z j) (integral j (z j))
  have Ψ_large : 1 ≤ v (Ψ i₀) := by
    simpa [Ψ, v.map_sub_swap (χ i₀ (z _))] using one_le_prod separates
  have covered : ∀ j : {j // j ≠ i₀ ∧ j ∉ far}, ∃ k ∈ T, χ j (x k) = y k :=
    fun ⟨j, ne, near⟩ ↦ covers j ne (by simpa [far] using near)
  choose k mem eq using covered
  let s := univ.image k
  let Φ := ∏ l ∈ s, (χ · (x l) - y l)
  have Φ_mem : Φ ∈ multipliers :=
    prod_mem (forall_mem_image.2 fun j _ ↦ factor (x (k j)) (by grw [← eq, integral]))
  have vanishes (i) (ne : i ≠ i₀) : c i * Φ i * Ψ i = 0 := by
    by_cases hi : i ∈ far
    · simp [Ψ, prod_eq_zero hi]
    · simp [Φ, s, prod_eq_zero (mem_image_of_mem k (mem_univ ⟨i, ne, hi⟩)), ← eq]
  have small : Small (c * Φ * Ψ) := Ψ_mem _ (Φ_mem c sum_le)
  refine ⟨s, by grind, ?_⟩
  calc v (c i₀) * ∏ l ∈ s, v (χ i₀ (x l) - y l)
    _ = v (c i₀ * Φ i₀) := by simp [Φ]
    _ ≤ v (c i₀ * Φ i₀) * v (Ψ i₀) := le_mul_of_one_le_right' Ψ_large
    _ = v (∑ i, c i * Φ i * Ψ i) := by rw [Fintype.sum_eq_single i₀ vanishes, ← map_mul]
    _ ≤ r := by simpa using small 1
