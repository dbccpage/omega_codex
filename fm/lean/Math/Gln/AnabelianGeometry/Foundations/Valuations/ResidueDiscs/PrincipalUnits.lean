import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace PrincipalUnitsValuation

variable {A : Type} [Field A] (O : ValuationSubring A)

theorem one_val {a : A} (h : O.valuation (a - 1) < 1) : O.valuation a = 1 := by
  have e : a = 1 + (a - 1) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]

theorem one_mul' {a b : A} (ha : O.valuation (a - 1) < 1) (hb : O.valuation (b - 1) < 1) :
    O.valuation (a * b - 1) < 1 := by
  have e : a * b - 1 = a * (b - 1) + (a - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ha
  rw [map_mul, one_val O ha, one_mul]
  exact hb

theorem one_inv {a : A} (ha : O.valuation (a - 1) < 1) : O.valuation (a⁻¹ - 1) < 1 := by
  have h1 := one_val O ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp at h1
  have e : a⁻¹ - 1 = -(a - 1) * a⁻¹ := by field_simp; ring
  rw [e, map_mul, Valuation.map_neg, map_inv₀, h1, inv_one, mul_one]
  exact ha

theorem one_pow' {a : A} (ha : O.valuation (a - 1) < 1) (n : ℕ) :
    O.valuation (a ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact one_mul' O ih ha

theorem ratio {x y : A} (hx : x ≠ 0) (h : O.valuation (y - x) < O.valuation x) :
    O.valuation (y / x - 1) < 1 := by
  have hv : O.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have e : y / x - 1 = (y - x) * x⁻¹ := by field_simp
  rw [e, map_mul, map_inv₀]
  have h2 := mul_lt_mul_of_pos_right h (zero_lt_iff.2 (inv_ne_zero hv))
  rwa [mul_inv_cancel₀ hv] at h2

theorem lt_one_iff {z : A} (hz : z ≠ 0) : O.valuation z < 1 ↔ z⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < O.valuation z := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz)
  exact (one_lt_inv₀ h0).symm

theorem keep_lt {K : Type} [Field K] [Algebra K A] {σ : A ≃ₐ[K] A}
    (hσ : ∀ x : A, x ∈ O ↔ σ x ∈ O) {z : A} (hz : O.valuation z < 1) :
    O.valuation (σ z) < 1 := by
  by_cases h0 : z = 0
  · rw [h0, map_zero, map_zero]
    exact zero_lt_one
  have h1 : σ z ≠ 0 := fun h => h0 ((map_eq_zero_iff σ σ.injective).1 h)
  rw [lt_one_iff O h1, ← map_inv₀, ← hσ]
  exact (lt_one_iff O h0).1 hz

theorem alg_val {L : Type} [Field L] [Algebra L A] {x : A} (hx : x ≠ 0) (ha : IsAlgebraic L x) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : L, c ≠ 0 ∧ O.valuation x ^ n = O.valuation (algebraMap L A c) := by
  classical
  obtain ⟨p, hp0, hpa⟩ := ha
  set f : ℕ → A := fun i => algebraMap L A (p.coeff i) * x ^ i with hfdef
  have hsum : ∑ i ∈ p.support, f i = 0 := by
    rw [← hpa, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hv : ∀ i, O.valuation (f i) =
      O.valuation (algebraMap L A (p.coeff i)) * O.valuation x ^ i := by
    intro i
    simp only [hfdef, map_mul, map_pow]
  have hne : p.support.Nonempty := Polynomial.nonempty_support_iff.2 hp0
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image p.support (fun i => O.valuation (f i)) hne
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
  have hx0 : O.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hc0 : ∀ i, p.coeff i ≠ 0 → O.valuation (algebraMap L A (p.coeff i)) ≠ 0 := fun i hi =>
    (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hi)
  have hf0 : ∀ i ∈ p.support, O.valuation (f i) ≠ 0 := by
    intro i hi
    rw [hv]
    exact mul_ne_zero (hc0 i (Polynomial.mem_support_iff.1 hi)) (pow_ne_zero _ hx0)
  obtain ⟨i, hi, hij⟩ : ∃ i ∈ p.support.erase j, O.valuation (f i) = O.valuation (f j) := by
    by_contra hno
    push Not at hno
    have hlt : ∀ i ∈ p.support.erase j, O.valuation (f i) < O.valuation (f j) := fun i hi =>
      lt_of_le_of_ne (hjmax i (Finset.mem_of_mem_erase hi)) (hno i hi)
    have h1 := Valuation.map_sum_lt O.valuation (hf0 j hj) hlt
    have h2 := Valuation.map_add_eq_of_lt_left O.valuation h1
    rw [Finset.add_sum_erase _ _ hj, hsum, map_zero] at h2
    exact hf0 j hj h2.symm
  have hine : i ≠ j := Finset.ne_of_mem_erase hi
  have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 (Finset.mem_of_mem_erase hi)
  rw [hv, hv] at hij
  rcases lt_or_gt_of_ne hine with hlt | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨d + 1, d.succ_pos, p.coeff i / p.coeff (i + d + 1), div_ne_zero hci hcj, ?_⟩
    rw [map_div₀, map_div₀, eq_div_iff (hc0 _ hcj)]
    apply mul_right_cancel₀ (pow_ne_zero i hx0)
    rw [hij, mul_right_comm, ← pow_add, mul_comm, show d + 1 + i = i + d + 1 by omega]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    refine ⟨d + 1, d.succ_pos, p.coeff j / p.coeff (j + d + 1), div_ne_zero hcj hci, ?_⟩
    rw [map_div₀, map_div₀, eq_div_iff (hc0 _ hci)]
    apply mul_right_cancel₀ (pow_ne_zero j hx0)
    rw [← hij, mul_right_comm, ← pow_add, mul_comm, show d + 1 + j = j + d + 1 by omega]

end PrincipalUnitsValuation
end G
end PadicSections
