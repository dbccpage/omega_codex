import Mathlib

namespace PadicSections
namespace G

open Filter

variable {A : Type*} [Field A]

theorem eventually_valuation_pow_mul_lt_one₂ (S : Finset (ValuationSubring A))
    (hR : ∀ W ∈ S, ∀ x y : A, W.valuation x < 1 → y ≠ 0 → ∃ N : ℕ, W.valuation x ^ N < W.valuation y)
    (b c : A) (hb : ∀ W ∈ S, W.valuation b < 1) (hc : c ≠ 0) :
    ∀ᶠ n in atTop, ∀ W ∈ S, W.valuation b ^ n * W.valuation c < 1 := by
  refine (eventually_all_finset S).2 (fun W hW => ?_)
  obtain ⟨N, hN⟩ := hR W hW b c⁻¹ (hb W hW) (inv_ne_zero hc)
  refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hcpos : 0 < W.valuation c := by rwa [Valuation.pos_iff]
  calc W.valuation b ^ n * W.valuation c ≤ W.valuation b ^ N * W.valuation c :=
        mul_le_mul' (pow_le_pow_right_of_le_one' (hb W hW).le hn) le_rfl
    _ < (W.valuation c)⁻¹ * W.valuation c := by
        gcongr; rw [← map_inv₀]; exact hN
    _ = 1 := inv_mul_cancel₀ hcpos.ne'

theorem exists_one_lt_valuation_forall_lt_one (M : Subfield A) (W0 : ValuationSubring A) (S : Finset (ValuationSubring A))
    (hR : ∀ W ∈ S, ∀ x y : A, W.valuation x < 1 → y ≠ 0 → ∃ N : ℕ, W.valuation x ^ N < W.valuation y)
    (t : A) (htM : t ∈ M) (ht : 1 < W0.valuation t)
    (hP : ∀ W ∈ S, ∃ b ∈ M, 1 < W0.valuation b ∧ W.valuation b < 1) :
    ∃ b ∈ M, 1 < W0.valuation b ∧ ∀ W ∈ S, W.valuation b < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨t, htM, ht, by simp⟩
  | insert W' S hW' ih =>
    have hRS : ∀ W ∈ S, ∀ x y : A, W.valuation x < 1 → y ≠ 0 →
        ∃ N : ℕ, W.valuation x ^ N < W.valuation y :=
      fun W hW => hR W (Finset.mem_insert_of_mem hW)
    obtain ⟨b, hbM, hb0, hbS⟩ := ih hRS (fun W hW => hP W (Finset.mem_insert_of_mem hW))
    obtain ⟨c, hcM, hc0, hcW'⟩ := hP W' (Finset.mem_insert_self _ _)
    have hcne : c ≠ 0 := by rintro rfl; simp at hc0
    have hbne : b ≠ 0 := by rintro rfl; simp at hb0
    obtain ⟨N, hN, hN1⟩ :=
      ((eventually_valuation_pow_mul_lt_one₂ S hRS b c hbS hcne).and (eventually_ge_atTop 1)).exists
    have hN0 : N ≠ 0 := by omega
    have hv0N : 1 < W0.valuation (b ^ N) := by rw [map_pow]; exact one_lt_pow₀ hb0 hN0
    by_cases hb' : W'.valuation b ≤ 1
    · refine ⟨b ^ N * c, M.mul_mem (M.pow_mem hbM N) hcM, ?_, ?_⟩
      · rw [map_mul]
        calc (1 : W0.ValueGroup) < 1 * W0.valuation c := by rw [one_mul]; exact hc0
          _ ≤ W0.valuation (b ^ N) * W0.valuation c := mul_le_mul' hv0N.le le_rfl
      · intro W hW
        rw [Finset.mem_insert] at hW
        rcases hW with rfl | hW
        · rw [map_mul, map_pow]
          calc W.valuation b ^ N * W.valuation c ≤ 1 * W.valuation c :=
                mul_le_mul' (pow_le_one₀ zero_le hb') le_rfl
            _ < 1 := by rw [one_mul]; exact hcW'
        · rw [map_mul, map_pow]; exact hN W hW
    · have hb1 : 1 < W'.valuation b := lt_of_not_ge hb'
      refine ⟨b ^ N * c / (1 + b ^ N), M.div_mem (M.mul_mem (M.pow_mem hbM N) hcM)
        (M.add_mem M.one_mem (M.pow_mem hbM N)), ?_, ?_⟩
      · have h1 : W0.valuation (1 + b ^ N) = W0.valuation (b ^ N) :=
          Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hv0N)
        have hne : W0.valuation (b ^ N) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hbne)
        rw [map_div₀, map_mul, h1, mul_div_cancel_left₀ _ hne]
        exact hc0
      · intro W hW
        rw [Finset.mem_insert] at hW
        rcases hW with rfl | hW
        · have hvN : 1 < W.valuation (b ^ N) := by rw [map_pow]; exact one_lt_pow₀ hb1 hN0
          have h1 : W.valuation (1 + b ^ N) = W.valuation (b ^ N) :=
            Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hvN)
          have hne : W.valuation (b ^ N) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hbne)
          rw [map_div₀, map_mul, h1, mul_div_cancel_left₀ _ hne]
          exact hcW'
        · have hvN : W.valuation (b ^ N) < 1 := by
            rw [map_pow]; exact pow_lt_one₀ zero_le (hbS W hW) hN0
          have h1 : W.valuation (1 + b ^ N) = 1 := by
            rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hvN), map_one]
          rw [map_div₀, h1, div_one, map_mul, map_pow]
          exact hN W hW

end G
end PadicSections
