import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type} [NormedField F] [IsUltrametricDist F]

theorem norm_multiset_sum_le_of_forall_le (B : Multiset F) (e : ℝ) (he : 0 ≤ e) (h : ∀ b ∈ B, ‖b‖ ≤ e) :
    ‖B.sum‖ ≤ e := by
  induction B using Multiset.induction_on with
  | empty => simpa using he
  | cons a B ih =>
    rw [Multiset.sum_cons]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Multiset.mem_cons_self _ _)) (ih fun b hb => h b (Multiset.mem_cons_of_mem hb)))

theorem norm_fin_sum_le_of_forall_le {n : ℕ} (X : Fin n → F) (e : ℝ) (he : 0 ≤ e) (h : ∀ i, ‖X i‖ ≤ e) :
    ‖∑ i, X i‖ ≤ e := by
  have := norm_multiset_sum_le_of_forall_le ((Finset.univ : Finset (Fin n)).val.map X) e he (by
    intro b hb; obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hb; exact h i)
  simpa [Finset.sum_eq_multiset_sum] using this

theorem ultrametric_norm_sub_le_of_four_steps (a b c d e : F) (r : ℝ) (h1 : ‖a - b‖ ≤ r) (h2 : ‖b - c‖ ≤ r)
    (h3 : ‖c - d‖ ≤ r) (h4 : ‖d - e‖ ≤ r) : ‖a - e‖ ≤ r := by
  have : a - e = (a - b) + ((b - c) + ((c - d) + (d - e))) := by ring
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 ?_)
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h2 ?_)
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h3 h4)

theorem norm_powerSum_map_div_sub_mul_powerSum_le {K : Type} [NormedField K] [IsUltrametricDist K] (B : Multiset K)
    (hB : ∀ b ∈ B, ‖b‖ = 1) (q : K) (hq : ‖q‖ ≤ 1) (N m : ℕ) (hmN : m < N) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ b ∈ B, ‖b ^ N - 1‖ ≤ δ) :
    ‖ps (B.map fun b => q / b) m - q ^ m * ps B (N - m)‖ ≤ δ := by
  rw [ps, ps, Multiset.map_map, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_sub]
  refine norm_multiset_sum_le_of_forall_le _ δ hδ fun z hz => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hz
  have hb0 : b ≠ 0 := by intro h0; have := hB b hb; rw [h0, norm_zero] at this; exact zero_ne_one this
  obtain ⟨n, rfl⟩ : ∃ n, N = m + n := ⟨N - m, by omega⟩
  have e : (Function.comp (fun b => b ^ m) (fun b => q / b)) b - q ^ m * b ^ (m + n - m) =
      q ^ m / b ^ m * (1 - b ^ (m + n)) := by
    simp only [Function.comp, Nat.add_sub_cancel_left, pow_add]
    have hbm : b ^ m ≠ 0 := pow_ne_zero _ hb0
    rw [div_pow, mul_sub, mul_one, ← mul_assoc, div_mul_cancel₀ _ hbm]
  rw [e, norm_mul, norm_div, norm_pow, norm_pow, hB b hb, one_pow, div_one, norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq)).trans (h b hb)

end FunctionFieldLFunctionRoots
end G
end PadicSections
