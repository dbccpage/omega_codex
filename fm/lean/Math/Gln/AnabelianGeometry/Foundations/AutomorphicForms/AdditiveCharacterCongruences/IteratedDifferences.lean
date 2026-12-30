import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.Kolchin.Statement

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {F : Type} [Field F] (v : Valuation F NNReal)

theorem valuation_iterDiff_sum_le (hc : DiffChar) (hl : DiffLin) {A ι : Type} [AddCommGroup A]
    (s : Finset ι) (a : ι → F) (χ : ι → AddChar A F) (C c : NNReal)
    (h1 : ∀ j y, v (χ j y) ≤ 1) (h2 : ∀ j y, v (χ j y - 1) ≤ c) (h3 : ∀ j ∈ s, v (a j) ≤ C)
    (r : ℕ) (h : Fin r → A) (x : A) :
    v (iterDiff r h (fun y => ∑ j ∈ s, a j * χ j y) x) ≤ C * c ^ r := by
  rw [hl A F ι r h s a (fun j y => χ j y) x]
  apply Valuation.map_sum_le
  intro j hj
  rw [hc A F r h (χ j) x, map_mul, map_mul, map_prod]
  have hp : ∏ i, v (χ j (h i) - 1) ≤ c ^ r := by
    calc ∏ i, v (χ j (h i) - 1) ≤ c ^ (Finset.univ : Finset (Fin r)).card :=
          Finset.prod_le_pow_card _ _ _ (fun i _ => h2 j (h i))
      _ = c ^ r := by simp
  calc v (a j) * (v (χ j x) * ∏ i, v (χ j (h i) - 1)) ≤ C * (1 * c ^ r) := by
        gcongr
        · exact h3 j hj
        · exact h1 j x
    _ = C * c ^ r := by ring

theorem exists_mul_pow_lt_one_of_lt_one (C c : NNReal) (hc : c < 1) : ∃ B : ℕ, ∀ r, B ≤ r → C * c ^ r < 1 := by
  rcases eq_or_ne C 0 with h0 | h0
  · exact ⟨0, fun r _ => by simp [h0]⟩
  · obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 h0)) hc
    refine ⟨n, fun r hr => ?_⟩
    calc C * c ^ r ≤ C * c ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hc.le hr) (by positivity)
      _ < C * C⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ h0

theorem valuation_iterDiff_sum_lt_one (hc : DiffChar) (hl : DiffLin) (C c : NNReal) (hc1 : c < 1) :
    ∃ B : ℕ, ∀ {A ι : Type} [AddCommGroup A] (s : Finset ι) (a : ι → F) (χ : ι → AddChar A F),
      (∀ j y, v (χ j y) ≤ 1) → (∀ j y, v (χ j y - 1) ≤ c) → (∀ j ∈ s, v (a j) ≤ C) →
      ∀ r, B ≤ r → ∀ (h : Fin r → A) (x : A),
        v (iterDiff r h (fun y => ∑ j ∈ s, a j * χ j y) x) < 1 := by
  obtain ⟨B, hB⟩ := exists_mul_pow_lt_one_of_lt_one C c hc1
  exact ⟨B, fun s a χ h1 h2 h3 r hr h x =>
    lt_of_le_of_lt (valuation_iterDiff_sum_le v hc hl s a χ C c h1 h2 h3 r h x) (hB r hr)⟩

theorem addChar_map_sum_eq_prod {A M ι : Type} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, AddChar.map_add_eq_mul, ih]

end FunctionFieldLFunctionRoots
end G
end PadicSections
