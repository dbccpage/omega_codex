import Gln.ForMathlib.GeometryOfNumbers.Transference

open Finset
open Fintype (card)

variable {X J : Type} [Fintype X] [Fintype J] [Nonempty X] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h

theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ 4 * card X ^ 4 + ∑ j, |R j x| := by
  classical
  let φ := Fintype.linearCombination ℝ fun j x ↦ (R j x / q : ℝ)
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (u · / q : X → ℝ) = (y ⬝ᵥ u : ℤ) / q := by
    simp [dotProduct, sum_div, mul_div_assoc]
  have relations (y : X → ℤ) (short : ∀ x, card X / (q : ℝ) * |y x| ≤ card X)
      (integer : ∀ g, (↑) ∘ y ⬝ᵥ φ g ∈ AddSubgroup.zmultiples (1 : ℝ)) : y ⬝ᵥ S = 0 := by
    refine h y (fun x ↦ by simpa [field, ← Int.cast_le (R := ℝ)] using short x) fun j ↦ ?_
    by_contra ne
    obtain ⟨m, half⟩ : ∃ m : ℤ, (m * 2 : ℝ) = 1 := by
      simpa [φ, value, ne, AddSubgroup.mem_zmultiples_iff, field]
        using integer (Pi.single j (q / (2 * y ⬝ᵥ R j : ℤ)))
    norm_cast at half
    omega
  obtain ⟨g, Z, near⟩ : ∃ (g : J → ℝ) (Z : X → ℤ),
      ‖(S · / q : X → ℝ) - (φ g + (↑) ∘ Z)‖ ≤ 4 * card X ^ 3 * (card X / q) :=
    φ.toAddMonoidHom.exists_norm_sub_add_intCast_le (by positivity)
      fun y short integer ↦ by simp [value, relations y short integer]
  refine ⟨(⌊g ·⌋), Z, fun x ↦ ?_⟩
  have le : |S x / q - (φ g x + Z x)| ≤ _ := (norm_le_pi_norm _ x).trans near
  rify
  calc |S x - (∑ j, (⌊g j⌋ : ℝ) * R j x + Z x * q)|
    _ = |q * (S x / q - (φ g x + Z x)) + ∑ j, (g j - ⌊g j⌋) * R j x| := by
      congr 1
      simp [φ, Fintype.linearCombination_apply, ← mul_div_assoc, ← sum_div, sub_mul,
        -Int.self_sub_floor, field]
      ring
    _ ≤ q * |S x / q - (φ g x + Z x)| + ∑ j, Int.fract (g j) * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp [Int.abs_fract]
    _ ≤ 4 * card X ^ 4 + ∑ j, |(R j x : ℝ)| := by
      grw [le, Int.fract_lt_one]
      simp [field]
