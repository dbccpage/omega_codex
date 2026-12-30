import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SeriesFactorization.ClassOfProduct
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K3c
variable {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)

theorem chord_disc_coeff_bounds {la : S} {x y : K} {e : Fin (r + 1) → ℕ} (H : ChordMapHypotheses C la x y e 0) {x₀ y₀ x₁ y₁ : S}
    (hbp : IsChordBasePoint C x e x₀ y₀) (hc : ‖(x₁ - x₀) / (y₁ + y₀)‖ < 1) (j : Fin (r + 1)) :
    (∀ n : ℕ, ‖C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j ((n : ℤ) - ((3 * e j : ℕ) : ℤ))‖ ≤ 1) ∧
    ‖C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j ((e j : ℤ) - ((3 * e j : ℕ) : ℤ))‖ = 1 ∧
    (∀ n < e j, ‖C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j ((n : ℤ) - ((3 * e j : ℕ) : ℤ))‖ < 1) ∧
    (∀ i < -((3 * e j : ℕ) : ℤ), C.co (ChordNumerator C x y x₀ y₀ x₁ y₁) j i = 0) ∧
    (∀ i < -((2 * e j : ℕ) : ℤ), C.co (x - C.c x₀) j i = 0) ∧
    ‖C.co (x - C.c x₀) j (-((2 * e j : ℕ) : ℤ))‖ = 1 ∧ (∀ i, ‖C.co (x - C.c x₀) j i‖ ≤ 1) := by
  obtain ⟨-, -, -, -, -, -, -, -, hx1, hy1, -, htx, hty, hlead⟩ := H
  obtain ⟨hx0, he0, hy0⟩ := hbp
  have hum : IsUltrametricDist S := C.toLr.ul.1
  have hxc : ∀ i, ‖C.co x j i‖ ≤ 1 := fun i => (C.nr x 1 zero_le_one).1 hx1 j i
  have hyc : ∀ i, ‖C.co y j i‖ ≤ 1 := fun i => (C.nr y 1 zero_le_one).1 hy1 j i
  have hxz : ∀ i < -((2 * e j : ℕ) : ℤ), C.co x j i = 0 := fun i hi => norm_le_zero_iff.1 (htx j i (by push_cast at hi; exact hi))
  have hyz : ∀ i < -((3 * e j : ℕ) : ℤ), C.co y j i = 0 := fun i hi => norm_le_zero_iff.1 (hty j i (by push_cast at hi; exact hi))
  have hite : ∀ (i : ℤ) (w : S), ‖w‖ ≤ 1 → ‖(if i = 0 then w else 0)‖ ≤ 1 := fun i w hw => by split_ifs <;> simp [hw]
  have hD1 : ‖C.co (x - C.c x₀) j (-((2 * e j : ℕ) : ℤ))‖ = 1 := by
    rw [coeff_sub_const]
    by_cases he : e j = 0
    · rw [he]; simp only [mul_zero, Nat.cast_zero, neg_zero, if_pos rfl]
      rw [norm_sub_rev]; exact he0 j he
    · rw [if_neg (by omega), sub_zero]; push_cast; exact hlead j (Nat.pos_of_ne_zero he)
  refine ⟨fun n => ?_, ?_, fun n hn => ?_, fun i hi => ?_, fun i hi => ?_, hD1, fun i => ?_⟩
  · rw [coeff_chordNumerator]
    exact norm_sub_sub_mul_add_le_one (hxc _) (hite _ _ hx0) (hyc _) (hite _ _ hy0.le) hc
  · rw [coeff_chordNumerator]
    have hi : (e j : ℤ) - ((3 * e j : ℕ) : ℤ) = -((2 * e j : ℕ) : ℤ) := by push_cast; ring
    rw [hi]
    have hA : ‖C.co x j (-((2 * e j : ℕ) : ℤ)) - (if -((2 * e j : ℕ) : ℤ) = 0 then x₀ else 0)‖ = 1 := by
      rw [← coeff_sub_const]; exact hD1
    exact norm_sub_mul_eq_one hA ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hyc _) (hite _ _ hy0.le))) hc
  · have hne : (n : ℤ) - ((3 * e j : ℕ) : ℤ) ≠ 0 := by push_cast; omega
    rw [coeff_chordNumerator, hxz _ (by push_cast; omega)]
    simp only [if_neg hne, add_zero, sub_zero, zero_sub, norm_neg, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hyc _)) hc
  · have hne : i ≠ 0 := by push_cast at hi; omega
    rw [coeff_chordNumerator, hxz _ (by push_cast at hi ⊢; omega), hyz _ hi]; simp [if_neg hne]
  · rw [coeff_sub_const, hxz _ hi, if_neg (by push_cast at hi; omega)]; simp
  · rw [coeff_sub_const]
    have hs : ∀ a b : S, ‖a - b‖ ≤ max ‖a‖ ‖b‖ := fun a b => by
      rw [sub_eq_add_neg, ← norm_neg b]; exact IsUltrametricDist.norm_add_le_max _ _
    exact (hs _ _).trans (max_le (hxc _) (hite _ _ hx0))
end K3c
end PadicSections.G.LocalCurveModels
