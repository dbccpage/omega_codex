import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.TranslationPoints.Defs
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.RationalInverse
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.LaurentUnitCriterion
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels

section K
variable {r : ℕ} {S K : Type} [NormedField S] [NormedCommRing K] (L : Lr r S K)

theorem coeff_mul_small_tail_constant_term (z w : K) (j : Fin (r + 1)) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hz1 : ∀ j i, ‖L.co z j i‖ ≤ 1) (hw1 : ∀ j i, ‖L.co w j i‖ ≤ 1)
    (hzt : ∀ i < 0, ‖L.co z j i‖ ≤ ρ) (hwt : ∀ i < 0, ‖L.co w j i‖ ≤ ρ) :
    (∀ j i, ‖L.co (z * w) j i‖ ≤ 1) ∧ (∀ i < 0, ‖L.co (z * w) j i‖ ≤ ρ) ∧
      ‖L.co (z * w) j 0 - L.co z j 0 * L.co w j 0‖ ≤ ρ := by
  have := L.ul.1
  obtain ⟨h1, h2⟩ := norm_coeff_mul_le_and_leading_sub_le L z w hz1 hw1 j 0 0 ρ hρ hzt hwt
  rw [add_zero] at h2
  exact ⟨fun j' i => norm_le_of_hasSum_ultrametric₂ (L.mu z w j' i) zero_le_one fun k => norm_mul_le_of_le_one_of_le₄ (hz1 j' k) (hw1 j' _),
    fun i hi => h1 i (by omega), h2⟩

theorem coeff_sub_const_small_tail_constant_term (z : K) (s : S) (hs : ‖s‖ ≤ 1) (hz1 : ∀ j i, ‖L.co z j i‖ ≤ 1) (j : Fin (r + 1)) (ρ : ℝ)
    (hzt : ∀ i < 0, ‖L.co z j i‖ ≤ ρ) :
    (∀ j i, ‖L.co (z - L.c s) j i‖ ≤ 1) ∧ (∀ i < 0, ‖L.co (z - L.c s) j i‖ ≤ ρ) ∧
      L.co (z - L.c s) j 0 = L.co z j 0 - s := by
  have := L.ul.1
  have hc : ∀ j i, L.co (z - L.c s) j i = L.co z j i - if i = 0 then s else 0 := by
    intro j i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, L.cs]
  refine ⟨fun j i => ?_, fun i hi => ?_, by rw [hc, if_pos rfl]⟩
  · rw [hc]
    split_ifs
    · exact ultrametric_norm_sub_le_of_le₈ (hz1 j i) hs
    · rw [sub_zero]; exact hz1 j i
  · rw [hc, if_neg (by omega), sub_zero]
    exact hzt i hi
end K

theorem constant_terms_on_curve_mod_maximal_ideal {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedField S] [NormedCommRing K] {D : PolarGapData r O}
    (C : PolarGapLaurentChart D S K) {la : S} {x y : K} {e : Fin (r + 1) → ℕ} {ρ₀ : ℝ} (H : ChordMapHypotheses C la x y e ρ₀)
    (j : Fin (r + 1)) (hj : e j = 0) :
    ‖C.co x j 0‖ ≤ 1 ∧ ‖C.co y j 0‖ ≤ 1 ∧
      ‖C.co y j 0 ^ 2 - C.co x j 0 * (C.co x j 0 - 1) * (C.co x j 0 - la)‖ < 1 := by
  obtain ⟨-, h0, h1, -, hla, -, -, -, hx1, hy1, hcur, htx, hty, -⟩ := H
  have := C.toLr.ul.1
  have hxc : ∀ j i, ‖C.co x j i‖ ≤ 1 := fun j i => (C.nr x 1 zero_le_one).1 hx1 j i
  have hyc : ∀ j i, ‖C.co y j i‖ ≤ 1 := fun j i => (C.nr y 1 zero_le_one).1 hy1 j i
  have hxt : ∀ i < 0, ‖C.co x j i‖ ≤ ρ₀ := fun i hi => htx j i (by rw [hj]; push_cast; omega)
  have hyt : ∀ i < 0, ‖C.co y j i‖ ≤ ρ₀ := fun i hi => hty j i (by rw [hj]; push_cast; omega)
  obtain ⟨a1, a2, a3⟩ := coeff_sub_const_small_tail_constant_term C.toLr x 1 norm_one.le hxc j ρ₀ hxt
  obtain ⟨b1, b2, b3⟩ := coeff_sub_const_small_tail_constant_term C.toLr x la hla.le hxc j ρ₀ hxt
  obtain ⟨c1, c2, c3⟩ := coeff_mul_small_tail_constant_term C.toLr x (x - C.c 1) j ρ₀ h0 hxc a1 hxt a2
  obtain ⟨-, -, d3⟩ := coeff_mul_small_tail_constant_term C.toLr (x * (x - C.c 1)) (x - C.c la) j ρ₀ h0 c1 b1 c2 b2
  obtain ⟨-, -, e3⟩ := coeff_mul_small_tail_constant_term C.toLr y y j ρ₀ h0 hyc hyc hyt hyt
  have hcur' : y * y = x * (x - C.c 1) * (x - C.c la) := by rw [map_one, ← sq]; exact hcur
  rw [hcur'] at e3
  rw [a3] at c3
  rw [b3] at d3
  have hXla : ‖C.co x j 0 - la‖ ≤ 1 := ultrametric_norm_sub_le_of_le₈ (hxc j 0) hla.le
  refine ⟨hxc j 0, hyc j 0, lt_of_le_of_lt ?_ h1⟩
  have eq : C.co y j 0 ^ 2 - C.co x j 0 * (C.co x j 0 - 1) * (C.co x j 0 - la) =
      -(C.co (x * (x - C.c 1) * (x - C.c la)) j 0 - C.co y j 0 * C.co y j 0) +
      (C.co (x * (x - C.c 1) * (x - C.c la)) j 0 - C.co (x * (x - C.c 1)) j 0 * (C.co x j 0 - la)) +
      (C.co (x * (x - C.c 1)) j 0 - C.co x j 0 * (C.co x j 0 - 1)) * (C.co x j 0 - la) := by ring
  rw [eq]
  refine ultrametric_norm_add_le_of_le₁₁ (ultrametric_norm_add_le_of_le₁₁ (by rw [norm_neg]; exact e3) d3) ?_
  rw [mul_comm]
  exact norm_mul_le_of_le_one_of_le₄ hXla c3

end PadicSections.G.LocalCurveModels
