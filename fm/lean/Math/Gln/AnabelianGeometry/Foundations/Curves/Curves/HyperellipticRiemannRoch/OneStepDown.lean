import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces

noncomputable section

namespace PadicSections
namespace K
namespace RiemannRochStepDown

open RiemannRochSubspace₂

universe u

variable {K F : Type u} [Field K] [Field F] [Algebra K F]

theorem step (V : PadicSections.B.HPlace K F) (hV : V.deg = 1) {t : F} (ht : PadicSections.B.IsUnif V t) (n : ℤ)
    {h h0 : F} (hh : V.1.valuation h ≤ V.1.valuation t ^ n)
    (h0le : V.1.valuation h0 ≤ V.1.valuation t ^ n)
    (h0n : ¬ V.1.valuation h0 ≤ V.1.valuation t ^ (n + 1)) :
    ∃ c : K, V.1.valuation (h - algebraMap K F c * h0) ≤ V.1.valuation t ^ (n + 1) := by
  have hτ0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun e => hτ0 (by rw [e, map_zero])
  have hs0 : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hN0 : V.1.valuation t ^ n ≠ 0 := zpow_ne_zero n hτ0
  have hsv : V.1.valuation (t ^ n) = V.1.valuation t ^ n := map_zpow₀ _ _ _
  have hn1 : V.1.valuation t ^ (n + 1) = V.1.valuation t * V.1.valuation t ^ n := by
    rw [zpow_add_one₀ hτ0, mul_comm]
  set u := h0 * (t ^ n)⁻¹ with hu
  have hh0u : h0 = u * t ^ n := by rw [hu, mul_assoc, inv_mul_cancel₀ hs0, mul_one]
  have hv0 : V.1.valuation h0 = V.1.valuation u * V.1.valuation t ^ n := by
    rw [hh0u, map_mul, hsv]
  have hu1 : V.1.valuation u = 1 := by
    apply le_antisymm
    · have e : V.1.valuation u = V.1.valuation h0 * (V.1.valuation t ^ n)⁻¹ := by
        rw [hv0, mul_assoc, mul_inv_cancel₀ hN0, mul_one]
      rw [e]
      calc V.1.valuation h0 * (V.1.valuation t ^ n)⁻¹
          ≤ V.1.valuation t ^ n * (V.1.valuation t ^ n)⁻¹ := mul_le_mul_left h0le _
        _ = 1 := mul_inv_cancel₀ hN0
    · by_contra hlt
      push Not at hlt
      apply h0n
      rw [hv0, hn1]
      exact mul_le_mul_left (ht.2 u hlt) _
  have hh00 : h0 ≠ 0 := by
    intro e
    apply h0n
    rw [e, map_zero]
    exact zero_le
  set a := h * h0⁻¹ with ha
  have haV : a ∈ V.1 := by
    rw [← V.1.valuation_le_one_iff, ha, map_mul, map_inv₀, hv0, hu1, one_mul]
    calc V.1.valuation h * (V.1.valuation t ^ n)⁻¹
        ≤ V.1.valuation t ^ n * (V.1.valuation t ^ n)⁻¹ := mul_le_mul_left hh _
      _ = 1 := mul_inv_cancel₀ hN0
  obtain ⟨c, hc⟩ := resid V hV a haV
  refine ⟨c, ?_⟩
  have e : h - algebraMap K F c * h0 = ((a - algebraMap K F c) * u) * t ^ n := by
    rw [mul_assoc, ← hh0u, sub_mul, ha, mul_assoc, inv_mul_cancel₀ hh00, mul_one]
  rw [e, map_mul, map_mul, hu1, mul_one, hsv, hn1]
  exact mul_le_mul_left (ht.2 _ hc) _

end RiemannRochStepDown
end K
end PadicSections

end
