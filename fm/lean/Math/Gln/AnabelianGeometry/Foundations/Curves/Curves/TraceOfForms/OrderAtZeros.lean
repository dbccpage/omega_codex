import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LaurentResidues

namespace PadicSections
namespace V

open B Polynomial

section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_eq_pow_toNat_of_lt_one {V : HPlace k F} {x t : F} (ht : IsUnif V t) (hx0 : x ≠ 0) {d : ℤ}
    (hd : V.1.valuation x = V.1.valuation t ^ d) (hx : V.1.valuation x < 1) :
    V.1.valuation x = V.1.valuation t ^ d.toNat := by
  have hvt1 : V.1.valuation t < 1 := ht.1
  have hvx0 : V.1.valuation x ≠ 0 := by simpa using hx0
  by_cases hpos : 0 ≤ d
  · rw [hd, ← zpow_natCast, Int.toNat_of_nonneg hpos]
  · exfalso
    obtain ⟨m, hm⟩ : ∃ m : ℕ, d = -(m : ℤ) := ⟨(-d).toNat, by omega⟩
    rw [hm] at hd
    have hvt0 : V.1.valuation t ≠ 0 := by
      intro h0; rw [hd, h0, zpow_neg, zpow_natCast, zero_pow (by omega), inv_zero] at hvx0
      exact hvx0 rfl
    have h1 : V.1.valuation x * V.1.valuation t ^ m = 1 := by
      rw [hd, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hvt0)]
    have h2 : V.1.valuation t ^ m ≤ 1 := pow_le_one₀ zero_le hvt1.le
    have := mul_lt_one_of_lt_of_le hx h2
    rw [h1] at this
    exact lt_irrefl _ this

theorem valuation_of_laurentExpansion {V : HPlace k F} {t φ} (hE : IsLaurentExpansionAt (k := k) V t φ) {θ : F} {c e : k}
    {M : ℕ} (hM : 2 ≤ M)
    (hθ : V.1.valuation (θ - algebraMap k F c - t) ≤ V.1.valuation t ^ M) (hce : c ≠ e) :
    V.1.valuation (θ - algebraMap k F e) = 1 := by
  have hv := valuation_sub_const_eq_uniformizer hE hM hθ
  have hvt1 : V.1.valuation t < 1 := hE.1.1
  have h1 : V.1.valuation (algebraMap k F (c - e)) = 1 := CPDeg1_vconst V (sub_ne_zero.2 hce)
  rw [show θ - algebraMap k F e = algebraMap k F (c - e) + (θ - algebraMap k F c) by
    rw [map_sub]; ring]
  rw [Valuation.map_add_eq_of_lt_left _ (by rw [hv, h1]; exact hvt1), h1]

theorem valuation_aeval_prod_mul_inv_eq_one {x θ : F} (Z : Finset (HPlace k F)) (c : HPlace k F → k)
    (hc : ∀ V ∈ Z, ∀ W ∈ Z, c V = c W → V = W) (t : HPlace k F → F)
    (φ : HPlace k F → F →ₐ[k] LaurentSeries k) (hE : ∀ V ∈ Z, IsLaurentExpansionAt V (t V) (φ V))
    {M : ℕ} (hM : 2 ≤ M)
    (hθb : ∀ V ∈ Z, V.1.valuation (θ - algebraMap k F (c V) - t V) ≤ V.1.valuation (t V) ^ M)
    (e : HPlace k F → ℕ) (hxe : ∀ V ∈ Z, V.1.valuation x = V.1.valuation (t V) ^ e V)
    (hx0 : x ≠ 0) (W : HPlace k F) (hW : W ∈ Z) :
    W.1.valuation (aeval θ (∏ V ∈ Z, (X - C (c V)) ^ e V) * x⁻¹) = 1 := by
  rw [map_mul, map_inv₀, map_prod, map_prod, Finset.prod_eq_single W]
  · rw [map_pow, map_pow, map_sub, aeval_X, aeval_C, valuation_sub_const_eq_uniformizer (hE W hW) hM (hθb W hW),
      ← hxe W hW, mul_inv_cancel₀ (by simpa using hx0)]
  · intro V hV hVW
    rw [map_pow, map_pow, map_sub, aeval_X, aeval_C]
    have hne : c W ≠ c V := fun h => hVW (hc V hV W hW h.symm)
    rw [valuation_of_laurentExpansion (hE W hW) hM (hθb W hW) hne, one_pow]
  · intro h; exact absurd hW h

end

end V
end PadicSections
