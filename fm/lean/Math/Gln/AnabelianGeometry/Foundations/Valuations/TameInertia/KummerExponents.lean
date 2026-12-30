import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.Main

noncomputable section

namespace PadicSections
namespace G
namespace TameInertiaKummerExponent

variable {E A : Type} [Field E] [Field A] [Algebra E A]

theorem inert_inv {g : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W) :
    IsInertiaElement g⁻¹ W := by
  have hs : ∀ a, g⁻¹ a ∈ W ↔ a ∈ W := by
    intro a
    rw [← (fixesValuationSubring_iff.mp hg.1) (g⁻¹ a)]
    show g (g.symm a) ∈ W ↔ a ∈ W
    rw [g.apply_symm_apply]
  refine ⟨fixesValuationSubring_iff.mpr hs, fun a ha => ?_⟩
  have hb := hg.2 (g⁻¹ a) ((hs a).2 ha)
  have e : g⁻¹ a - a = -(g (g⁻¹ a) - g⁻¹ a) := by
    have : g (g⁻¹ a) = a := g.apply_symm_apply a
    rw [this]; ring
  rw [e, Valuation.map_neg]
  exact hb

theorem inert_mul {g h : GaloisClosureAutGroup E A} {W : ValuationSubring A} (hg : IsInertiaElement g W)
    (hh : IsInertiaElement h W) : IsInertiaElement (g * h) W :=
  isInertiaElement_mul hg hh

theorem act_mul {x y : GaloisClosureAutGroup E A} {s ζ : A} {a b : ℤ} (hz : x ζ = ζ) (ha : x s = ζ ^ a * s)
    (hb : y s = ζ ^ b * s) (hζ : ζ ≠ 0) : (x * y) s = ζ ^ (a + b) * s := by
  rw [AlgEquiv.mul_apply, hb, map_mul, map_zpow₀, hz, ha, ← mul_assoc, ← zpow_add₀ hζ, add_comm]

theorem act_inv {x : GaloisClosureAutGroup E A} {s ζ : A} {a : ℤ} (hz : x ζ = ζ) (hζ : ζ ≠ 0)
    (ha : x s = ζ ^ a * s) : x⁻¹ s = ζ ^ (-a) * s := by
  apply x.injective
  show x (x.symm s) = _
  rw [x.apply_symm_apply, map_mul, map_zpow₀, hz, ha, ← mul_assoc, ← zpow_add₀ hζ]
  simp

theorem act_pow {x : GaloisClosureAutGroup E A} {s ζ : A} {a : ℤ} (hz : x ζ = ζ) (hζ : ζ ≠ 0)
    (ha : x s = ζ ^ a * s) : ∀ n : ℕ, (x ^ n) s = ζ ^ (a * n) * s
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ', act_mul hz ha (act_pow hz hζ ha n) hζ]
      congr 2; push_cast; ring

theorem exp_of {n : ℕ} (hn : 0 < n) {t : E} (ht : t ≠ 0) {s ζ : A}
    (hs : s ^ n = algebraMap E A t) (hζ : IsPrimitiveRoot ζ n) (x : GaloisClosureAutGroup E A) :
    ∃ a : ℤ, x s = ζ ^ a * s := by
  have ht' : algebraMap E A t ≠ 0 := (map_ne_zero_iff _ (algebraMap E A).injective).mpr ht
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hs
    exact ht' hs.symm
  have hq : (x s * s⁻¹) ^ n = 1 := by
    rw [mul_pow, ← map_pow, hs, AlgEquiv.commutes, inv_pow, hs, mul_inv_cancel₀ ht']
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one hq
  refine ⟨i, ?_⟩
  rw [zpow_natCast, hi, mul_assoc, inv_mul_cancel₀ hs0, mul_one]

theorem conj_act {n : ℕ} (hn : 0 < n) {t : E} (ht : t ≠ 0) {s ζ : A}
    (hs : s ^ n = algebraMap E A t) (hζ : IsPrimitiveRoot ζ n) {g x : GaloisClosureAutGroup E A}
    (hgz : g ζ = ζ) (hxz : x ζ = ζ) {a : ℤ} (hx : x s = ζ ^ a * s) :
    (g * x * g⁻¹) s = ζ ^ a * s := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn.ne'
  obtain ⟨c, hc⟩ := exp_of hn ht hs hζ g
  have h1 := act_inv hgz hζ0 hc
  have h2 := act_mul hxz hx h1 hζ0
  have h3 := act_mul hgz hc h2 hζ0
  rw [mul_assoc, h3]
  congr 2; ring

end TameInertiaKummerExponent
end G
end PadicSections
