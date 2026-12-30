import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterPullback.Congruences

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def diagonalIdele (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) (c : K)
    (hc : c ≠ 0) (D : B.HDiv ka K) (hD : B.IsDivOf ka K c D) : Ide ka K :=
  ⟨fun _ => Units.mk0 c hc, D.finite_support.subset fun v hv => by
    by_contra h
    simp only [Function.mem_support, not_not] at h
    exact hv (by simp [hD v _ (hpi v), h])⟩

theorem divisor_apply_eq_zero_of_valuation_eq_one₂ (pi : B.HPlace ka K → Kˣ) (hpi : ∀ V, B.IsUnif V (pi V : K)) {c : K}
    {D : B.HDiv ka K} (hD : B.IsDivOf ka K c D) {v : B.HPlace ka K}
    (h : v.1.valuation c = 1) : D v = 0 := by
  rw [hD v _ (hpi v)] at h
  exact eq_zero_of_valuation_uniformizer_zpow_eq_one (hpi v) h

theorem char_mul_char_uniformizer_eq_one {R : Type} [CommMonoid R] (M : Finset (B.HPlace ka K))
    (ch : Ide ka K →* Rˣ) (hH : IsHecke M ch) (pi : B.HPlace ka K → Kˣ)
    (hpi : ∀ V, B.IsUnif V (pi V : K)) (x : Ide ka K)
    (hx : ∀ v : B.HPlace ka K, v.1.valuation ((x : B.HPlace ka K → Kˣ) v : K) = 1)
    (c : K) (hc : c ≠ 0) (D : B.HDiv ka K) (hD : B.IsDivOf ka K c D)
    (hM : ∀ v ∈ M, v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) / c - 1) < 1) :
    ch x * ch (piE pi D) = 1 := by
  set d := diagonalIdele pi hpi c hc D hD
  set u : Ide ka K := x * d⁻¹ * piE pi D with hu
  have hval : ∀ v, ((u : B.HPlace ka K → Kˣ) v : K) =
      ((x : B.HPlace ka K → Kˣ) v : K) * c⁻¹ * (pi v : K) ^ D v := by
    intro v; simp [u, d, diagonalIdele, piE]
  have hd : ch d = 1 := hH.2.1 d ⟨Units.mk0 c hc, fun v => rfl⟩
  have hu1 : ch u = 1 := by
    refine hH.2.2 u ?_ ?_
    · intro v
      have h0 := B.Voc_unif_ne_zero v (hpi v)
      rw [hval, map_mul, map_mul, hx, map_inv₀, map_zpow₀, hD v _ (hpi v), one_mul,
        inv_mul_cancel₀ (zpow_ne_zero _ h0)]
    · intro v hv
      have h1 := valuation_eq_one_of_sub_one_lt (hM v hv)
      have hc1 : v.1.valuation c = 1 := by
        rw [div_eq_mul_inv, map_mul, hx, one_mul, map_inv₀, inv_eq_one] at h1; exact h1
      have hD0 := divisor_apply_eq_zero_of_valuation_eq_one₂ pi hpi hD hc1
      rw [hval, hD0, zpow_zero, mul_one, ← div_eq_mul_inv]
      exact hM v hv
  have e : ch u = ch x * (ch d)⁻¹ * ch (piE pi D) := by
    rw [hu, map_mul, map_mul, map_inv]
  rw [hd, hu1, inv_one, mul_one] at e
  exact e.symm

end FunctionFieldLFunctionRoots
end G
end PadicSections
