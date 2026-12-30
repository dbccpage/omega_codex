import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.LocalNorms.FiniteFieldNorm

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem hecke_eq_of_localUnits_congruent {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommMonoid R]
    (M : Finset (B.HPlace ka K)) (ch : Ide ka K →* Rˣ) (hH : IsHecke M ch) (x : B.HPlace ka K)
    (Y Y' : Ide ka K) (hY : IsLocU x Y) (hY' : IsLocU x Y')
    (h : x.1.valuation (((Y' : B.HPlace ka K → Kˣ) x : K) - ((Y : B.HPlace ka K → Kˣ) x : K)) < 1) :
    ch Y' = ch Y := by
  have hcomp : ∀ w, (((Y' * Y⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) w : K) =
      ((Y' : B.HPlace ka K → Kˣ) w : K) * ((Y : B.HPlace ka K → Kˣ) w : K)⁻¹ := by
    intro w
    show ((((Y' : B.HPlace ka K → Kˣ) w * ((Y : B.HPlace ka K → Kˣ) w)⁻¹ : Kˣ)) : K) = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
  have hoff : ∀ w, w ≠ x → (((Y' * Y⁻¹ : Ide ka K) : B.HPlace ka K → Kˣ) w : K) = 1 := by
    intro w hw
    rw [hcomp, hY.1 w hw, hY'.1 w hw]
    simp
  have hb1 := hY.2
  have h1 : ch (Y' * Y⁻¹) = 1 := by
    apply hH.2.2
    · intro w
      by_cases hw : w = x
      · subst hw
        rw [hcomp, map_mul, map_inv₀, hY'.2, hb1, inv_one, one_mul]
      · rw [hoff w hw, map_one]
    · intro w _
      by_cases hw : w = x
      · subst hw
        rw [hcomp]
        have hb0 : ((Y : B.HPlace ka K → Kˣ) w : K) ≠ 0 := Units.ne_zero _
        have e : ((Y' : B.HPlace ka K → Kˣ) w : K) * ((Y : B.HPlace ka K → Kˣ) w : K)⁻¹ - 1 =
            (((Y' : B.HPlace ka K → Kˣ) w : K) - ((Y : B.HPlace ka K → Kˣ) w : K)) *
              ((Y : B.HPlace ka K → Kˣ) w : K)⁻¹ := by
          field_simp
        rw [e, map_mul, map_inv₀, hb1, inv_one, mul_one]
        exact h
      · rw [hoff w hw, sub_self, map_zero]
        exact zero_lt_one
  rw [map_mul, map_inv, mul_inv_eq_one] at h1
  exact h1

end FunctionFieldLFunctionRoots
end G
end PadicSections
