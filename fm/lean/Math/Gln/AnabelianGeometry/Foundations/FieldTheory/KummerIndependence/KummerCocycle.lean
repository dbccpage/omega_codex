import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.TorsionCount
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerIndependence.ThreeLinearFunctions
import Gln.AnabelianGeometry.Foundations.LFunctions.LPolynomialDivisibility.UnitOffPlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RootStatement

noncomputable section

namespace PadicSections
namespace G
namespace SUnitExceptionalSet

open KummerReductionSourceData HE

theorem aut_div_root_pow_eq_one {p : ℕ} {F : Type} [Field F] {c : F} {N : ℕ} (y : MaximalSolvablePrimeToPExtension₂ p c) (f : RatFunc F)
    (hy : (y : Cl (RatFunc F)) ^ N = algebraMap _ _ f) (hy0 : (y : Cl (RatFunc F)) ≠ 0)
    (t : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c) : ((t y : Cl (RatFunc F)) / y) ^ N = 1 := by
  have hyN : y ^ N = algebraMap (RatFunc F) (MaximalSolvablePrimeToPExtension₂ p c) f := Subtype.ext (by simpa using hy)
  have h1 : (t y : Cl (RatFunc F)) ^ N = algebraMap _ _ f := by
    have : ((t y ^ N : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = algebraMap _ _ f := by
      rw [← map_pow, hyN, AlgEquiv.commutes]; rfl
    simpa using this
  rw [div_pow, h1, ← hy, div_self (pow_ne_zero _ hy0)]

theorem kummer_ratio_mul {p : ℕ} {F : Type} [Field F] {c : F} {N : ℕ} (hN : 1 ≤ N)
    (hcop : Nat.Coprime N p) (y : MaximalSolvablePrimeToPExtension₂ p c) (f : RatFunc F)
    (hy : (y : Cl (RatFunc F)) ^ N = algebraMap _ _ f) (hy0 : (y : Cl (RatFunc F)) ≠ 0)
    (s t : MaximalSolvablePrimeToPExtension₂ p c ≃ₐ[RatFunc F] MaximalSolvablePrimeToPExtension₂ p c)
    (hs : ∀ x : MaximalSolvablePrimeToPExtension₂ p c, (x : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p → s x = x) :
    ((s * t) y : Cl (RatFunc F)) / y =
      ((s y : Cl (RatFunc F)) / y) * ((t y : Cl (RatFunc F)) / y) := by
  have hy0' : y ≠ 0 := fun h => hy0 (by simp [h])
  have hρ : ((t y / y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) = (t y : Cl (RatFunc F)) / y := by
    simp
  have hk : (t y / y : MaximalSolvablePrimeToPExtension₂ p c) = t y / y := rfl
  have hmem : ((t y / y : MaximalSolvablePrimeToPExtension₂ p c) : Cl (RatFunc F)) ∈ kSet (K := RatFunc F) p := by
    rw [hρ]; exact mem_kSet_of_pow_eq_one_of_coprime hN hcop (aut_div_root_pow_eq_one y f hy hy0 t)
  have hsρ := hs _ hmem
  have ht : t y = (t y / y) * y := (div_mul_cancel₀ _ hy0').symm
  rw [AlgEquiv.mul_apply, ht, map_mul, hsρ]
  push_cast
  rw [mul_div_assoc, mul_comm]
  congr 1
  rw [div_mul_cancel₀ _ hy0]

end SUnitExceptionalSet
end G
end PadicSections
