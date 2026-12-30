import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteInertiaImage.InertiaGroups

namespace PadicSections
namespace G
open Polynomial

variable {F : Type} [Field F]

theorem exists_valuationSubring_ne_top_over_point (c : F) : ∃ w : ValuationSubring (HE.Cl (RatFunc F)), w ≠ ⊤ ∧
    w.valuation (HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) c) < 1 := by
  classical
  set I : Ideal F[X] := Ideal.span {X - C c}
  have hI : I.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero c)).2 (prime_X_sub_C c)
  set R := Localization.AtPrime I
  have hsub : I.primeCompl ≤ nonZeroDivisors F[X] := by
    intro x hx
    refine mem_nonZeroDivisors_of_ne_zero ?_
    rintro rfl; exact hx I.zero_mem
  let f0 : R →+* RatFunc F := IsLocalization.map (M := I.primeCompl) (T := nonZeroDivisors F[X])
    (RatFunc F) (RingHom.id F[X]) hsub
  let f : R →+* HE.Cl (RatFunc F) := (algebraMap (RatFunc F) (HE.Cl (RatFunc F))).comp f0
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  set x : R := algebraMap F[X] R (X - C c)
  have hm : ∀ q : F[X], f x = f x → f0 (algebraMap F[X] R q) = algebraMap F[X] (RatFunc F) q :=
    fun q _ => IsLocalization.map_eq hsub q
  have hfx' : f x = algebraMap (RatFunc F) (HE.Cl (RatFunc F)) (algebraMap F[X] (RatFunc F) (X - C c)) := by
    simp only [f, RingHom.comp_apply, x]; rw [hm _ rfl]
  have hx : f x = HE.ratFuncVariableInClosure (F := F) - algebraMap F (HE.Cl (RatFunc F)) c := by
    rw [hfx', map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_sub, HE.ratFuncVariableInClosure,
      IsScalarTower.algebraMap_apply F (RatFunc F) (HE.Cl (RatFunc F)), RatFunc.algebraMap_eq_C]
  have hxnu : ¬ IsUnit x := by
    intro hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff R I (X - C c)).1 hu (Ideal.subset_span rfl)
  have hfx : ¬ IsUnit (f.codRestrict A.toSubring hA x) := fun h => hxnu (isUnit_of_map_unit _ _ h)
  have hne : f x ≠ 0 := by
    rw [hfx', _root_.map_ne_zero]
    intro h
    exact X_sub_C_ne_zero c ((IsFractionRing.injective F[X] (RatFunc F)) (h.trans (map_zero _).symm))
  refine ⟨A, ?_, ?_⟩
  · rintro rfl
    apply hfx
    refine IsUnit.of_mul_eq_one (b := ⟨(f x)⁻¹, trivial⟩) ?_
    apply Subtype.ext
    show f x * (f x)⁻¹ = 1
    exact mul_inv_cancel₀ hne
  · rw [← hx, valuation_lt_one_iff_mem_and_inv_notMem₆]
    refine ⟨hA x, fun _ hinv => hfx ?_⟩
    refine IsUnit.of_mul_eq_one (b := ⟨(f x)⁻¹, hinv⟩) ?_
    apply Subtype.ext
    show f x * (f x)⁻¹ = 1
    exact mul_inv_cancel₀ hne

end G
end PadicSections
