import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.GaloisAction

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

section
variable (F : Type) [Field F] [Fintype F] [CharP F 2] (hF : Fintype.card F = 64) (c d : F)
  [Fact (Irreducible (artinSchreierPolyRatFunc (RatFuncClosure F) 2 (kloostermanRatFunc (kloostermanGenericParam F c d))))]

include hF

theorem scaling_fixes_kloostermanRatFunc (u : Fˣ) :
    ratFuncScaleX (algebraMap F (RatFuncClosure F) ((u : F) ^ 3)) (algebraMap_unit_cube_ne_zero F u) (kloostermanRatFunc (kloostermanGenericParam F c d)) =
      kloostermanRatFunc (kloostermanGenericParam F c d) :=
  kloostermanRatFunc_th _ _ _ (algebraMap_unit_cube_pow_twentyOne F hF u)

def kloostermanDeckHom (h : ShiftScaleGroup 2 F) : kloostermanGenericField F c d →+* kloostermanGenericField F c d :=
  artinSchreierScaleShiftHom (p := 2) (algebraMap F (RatFuncClosure F) ((h.2 : F) ^ 3)) (algebraMap_unit_cube_ne_zero F h.2) (scaling_fixes_kloostermanRatFunc F hF c d h.2)
    (Multiplicative.toAdd h.1).val

theorem kloostermanDeckHom_mul (h₁ h₂ : ShiftScaleGroup 2 F) :
    kloostermanDeckHom F hF c d (h₁ * h₂) = (kloostermanDeckHom F hF c d h₁).comp (kloostermanDeckHom F hF c d h₂) := by
  have e : algebraMap F (RatFuncClosure F) (((h₁ * h₂).2 : F) ^ 3) =
      algebraMap F (RatFuncClosure F) ((h₁.2 : F) ^ 3) * algebraMap F (RatFuncClosure F) ((h₂.2 : F) ^ 3) := by
    rw [← map_mul, ← mul_pow]; rfl
  have := charP_artinSchreier_adjoinRoot (K := RatFuncClosure F) (p := 2) (f := kloostermanRatFunc (kloostermanGenericParam F c d))
  unfold kloostermanDeckHom
  rw [artinSchreierScaleShiftHom_eq _ _ e _ (mul_ne_zero (algebraMap_unit_cube_ne_zero F h₁.2) (algebraMap_unit_cube_ne_zero F h₂.2)) _
    (kloostermanRatFunc_th _ _ _ (by rw [mul_pow, algebraMap_unit_cube_pow_twentyOne F hF h₁.2, algebraMap_unit_cube_pow_twentyOne F hF h₂.2, one_mul])) _ _ rfl]
  refine artinSchreierScaleShiftHom_mul _ _ _ _ _ _ _ _ _ _ _ ?_
  rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.natCast_val]
  exact ZMod.cast_add (dvd_refl 2) _ _

theorem kloostermanDeckHom_one : kloostermanDeckHom F hF c d 1 = RingHom.id _ := by
  have e : algebraMap F (RatFuncClosure F) (((1 : ShiftScaleGroup 2 F).2 : F) ^ 3) = 1 := by
    rw [← map_one (algebraMap F (RatFuncClosure F))]; simp
  have en : (Multiplicative.toAdd (1 : ShiftScaleGroup 2 F).1).val = 0 := ZMod.val_zero
  unfold kloostermanDeckHom
  rw [artinSchreierScaleShiftHom_eq _ 1 e _ one_ne_zero _ (kloostermanRatFunc_th _ _ _ (one_pow _)) _ 0 en]
  exact artinSchreierScaleShiftHom_one _ _

def kloostermanDeckAction : ShiftScaleGroup 2 F →* (kloostermanGenericField F c d ≃ₐ[RatFuncClosure F] kloostermanGenericField F c d) where
  toFun h := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom (kloostermanDeckHom F hF c d h)
      (kloostermanDeckHom F hF c d h⁻¹)
      (by rw [← kloostermanDeckHom_mul, mul_inv_cancel, kloostermanDeckHom_one])
      (by rw [← kloostermanDeckHom_mul, inv_mul_cancel, kloostermanDeckHom_one]))
    (fun x => artinSchreierScaleShiftHom_C (p := 2) _ (algebraMap_unit_cube_ne_zero F h.2) (scaling_fixes_kloostermanRatFunc F hF c d h.2) _ x)
  map_one' := AlgEquiv.ext fun x => by
    show kloostermanDeckHom F hF c d 1 x = x
    rw [kloostermanDeckHom_one]; rfl
  map_mul' h₁ h₂ := AlgEquiv.ext fun x => by
    show kloostermanDeckHom F hF c d (h₁ * h₂) x = kloostermanDeckHom F hF c d h₁ (kloostermanDeckHom F hF c d h₂ x)
    rw [kloostermanDeckHom_mul]; rfl

end

end G
end PadicSections
