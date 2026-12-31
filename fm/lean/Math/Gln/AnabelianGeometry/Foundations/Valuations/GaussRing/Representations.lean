import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.GaussRing.PrimitiveMultiple

noncomputable section

namespace PadicSections
namespace G
namespace GaussRingResidueMap

open Polynomial

variable {F : Type} [Field F] (u : ValuationSubring F)

abbrev phi : Polynomial u →+* Polynomial (IsLocalRing.ResidueField u) :=
  Polynomial.mapRingHom (IsLocalRing.residue u)

abbrev iA : Polynomial u →+* RatFunc F :=
  (algebraMap (Polynomial F) (RatFunc F)).comp (Polynomial.mapRingHom u.subtype)

def Rep (x : RatFunc F) (f g : Polynomial u) : Prop := phi u g ≠ 0 ∧ x * iA u g = iA u f

theorem gaussRing_iA_injective : Function.Injective (iA u) :=
  (RatFunc.algebraMap_injective F).comp (Polynomial.map_injective _ Subtype.val_injective)

theorem ne_zero_of_phi {g : Polynomial u} (h : phi u g ≠ 0) : iA u g ≠ 0 := by
  intro h0
  apply h
  rw [show g = 0 from gaussRing_iA_injective u (by rw [h0, map_zero]), map_zero]

theorem cross {x : RatFunc F} {f g f' g' : Polynomial u} (h : Rep u x f g) (h' : Rep u x f' g') :
    f * g' = f' * g := by
  apply gaussRing_iA_injective u
  rw [map_mul, map_mul, ← h.2, ← h'.2]; ring

theorem rep_mul {x y : RatFunc F} {f g f' g' : Polynomial u} (h : Rep u x f g) (h' : Rep u y f' g') :
    Rep u (x * y) (f * f') (g * g') := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero h.1 h'.1, ?_⟩
  rw [map_mul, map_mul, ← h.2, ← h'.2]; ring

theorem rep_add {x y : RatFunc F} {f g f' g' : Polynomial u} (h : Rep u x f g) (h' : Rep u y f' g') :
    Rep u (x + y) (f * g' + f' * g) (g * g') := by
  refine ⟨by rw [map_mul]; exact mul_ne_zero h.1 h'.1, ?_⟩
  rw [map_mul, map_add, map_mul, map_mul, ← h.2, ← h'.2]; ring

theorem rep_neg {x : RatFunc F} {f g : Polynomial u} (h : Rep u x f g) : Rep u (-x) (-f) g := by
  refine ⟨h.1, ?_⟩
  rw [map_neg, ← h.2]; ring

theorem rep_of (f : Polynomial u) : Rep u (iA u f) f 1 := ⟨by simp, by simp⟩

end GaussRingResidueMap
end G
end PadicSections
