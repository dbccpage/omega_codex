import Mathlib
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreierCharTwo.Parameter
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.Irreducible
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierCharTwo.ScalingTranslation

noncomputable section

namespace PadicSections
namespace G

open Polynomial PadicSections.B

section
variable (F : Type) [Field F] [Fintype F] [CharP F 2] (c d : F)

abbrev kloostermanGenericParam : RatFuncClosure F := algebraMap F (RatFuncClosure F) c + algebraMap F (RatFuncClosure F) d * HE.ratFuncVariableInClosure (F := F)

abbrev kloostermanGenericField : Type := AdjoinRoot (artinSchreierPolyRatFunc (RatFuncClosure F) 2 (kloostermanRatFunc (kloostermanGenericParam F c d)))

theorem galois_fixes_kloostermanRatFunc (g : HE.GK (RatFunc F)) :
    ratFuncCoeffMap (g : RatFuncClosure F →+* RatFuncClosure F) (kloostermanRatFunc (kloostermanGenericParam F c d)) = kloostermanRatFunc (kloostermanGenericParam F c d) :=
  kloostermanRatFunc_phi _ _ (galois_fixes_affineParam F c d g)

def kloostermanGaloisHom (g : HE.GK (RatFunc F)) : kloostermanGenericField F c d →+* kloostermanGenericField F c d :=
  artinSchreierCoeffHom (p := 2) (g : RatFuncClosure F →+* RatFuncClosure F) (galois_fixes_kloostermanRatFunc F c d g)

theorem kloostermanGaloisHom_mul (g h : HE.GK (RatFunc F)) :
    kloostermanGaloisHom F c d (g * h) = (kloostermanGaloisHom F c d g).comp (kloostermanGaloisHom F c d h) := by
  have e : ((g * h : HE.GK (RatFunc F)) : RatFuncClosure F →+* RatFuncClosure F) =
      (g : RatFuncClosure F →+* RatFuncClosure F).comp (h : RatFuncClosure F →+* RatFuncClosure F) := RingHom.ext fun _ => rfl
  unfold kloostermanGaloisHom
  rw [artinSchreierCoeffHom_eq _ _ e _ (e ▸ galois_fixes_kloostermanRatFunc F c d (g * h)), artinSchreierCoeffHom_comp]

theorem kloostermanGaloisHom_one : kloostermanGaloisHom F c d 1 = RingHom.id _ := by
  have e : ((1 : HE.GK (RatFunc F)) : RatFuncClosure F →+* RatFuncClosure F) = RingHom.id _ := RingHom.ext fun _ => rfl
  unfold kloostermanGaloisHom
  rw [artinSchreierCoeffHom_eq _ _ e _ (e ▸ galois_fixes_kloostermanRatFunc F c d 1), artinSchreierCoeffHom_id]

def kloostermanGaloisAction : HE.GK (RatFunc F) →* RingAut (kloostermanGenericField F c d) where
  toFun g := RingEquiv.ofRingHom (kloostermanGaloisHom F c d g) (kloostermanGaloisHom F c d g⁻¹)
    (by rw [← kloostermanGaloisHom_mul, mul_inv_cancel, kloostermanGaloisHom_one])
    (by rw [← kloostermanGaloisHom_mul, inv_mul_cancel, kloostermanGaloisHom_one])
  map_one' := RingEquiv.ext fun x => by
    show kloostermanGaloisHom F c d 1 x = x
    rw [kloostermanGaloisHom_one]; rfl
  map_mul' g h := RingEquiv.ext fun x => by
    show kloostermanGaloisHom F c d (g * h) x = kloostermanGaloisHom F c d g (kloostermanGaloisHom F c d h x)
    rw [kloostermanGaloisHom_mul]; rfl

end

end G
end PadicSections
