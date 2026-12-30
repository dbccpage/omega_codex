import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.PicardCountsReduction
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Dimensions
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Part03
import Gln.AnabelianGeometry.Foundations.FieldTheory.Ultralimit.Part01

noncomputable section

namespace PadicSections
namespace G
namespace UltralimitFunctionField

variable (U : Ultrafilter ℕ) {k L : ℕ → Type} [∀ i, Field (k i)] [∀ i, Field (L i)]
  [∀ i, Algebra (k i) (L i)]

theorem ultralimitFunFieldAE_holds (g : ℤ) : UltralimitFunFieldAE (k := k) (L := L) U g :=
  ultralimitOfParts_ultralimitFunFieldAE U LimitRiemannRochSpaceAE.a4 (ultralimit_funField_genus_ae U g) (LimitPicardCountAE.aeU5 g) (LimitPicardCountAE.eventualGenusPlaceStatement_holds g)

end UltralimitFunctionField
end G
end PadicSections
