import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.NormaliserReduction
import Gln.AnabelianGeometry.Foundations.Valuations.InertiaElements.CentraliserStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldGaloisGroup.InertiaNormaliser

noncomputable section

namespace PadicSections
namespace G

theorem ratFunc_normalizer_property_of (hN : FunctionFieldGaloisInertia) (hR : RatFuncZModIsFunctionField) : RatFuncNormalizerProperty := by
  intro p _ r _ hrp
  have L := hN p (ZMod p) (RatFunc (ZMod p))
  have hE := hR p
  exact ⟨powerConjugateInInertia_of_isFunField₂ L (Fact.out) (inferInstance) (inferInstance) hE r hrp,
    normalizerFixesFixedPlaces_of_isFunField₂ L (Fact.out) (inferInstance) (inferInstance) hE r hrp⟩

theorem inertialPairOfNontrivialImage_of_galoisInertia (hN : FunctionFieldGaloisInertia) (hR : RatFuncZModIsFunctionField) (hL : InertiaLocalStructure) :
    InertialPairOfNontrivialImage :=
  inertialPairOfNontrivialImage_of_normalizer (ratFunc_normalizer_property_of hN hR) hL

end G
end PadicSections
