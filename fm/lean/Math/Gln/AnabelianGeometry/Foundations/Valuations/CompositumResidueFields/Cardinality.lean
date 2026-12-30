import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.Defs
import Gln.AnabelianGeometry.Foundations.Valuations.CompositumResidueFields.ResidueFieldCard

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

theorem residueFieldCardOfPowFixed_proof : ResidueFieldCardOfPowFixed := by
  intro M k3 _ _ _ _ v hk hu
  exact card_residueField_eq_card_of_pow_fixed M k3 v hk hu

end KummerReductionSourceData
end G
end PadicSections
