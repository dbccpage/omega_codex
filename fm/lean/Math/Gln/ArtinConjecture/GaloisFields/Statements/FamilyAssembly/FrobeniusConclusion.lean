import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstComposition
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.FamilyFrobeniusConclusion
open ArtinGalois.Fam

def XFrobF : Prop := ∀ [CanP], Up → AutomorphicInputs → CoefficientRingProperties → WeightRingProperties → FamilyThroughAnchorTheorems ∧ ArtinGalois.Fam.F8_cen.Frob
end ArtinGalois.Fam.FamilyFrobeniusConclusion
