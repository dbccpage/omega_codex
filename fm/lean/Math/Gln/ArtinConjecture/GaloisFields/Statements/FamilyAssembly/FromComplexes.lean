import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FromHypotheses
set_option autoImplicit false
namespace ArtinGalois.Fam.FPart
open ArtinSoluble.Main
def NUp : Prop := ∀ [CanP], CanHyp → CanonEx → AutomorphicInputs → ComplexFreeFamilyTheorems → Up
def FamilyTheoremsOfComplexes : Prop := @CanHypTr trueLoci → @CanonEx trueLoci → AutomorphicInputs → F8_cen.N_Units → F8B_hk2.CenParC → All
end ArtinGalois.Fam.FPart
