import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Assembly.LocalPreliminaries
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.LocalTypes
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fam.Partner
open ArtinGalois.ZZ

open LocalPreliminaries
theorem locWell_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.locWell_type _) := X.D10.LocWellM_holds extra lent linkF link
theorem _root_.ArtinSoluble.L.Fam.Partner.locWell : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.locWell_type _) := @_root_.ArtinSoluble.L.Fam.Partner.locWell_proof

theorem functionalEquationInput_holds_aux : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.globalFunctionalEquation_holds _) := functionalEquationOfExtra_holds extra lent link locWell_proof
theorem _root_.ArtinSoluble.L.Fam.Partner.functionalEquationInput_holds : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.globalFunctionalEquation_holds _) := @_root_.ArtinSoluble.L.Fam.Partner.functionalEquationInput_holds_aux

theorem inductionBaseChangeExact_proof : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.inductionBaseChangeExact_holds _) := X.D10.ExactM_holds extra lent link avLoc
theorem _root_.ArtinSoluble.L.Fam.Partner.inductionBaseChangeExact₂ : type_of% (@_root_.ArtinSoluble.L.Fam.Partner.inductionBaseChangeExact_holds _) := @_root_.ArtinSoluble.L.Fam.Partner.inductionBaseChangeExact_proof

end ArtinSoluble.L.Fam.Partner
