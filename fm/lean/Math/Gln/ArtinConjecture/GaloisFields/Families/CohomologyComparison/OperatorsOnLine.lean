import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.EigenvaluesOnLine
import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HypothesisReductions
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ArtinGalois.Fam
theorem operators_on_line_holds : AuxPlaceOperatorOfHeckeEigenline := fun h1 h2 h3 h4 h5 => ArtinGaloisProofs.SelectedLineOperators.eigenvalues_on_line_of_inputs h1 h2 h3 h4 h5
end ArtinGalois.Fam
