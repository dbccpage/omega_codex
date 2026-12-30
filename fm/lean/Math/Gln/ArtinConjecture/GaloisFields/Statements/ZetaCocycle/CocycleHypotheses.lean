import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ValueAtZero
import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.Unfolding
import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
set_option autoImplicit false
namespace ArtinGalois.ZA
def P4C : Prop := ArtinGalois.Z.P4
def CocycleFormHypotheses : Prop := ArtinGalois.Z.DifferentialFormLemmas ∧ ArtinGalois.Z.StY ∧ ArtinGalois.Z.S1 ∧ ArtinGalois.Z.PullbackHasSum
def DualCycleIntegralHypothesis : Prop := ArtinGalois.Z.DualCycleIntegral
def LinearConeReplacementHypothesis : Prop := ArtinGalois.Z.LinearConeReplacement
def GodementJacquetGenericOfLLCChecks : Prop := LocalCorrespondence.LLC → LocalCorrespondence.Checks → ArtinGalois.Z.GodementJacquetGeneric
def S4C : Prop := ArtinGalois.Z.S4N
end ArtinGalois.ZA
