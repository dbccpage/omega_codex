import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPoints
import Gln.ArtinConjecture.GaloisFields.Statements.HidaFamilies.EisensteinLocus
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam
def GoodPointEisensteinImplication : Prop := StrongMultiplicityOneHypothesis → ArtinGalois.CuspidalCohomologyInputs.L1b → FormsAreSimplePoints → L7c → FiniteOrderPointLemma
def NonAbelianPointTheoremReduction : Prop := OccurringPointsClosed → SimplePointIdealCorollary → FiniteOrderPointLemma → L7s → NonAbelianFiniteOrderPointTheorem
end ArtinGalois.Fam
