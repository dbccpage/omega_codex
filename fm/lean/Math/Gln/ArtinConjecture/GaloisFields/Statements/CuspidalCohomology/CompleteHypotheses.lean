import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.BottomDegree
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
noncomputable section
namespace ArtinGalois.CuspidalCohomologyInputs
open ArtinGalois.Fam
open AutomorphicCohomology (TS principalLevel₂ IsSph)
def SphEx' : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ) (L : Level ℂ (GLa E N)) (S : Finset (Pl E)),
  ArtinGalois.RCt.IsLevelOutsideGL L S → (∃ a : L.Act (TS S N), IsSph a) ∧ ∃ m : Pl E → ℕ, (∀ v ∉ S, m v = 0) ∧ ArtinGalois.RCt.IsLevelOutsideGL (principalLevel₂ N m) S ∧
    ∃ h : (principalLevel₂ N m).K ≤ L.K, ∀ u : (principalLevel₂ N m).K, L.χ ⟨u, h u.2⟩ = 1
def CuspidalCohomologyHypothesesCM : Prop := CuspidalCohomologyHypotheses ∧ ArtinGalois.RCt.HighestWeightDataExist ∧ ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex ∧ ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex ∧ ArtinGalois.ArchimedeanStandardDatum.WtN ∧ SphEx'
def CuspidalCohomologyOfCMHypotheses : Prop := CuspidalCohomologyHypothesesCM → ∀ {B : Base} (D : Datum B), P2c D ∧ BottomDegreeDescription D
def GaloisSignOfCMHypotheses : Prop := CuspidalCohomologyHypothesesCM → ∀ {B : Base} (D : Datum B), GaloisSignOnCohomology D
end ArtinGalois.CuspidalCohomologyInputs
