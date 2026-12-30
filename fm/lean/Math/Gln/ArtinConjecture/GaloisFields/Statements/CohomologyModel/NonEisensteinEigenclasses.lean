import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyModel.EigenclassPairing
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct Matrix Kronecker Matrix.Norms.Operator
noncomputable section
namespace ArtinGalois.HarmonicCochainModel
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.HarmonicCochainModel
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open scoped ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def NonEisM : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A),
  ¬ ArtinGalois.RCt.IsIsobaricSystem (M.n + 1) 2 M.S0 (AutomorphicCohomology.heckeEigensystemOfHom (thA D M.S0 (M.n + 1) A))
def CptEigRep : Prop := NonEisM → CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ)
  (cl : Frm' M → AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i), AutomorphicCohomology.ClMap M.u.w M.u.Γ M.a' i cl →
  ∀ x : AutomorphicCohomology.latticeCoefficientCohomology M.u.w M.u.Γ M.a' i, (∀ p, M.x p • x = 0) → ∃ c, CpF M i c ∧ cl c = x ∧
    ∀ t, ∃ b, AutomorphicCohomology.Form M.u.w M.u.Γ (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) b ∧ AutomorphicCohomology.HasCompactSupportModLattice M.u.Γ b ∧
      AutomorphicCohomology.heckeActionForm (M.a'.op t) c - thA D M.S0 (M.n + 1) A t • c = AutomorphicCohomology.dExt M.u.w b
def HeckeEigenHarmonicCochainMem : Prop := CuspidalCohomologyHypothesesFlath → ∀ {B : Base} (D : Datum B) Uw S A (M : CohomologyModelData D Uw S A) (i : ℕ) (y : M.u.M.Y),
  LocallySymmetricDeRham.IsIsotypicVector (AutomorphicCohomology.pulledBackGeneralLinearLevel M.L) M.u.M y → (∀ p, p.1.card ≠ i → M.u.i y p = 0) →
  (∀ t, M.u.M.π.asAlgebraHom (M.a'.op t) y = thA D M.S0 (M.n + 1) A t • y) → y ∈ X3 M i
def EigenclassHarmonicOfParts : Prop := NonEisM → CptEigRep → HeckeEigenHarmonicCochainMem → EigenclassIsHarmonic₂
end ArtinGalois.HarmonicCochainModel
