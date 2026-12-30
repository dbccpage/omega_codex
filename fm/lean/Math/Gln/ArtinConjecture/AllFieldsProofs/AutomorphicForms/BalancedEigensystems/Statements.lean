import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.SquareIntegrableDecay.DecayStatements
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.InteriorClassesStatements
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.AnnihilationStatements
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.GradedInduction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.DegreeBound
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology tN principalLevel₂ TS heckeEigensystemOfHom IsSph parabolicRationalPoints)
open AutomorphicCohomology.TwistCharacterVanishing (OperatorCoefficientsRelated)
open ArtinGalois.ArchimedeanStandardDatum (GeneralLinearDatum₂ GiN SymmetricSpaceGL₂ ForallGeneralLinearData loI)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI

def DegCoreB : Prop := ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms → NonCuspidalUnbalanced → ArtinGalois.ArchimedeanStandardDatum.WtN → ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex → GradedCuspRegionAnnihilation → GradedMayerVietorisAnnihilation →
  GradedCoreEigensystem → HarmonicProjectionCohomologous → BalancedIsobaricSumExponent → ForallGeneralLinearData fun E _ _ n _ _ l u =>
  ∀ (L : Level ℂ (GLa E (n + 1))) (S : Finset (Pl E)) (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T)
    (a' : (pulledBackGeneralLinearLevel L).Act T) (θ : T →ₐ[ℂ] ℂ) (s : Pl E → ℕ → T) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ) (k : ℕ) (w : ℝ),
    ArtinGalois.RCt.IsLevelOutsideGL L S → OperatorCoefficientsRelated (-l.ex / 2) a a' → (∀ v ∉ S, ∀ j ∈ Finset.Icc 1 (n + 1), ArtinGalois.RCt.IsSphericalHeckeOperatorGL a v j (s v j)) →
    IsBalancedOfWeight w (n + 1) (fun v j => θ (s v j)) → ArtinGalois.RCt.IsAlgebraicRepresentationGL W →
    (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
    (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < n + 1) → BalancedEigensystemUpperBound E (n + 1) σ) →
    ¬LocalisationVanishes (RingHom.ker θ) (latticeCoefficientCohomology u.w u.Γ a' k) →
    IsPureOfWeight₃ l.a w ∧ k ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1 ∧
      (cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1 ≤ k → ∃ Pi : Cusp E (Fin (n + 1)), Pi.Wt l.a ∧ ArtinGalois.RCt.LocEig a θ Pi)

def TrivialFlagFromProperFlags : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N →
  (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ) → ∀ σ : Finset ℕ, (¬∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ

def TopDegreeFromProperFlags : Prop := ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] [IsTotallyComplex E] (N : ℕ), 0 < N →
  (∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → BalancedEigensystemUpperBound E N σ) → TopAtW E N

def TrivialFlagBalanceOfCore : Prop := DegCoreB → ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms → NonCuspidalUnbalanced → ArtinGalois.ArchimedeanStandardDatum.WtN → ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex → GradedCuspRegionAnnihilation → GradedMayerVietorisAnnihilation → GradedCoreEigensystem → HarmonicProjectionCohomologous →
  BalancedIsobaricSumExponent → TrivialFlagFromProperFlags

def TopWOf : Prop := DegCoreB → ArtinGalois.ArchimedeanStandardDatum.CuspidalityStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.CohomologyStatementTotallyComplex → ArtinGalois.ArchimedeanStandardDatum.WignerLemmaHarmonicForms → NonCuspidalUnbalanced → ArtinGalois.ArchimedeanStandardDatum.WtN → ArtinGalois.ArchimedeanStandardDatum.VectorStatementTotallyComplex → GradedCuspRegionAnnihilation → GradedMayerVietorisAnnihilation → GradedCoreEigensystem → HarmonicProjectionCohomologous →
  BalancedIsobaricSumExponent → TopDegreeFromProperFlags

def BalancedTopOfTrivialFlag : Prop := TrivialFlagFromProperFlags → TopDegreeFromProperFlags → BalancedTopDegree

end ArtinAllFieldsProofs.P3_11
