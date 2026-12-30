import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.SpectralDatum
import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.HighestWeightData
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open AutomorphicCohomology (GfN eN KfN pulledBackGeneralLinearLevel cohomologyBottomDegree lz standardParabolic matRep coefficientCohomology latticeCoefficientCohomology)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
attribute [local instance] loI
def GeneralLinearDatumExists₂ : Prop := AllK fun E _ _ => ∀ n, ∃ (_ : LG (GiN E n)) (_ : LG (GfN E n)), ∀ l : ArtinGalois.RCt.WeightWithModels E (n + 1), l.Uni →
  Nonempty (GeneralLinearDatum₂ l)
def CuspidalityStatementTotallyComplex : Prop := AutomorphicCohomology.GraysonHeightProperties → TwistedTraceFormula.C.DegreeInvariance → TwistedTraceFormula.C.DegreeSupermodularNorthcott → AllK fun E _ _ => ∀ n [LG (GiN E n)] [LG (GfN E n)] (d : LatticeDatumChoices₃ E n),
  LocallySymmetricDeRham.MatrixLieAlgebraData (I := (A0 E n).I) (SymmetricSpaceGL₂ E n) → ∃ C F, IsStandardCuspSystem₂ d C F
def CohomologyStatementTotallyComplex : Prop := AutomorphicCohomology.CohIso → AutomorphicCohomology.ZSplit → AutomorphicCohomology.TwChar → ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S,
  ArtinGalois.RCt.IsLevelOutsideGL L S → OpenLev (pulledBackGeneralLinearLevel L) ∧ IsCompact ((pulledBackGeneralLinearLevel L).K : Set (GfN E n)) ∧ (pulledBackGeneralLinearLevel L).K ≤ KfN E n ∧
  ∀ (T : Type) [CommRing T] [Algebra ℂ T] (a : L.Act T), ∃ a' : (pulledBackGeneralLinearLevel L).Act T,
    (∀ t g, (a'.op t).coeff g = (a.op t).coeff (eN E n g) * ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.adelicDet ((1, eN E n g) : AutomorphicRepresentationsGL.GA E _)) ^ (-l.ex / 2) : ℝ) : ℂ)) ∧
    ∀ (σ : Finset ℕ) (Δ : Subgroup (GiN E n × GfN E n)) (W : GLq E (n + 1) →* Matrix l.δ l.δ ℂ),
      (∀ γ, W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ)) →
      (∀ x, x ∈ Δ ↔ x ∈ u.Γ ∧ ∀ i, x.1 i ∈ standardParabolic ℂ (n + 1) σ) → LocallySymmetricDeRham.Disc Δ ∧
      Nonempty (latticeCoefficientCohomology u.w Δ a' 0 ≃ₗ[T] coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) 0) ∧
      ∀ k, Nonempty (latticeCoefficientCohomology u.w Δ a' (k + 1) ≃ₗ[T]
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) (k + 1) ×
        coefficientCohomology a (matRep (W.comp (standardParabolic E _ σ).subtype)) ((rationalToAdelicGL₅ E _).comp (standardParabolic E _ σ).subtype) k)
def WtN : Prop := AutomorphicCohomology.CuspFormPurity → AutomorphicCohomology.TemperedPrincipalSeriesCochains → ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ Zs Pi y, u.d.cor Zs Pi → y ≠ 0 → (∀ p, u.i y p ∈ Zs) →
  (Pi.twAbs (-l.ex / 2)).Wt l.a ∧ ∀ p, u.i y p ≠ 0 → cohomologyBottomDegree E (n + 1) ≤ p.1.card ∧ p.1.card ≤ cohomologyBottomDegree E (n + 1) + lz E (n + 1) + 1
def ArchimedeanStatementTotallyComplex : Prop := AutomorphicCohomology.CuspFormPurity → AutomorphicCohomology.TemperedPrincipalSeriesCochains → ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ Pi : Cusp E (Fin (n + 1)), Pi.Wt l.a →
  ∃ Zs y, u.d.cor Zs (Pi.twAbs (l.ex / 2)) ∧ y ≠ 0 ∧ ∀ p, u.i y p ∈ Zs
def VectorStatementTotallyComplex : Prop := ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ (L : Level ℂ (GLa E (n + 1))) S, ArtinGalois.RCt.IsLevelOutsideGL L S →
  (∀ (X : Type) (t : X → MonoidAlgebra ℂ (GfN E n)) (θ : X → ℂ) y, y ≠ 0 → IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y →
    (∀ x, u.M.π.asAlgebraHom (t x) y = θ x • y) → ∃ Zs Pi y', u.d.cor Zs Pi ∧ y' ≠ 0 ∧ (∀ p, u.i y' p ∈ Zs) ∧
      (∀ p, u.i y' p ≠ 0 → u.i y p ≠ 0) ∧ ∀ w, ∃ z : (Pi.loc w).Y, z ≠ 0 ∧
        (∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g z = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z) ∧ ∀ x r,
          MonoidAlgebra.mapDomain (eN E n) (t x) - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal → (Pi.loc w).π.asAlgebraHom r z = θ x • z) ∧
  ∀ Zs Pi y₀ (z : ∀ w, (Pi.loc w).Y), u.d.cor Zs Pi → y₀ ≠ 0 → (∀ p, u.i y₀ p ∈ Zs) →
    (∀ w, z w ≠ 0 ∧ ∀ g (h : localToAdelicGL w g ∈ L.K), (Pi.loc w).π g (z w) = (L.χ ⟨localToAdelicGL w g, h⟩ : ℂ) • z w) →
    ∃ y, y ≠ 0 ∧ (∀ p, u.i y p ∈ Zs) ∧ IsIsotypicVector (pulledBackGeneralLinearLevel L) u.M y ∧ (∀ k, (∀ p, p.1.card ≠ k → u.i y₀ p = 0) → ∀ p, p.1.card ≠ k → u.i y p = 0) ∧
      ∀ t w r (s : ℂ), MonoidAlgebra.mapDomain (eN E n) t - MonoidAlgebra.mapDomain (localToAdelicGL w) r ∈ L.ideal →
        (Pi.loc w).π.asAlgebraHom r (z w) = s • z w → u.M.π.asAlgebraHom t y = s • y
def ZStep : Prop := ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ Zs Pi y (k : ℕ), u.d.cor Zs Pi → y ≠ 0 → (∀ p, u.i y p ∈ Zs) →
  (∀ p, p.1.card ≠ k → u.i y p = 0) → ∃ y', y' ≠ 0 ∧ (∀ p, u.i y' p ∈ Zs) ∧
    ((∀ p, p.1.card ≠ k + 1 → u.i y' p = 0) ∨ (0 < k ∧ ∀ p, p.1.card ≠ k - 1 → u.i y' p = 0))
def InGt : Prop := ArtinGalois.RCt.HighestWeightDataExist ∧ GeneralLinearDatumExists₂ ∧ CuspidalityStatementTotallyComplex ∧ CohomologyStatementTotallyComplex ∧ WtN ∧ ArchimedeanStatementTotallyComplex ∧ VectorStatementTotallyComplex ∧ ZStep
def CohomologyStatementOfInputs : Prop := InGt → ArtinGalois.RCt.A2i
end ArtinGalois.ArchimedeanStandardDatum
