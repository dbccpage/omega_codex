import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.CuspidalCohomology
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker Matrix.Norms.Operator
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open AutomorphicRepresentationsGL (Cusp)
open LocalHarmonicAnalysis SimpleTraceFormula UnitaryBaseChange
open LocallySymmetricDeRham (ParabolicData Cusps latticeImage OpenLev IsIsotypicVector pullLev)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL IsLev)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGalois.ArchimedeanStandardDatum
open AutomorphicCohomology (tN pulledBackGeneralLinearLevel Form dExt dCod SqI formSmoothing IsOrthogonalToCuspForms heckeActionForm Calc SmoothingProperties)
attribute [local instance] ArtinGalois.ArchimedeanStandardDatum.loI
def WignerLemmaHarmonicForms : Prop := LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForallGeneralLinearData fun E _ _ n _ _ l u => ∀ L ψ, OpenLev L → Form u.w u.Γ L ψ → dExt u.w ψ = 0 →
  dCod u.w ψ = 0 → SqI u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL₂ E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) → ∀ p τ,
  TwistedTraceFormula.S.HasGelfandEigenvalues (fun x => ψ (u.d.g.e x) p) τ (Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2)
def NoncuspidalHarmonicEigenformStatement : Prop := TwistedTraceFormula.S.EigToDat' → TwistedTraceFormula.S.DataComp' → WignerLemmaHarmonicForms → LocallySymmetricDeRham.EulerPoincareProperties → Calc → SmoothingProperties → ForallGeneralLinearData fun E _ _ n _ _ l u =>
  ∀ (L : Level ℂ (GLa E (n + 1))) S ψ (c : Pl E → ℕ → ℂ), ArtinGalois.RCt.IsLevelOutsideGL L S → Form u.w u.Γ (pulledBackGeneralLinearLevel L) ψ → dExt u.w ψ = 0 →
  dCod u.w ψ = 0 → SqI u.d.g ψ → IsOrthogonalToCuspForms u.d.g ψ → (∃ Φ, EulerPoincareKernel (SymmetricSpaceGL₂ E n) u.d.g.μG Φ ∧ formSmoothing u.w u.d.g.μG Φ ψ = ψ) → ψ ≠ 0 →
  (∀ v ∉ S, ∀ k ∈ Finset.Icc 1 (n + 1), heckeActionForm (tN v k) ψ = c v k • ψ) →
  ArtinGalois.RCt.IsIsobaricSystem (n + 1) 2 S fun v k => c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2)
end ArtinGalois.ArchimedeanStandardDatum
