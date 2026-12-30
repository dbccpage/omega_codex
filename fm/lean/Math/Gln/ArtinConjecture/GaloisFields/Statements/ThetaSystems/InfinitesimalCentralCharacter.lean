import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def CenInf : Prop := ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyComplex F] (f : RamanujanSelberg.Form F), ArtinGalois.Aut.Sph f.φ →
  ∀ (w : NumberField.InfinitePlace F) (x : ℂ) (g : RamanujanSelberg.G F f.n),
    f.φ (g * ArtinGalois.AdelicMeasuresSpectralDensities.complexPlaceInclusion₂ w (RamanujanSelberg.blockScalarDiagonal f.n (Units.mk0 (Complex.exp x) (Complex.exp_ne_zero x)))) =
      Complex.exp (x * (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f w.embedding).sum +
        star x * (ArtinGalois.AutomorphicAnalyticInputs.formInfinitesimalCharacter f (NumberField.ComplexEmbedding.conjugate w.embedding)).sum) * f.φ g
def NCenInf : Prop := ArtinGalois.AutomorphicAnalyticInputs.ConductorInfCharCompat → CenInf
def NFamCount2 : Prop := CenInf → MFamCount
def NAs2 : Prop := CenInf → GAs
end ArtinGalois.BaseChangeLemmaOfInputs
