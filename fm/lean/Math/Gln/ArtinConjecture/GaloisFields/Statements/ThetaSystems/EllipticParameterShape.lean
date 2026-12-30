import Gln.ArtinConjecture.GaloisFields.Statements.ConverseTheorem.LowerBound
import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
namespace ArtinGalois.BaseChangeLemmaOfInputs
def EllPar : Prop := ∀ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r → ∀ (x : LocalCorrespondence.LF) (n e : ℕ) (σ : LocalCorrespondence.Irr x n), n.Prime → Odd n → 2 ≤ e → ArtinGalois.EllipticPrimeRank.Ell e σ →
  (r x n σ).Irr ∧ σ.SC ∧ (∃ z : ℂ, (x.q : ℂ) ^ z ≠ 1 ∧ (r x n σ).tr * LocalCorrespondence.LF.nrm z = (r x n σ).tr) ∧ ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε (r x n σ) = n * e ∧
  ∀ (χ : LocalCorrespondence.WD x 1) (T : LocalCorrespondence.WD x (n * 1)), ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε χ ≤ e → (r x n σ).IsTensorProductWD χ T → ArtinGalois.AutomorphicAnalyticInputs.weilDeligneArtinConductor ε T = n * e
def IrreducibleTensorLFactor : Prop := ∀ (x : LocalCorrespondence.LF) (n m : ℕ) (V : LocalCorrespondence.WD x n) (V' : LocalCorrespondence.WD x m) (U : LocalCorrespondence.WD x (n * m)), m < n → V.Irr → V.IsTensorProductWD V' U →
  ∀ Φ s, LocalCorrespondence.LF.deg Φ = -1 → U.WeilDeligneLFactorInv Φ s = 1
def SphericalCuspFormTranslate : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (h : RamanujanSelberg.G F n), ArtinGalois.Aut.Sph φ → RamanujanSelberg.IsCuspForm φ →
  (fun g => φ (g * h)) ∈ ArtinGalois.Aut.SatakeSpan φ
def MEllPar : Prop := LocalCorrespondence.LLC → WeilDeligneDictionary.Conductors → IsArtinConductorExponent → ArtinGalois.DeligneLocalConstants.Loc → ArtinGalois.EllipticWhittakerLocal.EllipticParameterPrimeRank → EllPar
def IrreducibleTensorLFactorClaim : Prop := IrreducibleTensorLFactor
def SphericalCuspFormTranslateClaim : Prop := SphericalCuspFormTranslate
def TowerFunEqOfEllipticParameter : Prop := EllPar → IrreducibleTensorLFactor → SphericalCuspFormTranslate → IsArtinConductorExponent → FunEqOfLocalSpan
def MWt : Prop := EllPar → IrreducibleTensorLFactor → SphericalCuspFormTranslate → IsArtinConductorExponent → JWt
def MFamCount : Prop := EllPar → SphericalCuspFormTranslate → IsArtinConductorExponent → JFamCount
def MShape : Prop := EllPar → SphericalCuspFormTranslate → JShape
end ArtinGalois.BaseChangeLemmaOfInputs
