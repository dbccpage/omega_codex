import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
import Gln.ArtinConjecture.GaloisFields.Statements.AdelicMeasures.Unimodularity
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Mo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

def inverseRootsAt {k : Type} [Field k] [NumberField k] {r : ℕ} (x : Dat k) (v : RamanujanSelberg.Pl k) (i : Fin r) : ℂ :=
  if h : ∃ t : Fin r → ℂ, (∀ i, t i ≠ 0) ∧ ∀ m, x v m = ∑ i, t i ^ m then (h.choose i)⁻¹ else 1

def GoodFunctionsSubspace : Prop := ForallCMFieldData fun k _ _ _ r Z => IsSmoothAutomorphicModerateGrowth (0 : RamanujanSelberg.G k r → ℂ) ∧
  (∀ φ ψ : RamanujanSelberg.G k r → ℂ, IsSmoothAutomorphicModerateGrowth φ → IsSmoothAutomorphicModerateGrowth ψ → IsSmoothAutomorphicModerateGrowth (φ + ψ)) ∧ ∀ (c : ℂ) (φ : RamanujanSelberg.G k r → ℂ), IsSmoothAutomorphicModerateGrowth φ → IsSmoothAutomorphicModerateGrowth (c • φ)
def GoodUnderRightTranslation : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (φ : RamanujanSelberg.G k r → ℂ) (g : RamanujanSelberg.G k r), IsSmoothAutomorphicModerateGrowth φ → IsSmoothAutomorphicModerateGrowth (fun a => φ (a * g))
def GoodUnderDerivatives : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (φ : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)), IsSmoothAutomorphicModerateGrowth φ → IsSmoothAutomorphicModerateGrowth (der l φ)
def DerivativesLinearOnGood : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (l : List (LieAlgebraBasisIndex k r)) (φ ψ : RamanujanSelberg.G k r → ℂ) (c : ℂ), IsSmoothAutomorphicModerateGrowth φ → IsSmoothAutomorphicModerateGrowth ψ →
  der l (φ + ψ) = der l φ + der l ψ ∧ der l (c • φ) = c • der l φ
def GoodUnderConvolution : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (φ β : RamanujanSelberg.G k r → ℂ),
  IsSmoothAutomorphicModerateGrowth φ → IsHeckeEigenfunctionAt Sg x φ → IsAdelicTestFunction₂ Sg β → IsSmoothAutomorphicModerateGrowth (Z.R β φ)
def EigenfunctionUnderConvolution : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (φ β : RamanujanSelberg.G k r → ℂ),
  IsSmoothAutomorphicModerateGrowth φ → IsHeckeEigenfunctionAt Sg x φ → IsAdelicTestFunction₂ Sg β → IsHeckeEigenfunctionAt Sg x (Z.R β φ)
def EigenfunctionUnderDerivatives : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (φ : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)),
  IsSmoothAutomorphicModerateGrowth φ → IsHeckeEigenfunctionAt Sg x φ → IsHeckeEigenfunctionAt Sg x (der l φ)
def DerivativesAndRightTranslation : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ g : RamanujanSelberg.G k r, ∃ b c : RamanujanSelberg.G k r, g = c * b ∧
  (∀ (φ : RamanujanSelberg.G k r → ℂ) (l : List (LieAlgebraBasisIndex k r)), der l (fun a => φ (a * g)) = fun a => der l (fun a' => φ (a' * b)) (a * c)) ∧
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k) (φ : RamanujanSelberg.G k r → ℂ), IsHeckeEigenfunctionAt Sg x φ → IsHeckeEigenfunctionAt Sg x (fun a => φ (a * b))
def SmoothOfGoodTransport : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (φ : RamanujanSelberg.G k r → ℂ), RamanujanSelberg.IsAdelicModelComparison e → IsSmoothAutomorphicModerateGrowth φ →
  UnitaryConverseTheorem.A.Sm (fun g => φ (e.symm (LocalHarmonicAnalysis.FlathNumberField.tG g)))
def RationalInvarianceTransport : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (φ : RamanujanSelberg.G k r → ℂ), RamanujanSelberg.IsAdelicModelComparison e →
  (∀ (a : RationalGeneralLinear k r) g, φ (a.1 * g) = φ g) → ∀ γ a, φ (e.symm (AutomorphicRepresentationsGL.rationalToAdelicGL₄ k _ γ * a)) = φ (e.symm a)
def EigenfunctionTransportInverseRoots : Prop := ForallCMFieldData fun k _ _ _ r Z => ∀ (e : RamanujanSelberg.G k r ≃ₜ* UnitaryConverseTheorem.GLAdeles k r) (Sg : Finset (RamanujanSelberg.Pl k)) (x : Dat k)
  (φ : RamanujanSelberg.G k r → ℂ), RamanujanSelberg.IsAdelicModelComparison e → IsHeckeEigenfunctionAt Sg x φ → EigU Sg (inverseRootsAt x) (fun g => φ (e.symm g))

def GoodUnderRightTranslationClaim : Prop := GoodUnderRightTranslation
def SmoothOfGoodTransportClaim : Prop := SmoothOfGoodTransport
def GoodUnderConvolutionOfUnimodular : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → GoodUnderRightTranslation → GoodUnderConvolution
def EigenfunctionTransportClaim : Prop := EigenfunctionTransportInverseRoots
def J : Prop := GoodUnderRightTranslation → SmoothOfGoodTransport → GoodUnderConvolution → EigenfunctionTransportInverseRoots → ArtinGalois.BaseChangeLemmaOfInputs.CModOf
end ArtinGalois.AutomorphicHeckeAnalysis.Mo
