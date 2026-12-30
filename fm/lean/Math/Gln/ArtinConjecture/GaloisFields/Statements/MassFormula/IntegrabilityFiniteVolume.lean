import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.ThetaIntegrability
import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PiB
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def PhiIntB : Prop := ArtinGalois.BaseChangeLemmaOfInputs.In → ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.AutomorphicAnalyticInputs.SatakeG → ArtinGalois.BaseChangeLemmaOfInputs.FamCount →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
    ∀ (S : Sys T Tw n gc g κ O) i, ∫⁻ x in (g.Z (2 * n + 1)).D ∩ determinantSlab₂, ∑' s : g.RationalSymmetricSpaceModCenter (2 * n + 1),
      ‖S.Φ i 0 (g.act s.out.1.1 x)‖ₑ ∂(g.Z (2 * n + 1)).μ < ⊤

def PhiIntJ : Prop := PhiIntB → ArtinGalois.AutomorphicHeckeAnalysis.ThetaSlabIntegrability.PhiInt

def FinVolB : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (g : GlobalChoices k) (N : ℕ), (g.Z N).μ ((g.Z N).D ∩ determinantSlab₂) < ⊤

def PeterssonNormDefinite : Prop := FinVolB → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0
end ArtinGalois.AutomorphicHeckeAnalysis.PiB
