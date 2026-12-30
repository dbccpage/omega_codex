import Gln.ArtinConjecture.GaloisFields.Statements.TensorProductTheorem.Pieces
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.PeterssonFiniteVolume
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def PeterssonNormDefiniteOfFinVolume : Prop := ArtinGalois.AutomorphicHeckeAnalysis.Mt.FinVol → ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ), IsVectorOfMember τ φ → peterssonProduct g φ φ = 0 → φ = 0
end ArtinGalois.AutomorphicHeckeAnalysis.PeterssonFiniteVolume
