import Gln.ArtinConjecture.GaloisFields.Statements.Slices.UniformOrderCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.InfinitesimalCentralCharacter
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.ExactToClassical
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.CentralCharacterLocalLaws
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter
variable {k : Fld} [NumberField k] [IsCMField k]
def zInf (z : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.Ad k)ˣ :=
  MulEquiv.prodUnits.symm ((MulEquiv.prodUnits z).1, 1)
def FinCen : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeIntermediate.NearPar → ArtinGalois.PW.MemShape → ArtinGalois.BaseChangeLemmaOfInputs.SpanLoc →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (κ : ℕ) (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw), ∀ t ∈ i.2.1, ∀ f, Tw.Member i.1 t f → ∀ ω, HasCentralCharacter₂ f ω →
    ∀ (z : (RamanujanSelberg.Ad k)ˣ) s, g.InAdelicSymmetricSpace s → S.Φf i 0 (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω (ArtinGalois.AutomorphicHeckeAnalysis.Cen2.zFin z) * S.Φf i 0 s
def ArchCen : Prop := ArtinGalois.AutomorphicAnalyticInputs.Tree → ArtinGalois.BaseChangeLemmaOfInputs.CenInf →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (κ : ℕ) (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ (S : Sys T Tw n gc g κ O) (i : ArtinGalois.PW.Fam Tw), ∀ t ∈ i.2.1, ∀ f, Tw.Member i.1 t f → ∀ ω, HasCentralCharacter₂ f ω →
    ∀ (z : (RamanujanSelberg.Ad k)ˣ) s, g.InAdelicSymmetricSpace s → S.Φa (g.act s (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z)) = ω (zInf z) * S.Φa s
end ArtinGalois.AutomorphicHeckeAnalysis
