import Mathlib
import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.TopN
open DworkFamily.St ArtinGalois.Aut ArtinGalois.Top
open LocalCorrespondence (lf)
def LocExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F),
  RamanujanSelberg.IsCuspForm φ → Sph φ → ∃ σ, Loc v φ σ
def SatRec : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F)
  (a : Multiset ℂ), RamanujanSelberg.IsCuspForm φ → Sph φ → RamanujanSelberg.Sat v φ a → ∀ a' ε r, LocalCorrespondence.IsLocalLanglandsData a' ε r →
    ∀ V : LocalCorrespondence.WD (lf v) n, HasFiniteLocalParameter r v φ V → V.Unr ∧ ∀ Φ : (lf v).W, LocalCorrespondence.LF.deg Φ = -1 → (V.ρ Φ).charpoly.roots = a
def InfPar : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ), RamanujanSelberg.IsCuspForm φ → Sph φ →
  (∀ (w : InfinitePlace F) (hw : w.IsReal) P, HasRealLocalParameter w hw φ P → ∀ τ : F →+* ℂ, InfinitePlace.mk τ = w →
    RamanujanSelberg.HasInfinitesimalCharacter τ φ (AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex P))) ∧
  ∀ (w : InfinitePlace F) (hw : w.IsComplex) P, HasComplexLocalParameter w hw φ P →
    RamanujanSelberg.HasInfinitesimalCharacter w.embedding φ (AutomorphicRepresentationsGL.pz P) ∧ RamanujanSelberg.HasInfinitesimalCharacter (ComplexEmbedding.conjugate w.embedding) φ (AutomorphicRepresentationsGL.antiholomorphicExponents P)
def LocUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ) (v : RamanujanSelberg.Pl F)
  (σ σ' : LocalCorrespondence.Irr (lf v) n), Loc v φ σ → Loc v φ σ' → σ.Iso σ'
def ParExists : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (φ : RamanujanSelberg.G F n → ℂ), RamanujanSelberg.IsCuspForm φ → Sph φ →
  (∀ (w : InfinitePlace F) (hw : w.IsReal), ∃ P, HasRealLocalParameter w hw φ P) ∧ ∀ (w : InfinitePlace F) (hw : w.IsComplex), ∃ P, HasComplexLocalParameter w hw φ P
def ExactToMain : Prop := LocalCorrespondence.LLC → LocExists → ParExists → SatRec → InfPar → ExactHead → MainHead
end ArtinGalois.TopN
