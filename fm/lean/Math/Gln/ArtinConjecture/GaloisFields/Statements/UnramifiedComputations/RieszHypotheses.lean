import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.KirillovWitnesses
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def RieszLocalDistributionExistsSplit : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
    v ∉ (W0 T Tw n gc).S → ∀ h : (places k).split v, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
      (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
        ∃ b : ℂ, (g.Qs v h).Bv ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁ σ₂ b

def RieszLocalDistributionExistsInert : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
    ∀ h : ¬ (places k).split v, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)),
      IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
        ∃ b : ℂ, (g.Qi v h).IsInertWhittakerValue (nμ (g.Qi v h) (2 * n)) ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) σ b

def LocIso : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
  (τ : ArtinGalois.PW.Mem Tw i) (w : RamanujanSelberg.Pl k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ σ' : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)),
    IsFormOfMember τ φ → IsFormOfMember τ φ' → ArtinGalois.Aut.Loc w φ σ → ArtinGalois.Aut.Loc w φ' σ' → σ.Iso σ'

def DualUniq : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) (σ τ τ' : LocalCorrespondence.Irr x N), σ.IsDual τ → σ.IsDual τ' → τ.Iso τ'

def ComponentsSupercuspidalUnitary : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ (W0 T Tw n gc).S, ∀ h : (places k).split v, ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (σ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ →
      σ.SC ∧ ∃ ω : (g.Qs v h).x.Kˣ →* ℂˣ, σ.IsCentralCharacter ω ∧ ∀ a, ‖(ω a : ℂ)‖ = 1

def CjS : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (v : (places k).V), (places k).split v →
  (cjE v.1 (conjOf v.1)).isSome

def RieszS2 : Prop := RieszLocalDistributionExistsSplit → LocIso → DualUniq → ComponentsSupercuspidalUnitary → CjS → ArtinGalois.AutomorphicHeckeAnalysis.Uw.RieszS
def RieszI2 : Prop := RieszLocalDistributionExistsInert → LocIso → ArtinGalois.AutomorphicHeckeAnalysis.Uw.RieszI
end ArtinGalois.AutomorphicHeckeAnalysis.RieszLocalDistributionExistence
