import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.EulerFactorization
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalIntegrand
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Uw
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def LocExM : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
  (τ : ArtinGalois.PW.Mem Tw i) (w : RamanujanSelberg.Pl k), Tw.N = 2 * n + 1 →
    ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)), IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc w φ σ

def NormalisedSphericalWhittakerExists : Prop := ∀ (k : Fld) [NumberField k] [IsCMField k] (Tw : Tower2 k) (n : ℕ) (i : ArtinGalois.PW.Fam Tw)
  (τ : ArtinGalois.PW.Mem Tw i) (w : RamanujanSelberg.Pl k) (ψ : AddChar (LocalCorrespondence.lf w).K Circle), Tw.N = 2 * n + 1 → w ∉ Tw.S →
    (∀ y : w.adicCompletion k, ‖y‖ ≤ 1 → ψ y = 1) → (∃ y : w.adicCompletion k, ‖y‖ ≤ RamanujanSelberg.q w ∧ ψ y ≠ 1) →
    ∃ W : GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ, W 1 = 1 ∧ (∀ x ∈ RamanujanSelberg.KO w (2 * n + 1), ∀ y, W (y * x) = W y) ∧
      ∀ (φ₀ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) (2 * n + 1)), IsFormOfMember τ φ₀ → ArtinGalois.Aut.Loc w φ₀ σ → W ∈ σ.Wh ψ

def RieszS : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
    ∀ h : (places k).split v, ∃ F : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ,
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ →
        ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ → σ₁.IsDual σ₂ →
          IsSplitRepresentingWhittakerPair g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φs v h) σ₁ σ₂ (F (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w F)

def RieszI : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S,
    ∀ h : ¬ (places k).split v, ∃ W : GL (Fin (2 * n + 1)) ((g.Qi v h).w.adicCompletion k) → ℂ,
      ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ →
        ArtinGalois.Aut.Loc (g.Qi v h).w φ σ → IsInertRepresentingWhittakerVector g v h ((ArtinGalois.AutomorphicHeckeAnalysis.L12.DsW S i 0).Φi v h) σ W

def KirillovWitnessesOfLocalPieces : Prop := LocExM → NormalisedSphericalWhittakerExists → RieszS → RieszI → ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces.DualExY → ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D →
  ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → KirillovWitnessesNormalised
end ArtinGalois.AutomorphicHeckeAnalysis.Uw
