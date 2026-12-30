import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.NormalizedMassChain
import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalZetaIntegral
import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegrals.FoldingSteps
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces

def zInt {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (L : ℕ) (s : ℝ) (W W₁ : x.G (m + 1) → ℂ) (g : x.G (m + 1)) : ℂ :=
  W g * conj (W₁ g) *
    (if ∀ j, g.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j ∈
      ArtinGaloisProofs.SplitInversionFormula.Ann D.ψ (sL D L) then 1 else 0) * ((‖g.val.det‖ ^ s : ℝ) : ℂ)

variable {k : Fld} [NumberField k] [IsCMField k]
def AbsAt (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (L : ℕ) (s : ℝ)
    (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : Prop :=
  if h : (places k).split v then ArtinGalois.EllipticWhittakerLocal.IntNAbs (g.Qs v h).D (zInt (g.Qs v h).D L s (Wf (g.Qs v h).w) (Wf' (g.Qs v h).w)) ∧
    ArtinGalois.EllipticWhittakerLocal.IntNAbs (dInv (g.Qs v h).D) (zInt (dInv (g.Qs v h).D) L s (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ConjugateWhittakerFunction (g.Qs v h).w Wf'))
  else ArtinGalois.EllipticWhittakerLocal.IntNAbs (g.Qi v h).Dx (zInt (g.Qi v h).Dx L s (Wf (g.Qi v h).w) (Wf' (g.Qi v h).w))

def DualExY : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ h : (places k).split v,
    ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ →
      ∃ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), σ₁.IsDual σ₂

def LocalRankinSelbergAbsConvergence : Prop := DualExY → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S →
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi Wi' : ArF k (2 * n + 1))
      (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∀ (L : ℕ) (s : ℝ), s ∈ Set.Icc (1 : ℝ) 2 → AbsAt g v L s Wf Wf'

def LocContY : Prop := LocalRankinSelbergAbsConvergence → DualExY → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S →
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi Wi' : ArF k (2 * n + 1))
      (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      ∀ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        Tendsto (fun s : ℝ => localZetaAtPlace g v L s Wf Wf') (𝓝[>] 1) (𝓝 (localZetaAtPlace g v L 1 Wf Wf'))

def PartialRankinSelbergResidueLimit : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * PartialRankinSelbergLFunction (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π s) (𝓝[>] 1)
      (𝓝 (PartialRankinSelbergResidue (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π : ℂ))

end ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces
