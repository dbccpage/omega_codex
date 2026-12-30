import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.LocalIntegrand
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.UnipotentBoxIntegrals
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.GlobalRankinSelbergIntegral
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces ArtinGalois.AutomorphicHeckeAnalysis.LocalZetaIntegralPieces

def annihilatorVolumePow {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (m : ℕ) (L : ℕ) : ℂ := ((D.dx.real (ArtinGaloisProofs.SplitInversionFormula.Ann D.ψ (sL D L)) : ℝ) : ℂ) ^ (m + 1)

variable {k : Fld} [NumberField k] [IsCMField k]
def locVolD (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (L : ℕ) : ℂ :=
  if h : (places k).split v then annihilatorVolumePow (g.Qs v h).D (2 * n) L * annihilatorVolumePow (dInv (g.Qs v h).D) (2 * n) L
  else annihilatorVolumePow (g.Qi v h).Dx (2 * n) L
def adelicRowVecMul {N : ℕ} (ξ : Fin N → k) (g : RamanujanSelberg.G k N) : Fin N → RamanujanSelberg.Ad k :=
  Matrix.vecMul (fun i => algebraMap k (RamanujanSelberg.Ad k) (ξ i)) g.val
def thT {N : ℕ} (Φ : (Fin N → RamanujanSelberg.Ad k) → ℂ) (g : RamanujanSelberg.G k N) : ℂ := ∑' ξ : {ξ : Fin N → k // ξ ≠ 0}, Φ (adelicRowVecMul ξ.1 g)
def Fint (g : GlobalChoices k) {N : ℕ} (Φ : (Fin N → RamanujanSelberg.Ad k) → ℂ) (φ φ' : RamanujanSelberg.G k N → ℂ) (s : ℝ) : ℂ :=
  ∫ x in (g.Z N).D, φ x * conj (φ' x) * thT Φ x * ((ab x ^ s : ℝ) : ℂ) ∂(g.Z N).μ

def locPhiV (g : GlobalChoices k) (n : ℕ) (E : Finset (places k).V) (L : ℕ) (v : (places k).V)
    (x : Fin (2 * n + 1) → RamanujanSelberg.Ad k) : ℂ :=
  if v ∈ E then
    if h : (places k).split v then
      (if ∀ j, (x j).2 (g.Qs v h).w - (if j = Fin.last (2 * n) then 1 else 0) ∈
          ArtinGaloisProofs.SplitInversionFormula.Ann (g.Qs v h).D.ψ (sL (g.Qs v h).D L) then 1 else 0) *
      (match cjE (g.Qs v h).w (conjOf (g.Qs v h).w) with
        | some e => if ∀ j, e ((x j).2 (conjOf (g.Qs v h).w)) - (if j = Fin.last (2 * n) then 1 else 0) ∈
            ArtinGaloisProofs.SplitInversionFormula.Ann (dInv (g.Qs v h).D).ψ (sL (dInv (g.Qs v h).D) L) then 1 else 0
        | none => 0)
    else
      (if ∀ j, (x j).2 (g.Qi v h).w - (if j = Fin.last (2 * n) then 1 else 0) ∈
          ArtinGaloisProofs.SplitInversionFormula.Ann (g.Qi v h).Dx.ψ (sL (g.Qi v h).Dx L) then 1 else 0)
  else if ∀ j, (x j).2 v.1 ∈ v.1.adicCompletionIntegers k ∧ (x j).2 (conjOf v.1) ∈ (conjOf v.1).adicCompletionIntegers k
    then 1 else 0
def LevelSchwartzFunction (g : GlobalChoices k) (n : ℕ) (E : Finset (places k).V) (L : ℕ)
    (Φi : (Fin (2 * n + 1) → InfiniteAdeleRing k) → ℂ) (x : Fin (2 * n + 1) → RamanujanSelberg.Ad k) : ℂ :=
  Φi (fun j => (x j).1) * ∏ᶠ v : (places k).V, locPhiV g n E L v x
def IsRapidlyDecreasingArch {N : ℕ} (Φi : (Fin N → InfiniteAdeleRing k) → ℂ) : Prop :=
  Continuous Φi ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y, ‖Φi y‖ * (1 + ∑ j, ∑ w : InfinitePlace k, ‖(y j) w‖) ^ m ≤ C


def GlobalUnfoldingEulerProduct : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∀ Φi : (Fin (2 * n + 1) → InfiniteAdeleRing k) → ℂ, IsRapidlyDecreasingArch Φi →
    ∃ Zi : ArF k (2 * n + 1) → ArF k (2 * n + 1) → ℝ → ℂ,
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi Wi' : ArF k (2 * n + 1))
      (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      (∃ a : ℂ, Tendsto (Zi Wi Wi') (𝓝[>] 1) (𝓝 a)) ∧ ∀ (L : ℕ) (s : ℝ), 1 < s →
        Fint g (LevelSchwartzFunction g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) L Φi) φ φ' s =
          Zi Wi Wi' s * (∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, localZetaAtPlace g v L s Wf Wf') * PartialRankinSelbergLFunction (base T) (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) π s

def GlobalRankinSelbergResidue : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, ArtinGalois.AutomorphicHeckeAnalysis.L12.IsMassFormulaSystem S → ∃ Φi : (Fin (2 * n + 1) → InfiniteAdeleRing k) → ℂ, IsRapidlyDecreasingArch Φi ∧ ∃ κc : ℂ, κc ≠ 0 ∧
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi Wi' : ArF k (2 * n + 1))
      (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf → InMod g (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) τ Wf' →
      ∀ L : ℕ, Tendsto (fun s : ℝ => ((s : ℂ) - 1) * Fint g (LevelSchwartzFunction g n (ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S) L Φi) φ φ' s) (𝓝[>] 1)
        (𝓝 (κc * peterssonProduct g φ φ' * ∏ v ∈ ArtinGalois.AutomorphicHeckeAnalysis.L12.E0 S, locVolD g n v L))

end ArtinGalois.AutomorphicHeckeAnalysis.GlobalRankinSelbergIntegral
