import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.UnipotentBoxIntegrals
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

def sL {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (L : ℕ) : x.K := (D.ϖ ^ (-(L : ℤ))).val

def dInv {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) : LocalCorrespondence.Ms x where
  ψ := D.ψ⁻¹
  cont := by
    have : (fun a => D.ψ⁻¹ a) = fun a => D.ψ (-a) := funext fun a => AddChar.inv_apply D.ψ a
    show Continuous fun a => D.ψ⁻¹ a
    rw [this]; exact D.cont.comp continuous_neg
  ne := inv_ne_one.2 D.ne
  dx := D.dx
  haar := D.haar
  self := by
    have e : {b : x.K | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ⁻¹ (a * b) = 1} = {b | ∀ a : x.K, ‖a‖ ≤ 1 → D.ψ (a * b) = 1} := by
      ext b
      simp only [AddChar.inv_apply, AddChar.map_neg_eq_inv, inv_eq_one]
    rw [e]; exact D.self
  ϖ := D.ϖ
  unif := D.unif
  dk := D.dk
  haarK := D.haarK

def localRankinSelbergReal {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (L : ℕ) (s : ℝ) (W W₁ : x.G (m + 1) → ℂ) : ℂ :=
  LocalCorrespondence.iwasawaIntegral₂ D fun g : x.G (m + 1) => W g * conj (W₁ g) *
    (if ∀ j, g.val (Fin.last m) j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) (Fin.last m) j ∈
      ArtinGaloisProofs.SplitInversionFormula.Ann D.ψ (sL D L) then 1 else 0) * ((‖g.val.det‖ ^ s : ℝ) : ℂ)

variable {k : Fld} [NumberField k] [IsCMField k]
def localZetaAtPlace (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (L : ℕ) (s : ℝ)
    (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ) : ℂ :=
  if h : (places k).split v then localRankinSelbergReal (g.Qs v h).D L s (Wf (g.Qs v h).w) (Wf' (g.Qs v h).w) *
    localRankinSelbergReal (dInv (g.Qs v h).D) L s (ConjugateWhittakerFunction (g.Qs v h).w Wf) (ConjugateWhittakerFunction (g.Qs v h).w Wf')
  else localRankinSelbergReal (g.Qi v h).Dx L s (Wf (g.Qi v h).w) (Wf' (g.Qi v h).w)

def PartialRankinSelbergLFunction (B : ArtinGalois.AW.Base) (Sg : Finset B.V) (π : B.Form) (s : ℝ) : ℂ :=
  Places.D (Places.sh (Places.off Sg (B.dat π)) ((s : ℂ) - 1)) (Places.st (Places.off Sg (B.dat π)))

def DualEx : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i (τ : ArtinGalois.PW.Mem Tw i), ∀ v ∈ E0 S, ∀ h : (places k).split v,
    ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ →
      ∃ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1), σ₁.IsDual σ₂

def LocCont : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S →
    ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) (φ φ' : RamanujanSelberg.G k (2 * n + 1) → ℂ) (Wi Wi' : ArF k (2 * n + 1))
      (Wf Wf' : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ), Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsVectorOfMember τ φ' →
      TrK τ φ → TrK τ φ' → WhittakerFactorsOverFinitePlaces g φ Wi Wf → WhittakerFactorsOverFinitePlaces g φ' Wi' Wf' → InMod g (E0 S) τ Wf → InMod g (E0 S) τ Wf' →
      ∀ v ∈ E0 S, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
        Tendsto (fun s : ℝ => localZetaAtPlace g v L s Wf Wf') (𝓝[>] 1) (𝓝 (localZetaAtPlace g v L 1 Wf Wf'))

def LRes : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    Tendsto (fun s : ℝ => ((s : ℂ) - 1) * PartialRankinSelbergLFunction (base T) (E0 S) π s) (𝓝[>] 1) (𝓝 (PartialRankinSelbergResidue (base T) (E0 S) π : ℂ))

end ArtinGalois.AutomorphicHeckeAnalysis.LocalRankinSelbergPieces
