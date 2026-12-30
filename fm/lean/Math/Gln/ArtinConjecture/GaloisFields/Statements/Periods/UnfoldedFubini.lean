import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Lo
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section tr
variable {k : Fld} [NumberField k] [IsCMField k]
def rt {N : ℕ} (φ : RamanujanSelberg.G k N → ℂ) (y : RamanujanSelberg.G k N) : RamanujanSelberg.G k N → ℂ := fun x => φ (x * y)
def shI {N : ℕ} (Wi : ArF k N) (y : RamanujanSelberg.G k N) : ArF k N := fun m => Wi (fun w => m w * cI w y)
def shF {N : ℕ} (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ) (y : RamanujanSelberg.G k N) :
    ∀ w : RamanujanSelberg.Pl k, GL (Fin N) (w.adicCompletion k) → ℂ := fun w a => Wf w (a * cpt w y)
end tr

def FubiniUnfoldedIntegralEqPeriodIntegral {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L]
    {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants} {g : GlobalChoices k} {n : ℕ} {O : ℝ} {κ : ℕ}
    {Tw : Tower2 k} (d : UnfoldingMeasureData g (2 * n + 1)) (S : Sys T Tw n gc g κ O)
    (ν : Measure (RamanujanSelberg.G k (2 * n + 1))) (E : Set (RamanujanSelberg.G k (2 * n + 1))) : Prop :=
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) φ, IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ →
    unfoldedIntegral d (S.Φ i 0) φ = ∫ y in E, S.Φ i 0 (g.act 1 y) * conj (globalPeriod d (rt φ y)) ∂ν

def UnfoldedIntegralFubini : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → FinVol → Hyps →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 → ∀ S : Sys T Tw n gc g κ O, SysW S →
    ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData → ∃ (ν : Measure (RamanujanSelberg.G k (2 * n + 1))) (E : Set (RamanujanSelberg.G k (2 * n + 1))), FubiniUnfoldedIntegralEqPeriodIntegral d S ν E

def OuterIntegralFactorization : Prop := ArtinGalois.AdelicMeasuresSpectralDensities.Unimod → ArtinGalois.AutomorphicHeckeAnalysis.Wl.WeilCut → ArtinGalois.AutomorphicHeckeAnalysis.Wl.FixIso → ArtinGalois.AutomorphicHeckeAnalysis.Wl.AdelicFubini → FinVol → Hyps →
  ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∃ κ₀ : ℕ, ∀ κ ≥ κ₀, ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData →
  ∀ (ν : Measure (RamanujanSelberg.G k (2 * n + 1))) (E : Set (RamanujanSelberg.G k (2 * n + 1))), FubiniUnfoldedIntegralEqPeriodIntegral d S ν E →
  ∀ c : ArF k (2 * n + 1) → ℂ, ∃ (C : ℂ) (I : ArF k (2 * n + 1) → ℂ),
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → IsKFiniteUnramifiedOff (E0 S) φ →
    WhittakerFactorsOverFinitePlaces g φ Wi Wf → InMod g (E0 S) τ Wf →
    (∀ y, InMod g (E0 S) τ (shF Wf y) → globalPeriod d (rt φ y) =
      c (shI Wi y) * PartialAsaiContinuation (base T) (E0 S) 1 π 0 * ∏ v ∈ E0 S, locPer g v (shF Wf y)) →
    ∫ y in E, S.Φ i 0 (g.act 1 y) * conj (globalPeriod d (rt φ y)) ∂ν =
      C * conj (PartialAsaiContinuation (base T) (E0 S) 1 π 0) * I Wi * ∏ v ∈ E0 S, locInt g v (DsW S i 0).Φs (DsW S i 0).Φi Wf
end ArtinGalois.AutomorphicHeckeAnalysis.Lo
