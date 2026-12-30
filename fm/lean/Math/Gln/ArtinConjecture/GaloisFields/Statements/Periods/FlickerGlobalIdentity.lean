import Gln.ArtinConjecture.GaloisFields.Statements.MassFormula.MassChain
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.L9 ArtinGalois.AutomorphicHeckeAnalysis.Mz

section lev
variable {x : LocalCorrespondence.LF}
def cm (x : LocalCorrespondence.LF) (m : ℕ) : ℝ := (x.q : ℝ) ^ (-(m : ℤ))

def lastRowCongruenceIndicator (x : LocalCorrespondence.LF) {r : ℕ} (m : ℕ) (v : Fin (r + 1) → x.K) : ℂ :=
  if ∀ i, ‖v i - (Pi.single (Fin.last r) (1 : x.K) : Fin (r + 1) → x.K) i‖ ≤ cm x m then 1 else 0
end lev

section red
variable {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x)
def kap (r m : ℕ) : ℂ :=
  (∫ k, lastRowCongruenceIndicator x m (fun l => k.1.val (Fin.last r) l) ∂D.dk (r + 1)) * ((D.dk r).real Set.univ)⁻¹
end red

def lastRowCongruenceVolume {y : LocalCorrespondence.LF} (Dy : LocalCorrespondence.Ms y) (r m : ℕ) : ℂ := ∫ v, lastRowCongruenceIndicator y (r := r) m v ∂Measure.pi fun _ => Dy.dx

section loc
variable {k : Fld} [NumberField k] [IsCMField k]

def flickerLocalIntegralAtOne (g : GlobalChoices k) {n : ℕ} (v : (places k).V) (Wf : ∀ w : RamanujanSelberg.Pl k, GL (Fin (2 * n + 1)) (w.adicCompletion k) → ℂ)
    (m : ℕ) : ℂ :=
  if h : (places k).split v then (g.Qs v h).flickerIntegral (Wf (g.Qs v h).w) (ConjugateWhittakerFunction (g.Qs v h).w Wf) (lastRowCongruenceIndicator (g.Qs v h).y m) 1
  else (g.Qi v h).flickerIntegral (Wf (g.Qi v h).w) (lastRowCongruenceIndicator (g.Qi v h).y m) 1

def kapV (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (m : ℕ) : ℂ :=
  if h : (places k).split v then kap (g.Qs v h).Dy (2 * n) m else kap (g.Qi v h).Dy (2 * n) m

def lastRowCongruenceVolumeAt (g : GlobalChoices k) (n : ℕ) (v : (places k).V) (m : ℕ) : ℂ :=
  if h : (places k).split v then lastRowCongruenceVolume (g.Qs v h).Dy (2 * n) m else lastRowCongruenceVolume (g.Qi v h).Dy (2 * n) m
end loc

def FlickerResidueIdentity : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ κ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ S : Sys T Tw n gc g κ O, SysW S → ∀ d : UnfoldingMeasureData g (2 * n + 1), d.IsAdmissibleMeasureData → ∃ c : ArF k (2 * n + 1) → ℂ,
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k) φ Wi Wf, Match T gc Tw n i τ π → IsVectorOfMember τ φ → TrK τ φ → WhittakerFactorsOverFinitePlaces g φ Wi Wf →
    InMod g (E0 S) τ Wf → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      globalPeriod d φ * ∏ v ∈ E0 S, lastRowCongruenceVolumeAt g n v m = c Wi * PartialAsaiContinuation (base T) (E0 S) 1 π 0 * ∏ v ∈ E0 S, flickerLocalIntegralAtOne g v Wf m

def MemberLocalComponentsExist : Prop := Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ (Tw : Tower2 k), Tw.N = 2 * n + 1 →
  ∀ i (τ : ArtinGalois.PW.Mem Tw i) (v : (places k).V),
    (∀ h : (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ₁ σ₂ : LocalCorrespondence.Irr (g.Qs v h).x (2 * n + 1)),
      IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qs v h).w φ σ₁ ∧ σ₁.IsDual σ₂) ∧
    (∀ h : ¬ (places k).split v, ∃ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)),
      IsFormOfMember τ φ ∧ ArtinGalois.Aut.Loc (g.Qi v h).w φ σ)

def LocalConstantRatioIndep : Prop := ∀ (y : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms y) (r m : ℕ), 1 ≤ m →
  kap D r m * lastRowCongruenceVolume D r 1 = kap D r 1 * lastRowCongruenceVolume D r m ∧ lastRowCongruenceVolume D r m ≠ 0
end ArtinGalois.AutomorphicHeckeAnalysis.FlickerPeriodIntegral₂
