import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertWeight
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.SpectralMassPieces
  ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding ArtinGalois.AutomorphicHeckeAnalysis.Mt ArtinGalois.AutomorphicHeckeAnalysis.Mz ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedLocalWeights ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor

def alt {N : ℕ} (e : Fin N → ℕ) : MvPolynomial (Fin N) ℤ := (Matrix.of fun i j => MvPolynomial.X j ^ e i).det
def sP {N : ℕ} (l : Fin N → ℕ) : MvPolynomial (Fin N) ℤ :=
  if h : ∃ P, alt (fun i => l i + (N - 1 - i.val)) = P * alt (fun i => N - 1 - i.val) then h.choose else 0
def lo {N : ℕ} (l : Fin N → ℤ) : ℤ := if h : 0 < N then l ⟨N - 1, by omega⟩ else 0
def schur {N : ℕ} (l : Fin N → ℤ) (α : Fin N → ℂ) : ℂ :=
  (∏ i, α i) ^ lo l * MvPolynomial.aeval α (sP fun i => (l i - lo l).toNat)
def borelModulusSqrt (x : LocalCorrespondence.LF) {N : ℕ} (l : Fin N → ℤ) : ℂ :=
  (((x.q : ℝ) ^ (-(1 / 2 : ℝ) * ∑ i, ((N : ℝ) - 1 - 2 * i.val) * l i) : ℝ) : ℂ)
def UnrChar (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) : Prop :=
  (∀ y : x.K, ‖y‖ ≤ 1 → ψ y = 1) ∧ ∃ y : x.K, ‖y‖ ≤ x.q ∧ ψ y ≠ 1
def IsRightIntegralInvariant {x : LocalCorrespondence.LF} {N : ℕ} (W : x.G N → ℂ) : Prop :=
  ∀ (a u : x.G N), (∀ i j, ‖u.val i j‖ ≤ 1) → (∀ i j, ‖(u⁻¹ : x.G N).val i j‖ ≤ 1) → W (a * u) = W a

def ShintaniFormulaUnramified : Prop := ∀ (x : LocalCorrespondence.LF) (N : ℕ) (σ : LocalCorrespondence.Irr x N) (α : Fin N → ℂ), ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ (fun m => ∑ i, α i ^ m) →
  (∀ i, α i ≠ 0) → ∀ ψ : AddChar x.K Circle, UnrChar x ψ → ∀ W ∈ σ.Wh ψ, IsRightIntegralInvariant W →
  ∀ ϖ : x.Kˣ, RamanujanSelberg.Unif x.v ϖ → ∀ l : Fin N → ℤ,
    LocalCorrespondence.ev W (diagonal fun i => ((ϖ ^ l i : x.Kˣ) : x.K)) = (if Antitone l then borelModulusSqrt x l * schur l α else 0) * W 1

def SphericalIwasawaIntegrationFormula : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (m : ℕ) (f : x.G m → ℂ), IsRightIntegralInvariant f →
  LocalCorrespondence.iwasawaIntegral₂ D f = ((D.dk m Set.univ).toReal : ℂ) * ∑' a : Fin m → ℤ,
    (∏ i, (x.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) * LocalCorrespondence.ev f (diagonal fun i => ((D.ϖ ^ a i : x.Kˣ) : x.K))

def TruncatedLittlewoodIdentity : Prop := ∀ (m : ℕ) (y : Fin (m + 1) → ℂ), (∀ i, ‖y i‖ < 1) →
  HasSum (fun l : {l : Fin (m + 1) → ℕ // Antitone l ∧ l (Fin.last m) = 0} => schur (fun i => (l.1 i : ℤ)) y)
    ((1 - ∏ i, y i) * (∏ i, (1 - y i)⁻¹) *
      ∏ p : {p : Fin (m + 1) × Fin (m + 1) // p.1 < p.2}, (1 - y p.1.1 * y p.1.2)⁻¹)

def AsEuler : Prop := ∀ (B : ArtinGalois.AW.Base) (v : B.V), ¬ B.split v → 2 ≤ B.q v → ∀ (N : ℕ) (α : Fin N → ℂ),
  (∀ i, ‖α i‖ ≤ 1) → ∀ a : B.P → ℂ,
    (∀ p, pl p = v → a p = (∑ i, α i ^ deg p) / (Real.sqrt ((deg p : ℝ) * (nm p : ℝ)) : ℂ)) →
    Apm 1 (ArtinGalois.AutomorphicHeckeAnalysis.AsaiEulerFactorisation.fib B v a) = (∏ i, (1 - α i / (Real.sqrt (B.q v) : ℂ))⁻¹) *
      ∏ p : {p : Fin N × Fin N // p.1 < p.2}, (1 - α p.1.1 * α p.1.2 / (B.q v : ℂ))⁻¹

def MatchLoc : Prop := ArtinGalois.PW.A4true → ArtinGalois.AsaiFamilyMasses.L1D → ArtinGalois.PW.PlAx → ArtinGalois.BaseChangeLemmaOfInputs.EllPar → ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate → ArtinGalois.BaseChangeLemmaOfInputs.WeylSU →
  ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → Hyps → ForallGlobalChoices fun k _ _ _ _ _ _ _ _ T gc g n O => ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 →
  ∀ v ∉ (W0 T Tw n gc).S, ∀ h : ¬ (places k).split v, ∀ i (τ : ArtinGalois.PW.Mem Tw i) (π : Form k), Match T gc Tw n i τ π →
    ∀ (φ : RamanujanSelberg.G k (2 * n + 1) → ℂ) (σ : LocalCorrespondence.Irr (g.Qi v h).x (2 * n + 1)), IsFormOfMember τ φ → ArtinGalois.Aut.Loc (g.Qi v h).w φ σ →
      ∃ α : Fin (2 * n + 1) → ℂ, ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums σ (fun m => ∑ j, α j ^ m) ∧ (∀ j, ‖α j‖ ≤ 1) ∧ ∏ j, α j = 1 ∧
        (∀ p, pl p = v → (base T).dat π p =
          (∑ j, α j ^ deg p) / (Real.sqrt ((deg p : ℝ) * (nm p : ℝ)) : ℂ)) ∧
        (base T).q v = (g.Qi v h).x.q

def I2J : Prop := ShintaniFormulaUnramified → SphericalIwasawaIntegrationFormula → TruncatedLittlewoodIdentity → AsEuler → MatchLoc → ArtinGalois.AutomorphicHeckeAnalysis.InertWeightAsaiFactor.I2
end ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedAsaiPeriodPieces
