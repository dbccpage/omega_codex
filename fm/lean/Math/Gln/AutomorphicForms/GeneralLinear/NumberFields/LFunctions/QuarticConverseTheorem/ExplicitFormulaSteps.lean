import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.QuarticConverseTheorem.Steps
import Gln.GaussianModel.Signature
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.VerticalShifts
import Gln.GaussianModel.RankTwo.Automorphic.Covers.Curve.MaximumPrinciple

open Filter Topology Complex MeasureTheory
open GaussianFoundations (Flow)
open GaussianFoundations.Zeros QuaternionForms
open scoped ComplexConjugate ENNReal

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open Automorphic (IsChar)
open Automorphic.Curve (zeros poisson)

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
abbrev LocalWeilGroupProdSphere (p : Nat.Primes) : Type := WeilGroup p × GaussianFoundations.Lie.S3
def term {p : Nat.Primes} (φ : LocalWeilGroupProdSphere p → ℂ) (k : ℕ+) : ℂ := (∫ g in {g | WeilGroup.deg g.1 = (k : ℕ)}, φ g ∂WeilGroup.measure p) / Real.log (p : ℕ)
def cnd {p : Nat.Primes} (φ : LocalWeilGroupProdSphere p → ℂ) : ℝ≥0∞ := ∫⁻ g in {g | WeilGroup.deg g.1 = 0}, .ofReal ((φ 1).re - (φ g).re) ∂WeilGroup.measure p
def LocalRamificationGroup (p : Nat.Primes) (s : ℝ) : Subgroup (LocalWeilGroupProdSphere p) := (WeilGroup.ramificationGroup p s).prod ⊥
def Rat (b : ℕ+ → ℂ) : Prop := ∃ A B : Multiset ℂ, (∀ z ∈ A + B, z ≠ 0 ∧ ‖z‖ ≤ 1) ∧ ∀ k : ℕ+, b k = ps k A - ps k B

structure ExplicitFormulaTermRules (p : Nat.Primes) : Prop where
  mass (k : ℕ+) : WeilGroup.measure p {g | WeilGroup.deg g.1 = (k : ℕ)} = .ofReal (Real.log (p : ℕ))
  one : term (1 : LocalWeilGroupProdSphere p → ℂ) = 1
  le {n} {f : LocalWeilGroupProdSphere p → ℂ} : IsChar n f → ∀ k, ‖term f k‖ ≤ n
  add {m n} {f g : LocalWeilGroupProdSphere p → ℂ} : IsChar m f → IsChar n g → term (f + g) = term f + term g
  cj (f : LocalWeilGroupProdSphere p → ℂ) : term (star f) = star (term f)
  smul {f : LocalWeilGroupProdSphere p → ℂ} (g) {k : ℕ+} {c} : (∀ x, WeilGroup.deg x.1 = (k : ℕ) → f x = c) → term (f * g) k = c * term g k
  rat {n} {f : LocalWeilGroupProdSphere p → ℂ} : IsChar n f → Rat (term f)
  unit {e : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → ‖term e 1‖ = 1 → ∀ x, WeilGroup.deg x.1 = 0 → e x = 1
  deep {n s} {e g : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → IsChar n g → Kills g (LocalRamificationGroup p s) → ¬Kills e (LocalRamificationGroup p s) → term (e * g) = 0
def St_term : Prop := ∀ p, ExplicitFormulaTermRules p
structure ConductorRules (p : Nat.Primes) : Prop where
  add {m n} {f g : LocalWeilGroupProdSphere p → ℂ} : IsChar m f → IsChar n g → cnd (f + g) = cnd f + cnd g
  smul {f : LocalWeilGroupProdSphere p → ℂ} (g) {m : ℕ} : (∀ x, WeilGroup.deg x.1 = 0 → f x = m) → cnd (f * g) = m * cnd g
  deep {n s} {e g : LocalWeilGroupProdSphere p → ℂ} : IsChar 1 e → IsChar n g → Kills g (LocalRamificationGroup p s) → ¬Kills e (LocalRamificationGroup p s) → cnd (e * g) = n * cnd e
  slope {n} {g : LocalWeilGroupProdSphere p → ℂ} {s : ℝ} : IsChar n g → cnd g < .ofReal ((s - 1) * Real.log (p : ℕ)) → Kills g (LocalRamificationGroup p s)
  bound (s) : ∃ B : ℝ, ∀ e : LocalWeilGroupProdSphere p → ℂ, IsChar 1 e → Kills e (LocalRamificationGroup p s) → (cnd e).toReal ≤ B
def ConductorRulesAllPrimes : Prop := ∀ p, ConductorRules p

def dec (μ : Multiset ℂ) (ξ : ℝ) : ℂ := (μ.map fun m => LFun.decay m ξ).sum
def St_real : Prop := WeilReal.measure {w | WeilReal.pos w = 0} = 0 ∧ ∀ χ μ, FiniteCoverTheory.HasShifts χ μ → χ 1 = μ.card ∧ (∀ μ', FiniteCoverTheory.HasShifts χ μ' → μ = μ') ∧
  ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Set.Ioi 0 →
    ∫ w, φ (WeilReal.pos w) * χ w ∂WeilReal.measure = ∫ ξ in Set.Ioi 0, φ ξ * dec μ ξ * ((1 - Real.exp (-2 * ξ))⁻¹ : ℝ)

structure Weil {Y : Flow} (S : Spectrum Y) (κ : Measure Y) (ι : WeilReal →ₜ* Y) (j : ∀ p, LocalWeilGroupProdSphere p →ₜ* Y) : Prop where
  pos_real (x) : Y.pos (ι x) = WeilReal.pos x
  pos_prime (p : Nat.Primes) (x) : Y.pos (j p x) = WeilGroup.deg x.1 * Real.log (p : ℕ)
  integral : S.Integral
  explicit : FiniteCoverTheory.Diffusion.Explicit S κ
  weil (f : Y → ℝ≥0∞) : Measurable f → (∀ x y, f (x * y) = f (y * x)) → f 1 = 0 → ∫⁻ y, f y ∂κ = Sig.weil ι j f
def Fits (a : ℝ → ℂ) (u : Terms) (μ : Multiset ℂ) : Prop := (∀ (p : Nat.Primes) (k : ℕ+), a ((k : ℕ) * Real.log (p : ℕ)) = u p k) ∧ a =ᵐ[volume] dec μ
def St_obeys : Prop := St_term → St_real → ∀ (Y : Flow) S κ ι j, Weil S κ ι j → ∀ (σ : URep Y) μ, FiniteCoverTheory.HasShifts (σ.char ∘ ι) μ →
  ∃ (a : ℝ → ℂ) (r : ℕ) (ν : ℝ → ℕ), Zeta.Obeys a σ.dim r ν ∧ Fits a (fun p => term (σ.char ∘ j p)) μ ∧ r ≤ σ.dim ∧ ∫ g : Y.ker, σ.char g ∂GaussianFoundations.Zeros.haar Y = r ∧
    (σ.char, fun t => (ν t : ℝ)) ∈ zeros S
def St_poi : Prop := St_real → ∀ (Y : Flow) [FiniteCoverTheory.Linear Y] S κ ι j, Weil S κ ι j → ∀ (σ : URep Y) (ν ν₁ : ℝ → ℕ), (σ.char, fun t => (ν t : ℝ)) ∈ zeros S →
  (1, fun t => (ν₁ t : ℝ)) ∈ zeros S → ∑' p, cnd (σ.char ∘ j p) ≠ ⊤ ∧ Tendsto (poisson fun t => ν t - σ.dim * ν₁ t) atTop (𝓝 (∑' p, cnd (σ.char ∘ j p)).toReal)
def HasCompletedLFunction (u : Terms) (μ : Multiset ℂ) (c : ℝ) (P : Multiset ℝ) : Prop := ∃ Ξ : ℂ → ℂ, LFun.IsEntireOfOrderOne Ξ ∧ (∀ s, Ξ s = 0 → s.re = 1 / 2) ∧
  (∃ w : ℂ, ‖w‖ = 1 ∧ ∀ s, Ξ s = w * conj (Ξ (1 - conj s))) ∧
  ∀ s : ℂ, 1 < s.re → Ξ s = (P.map fun β : ℝ => (s - β * I) * (s - β * I - 1)).prod * exp (c / 2 * s) * (μ.map fun m => Gammaℝ (s + m)).prod * EulerProductOfTerms u s
def St_cnt : Prop := ∀ (a a₁ : ℝ → ℂ) (u : Terms) (μ : Multiset ℂ) (r : ℕ) (ν ν₁ : ℝ → ℕ) (c : ℝ), Zeta.Obeys a μ.card r ν → Fits a u μ → r ≤ μ.card → (∀ m ∈ μ, 0 ≤ m.re) →
  Zeta.Obeys a₁ 1 1 ν₁ → Fits a₁ 1 {0} → Tendsto (poisson fun t => ν t - μ.card * ν₁ t) atTop (𝓝 c) → HasCompletedLFunction u μ c (.replicate r 0)
def Bdd (u : Terms) : Prop := ∃ C : ℝ, ∀ p k, ‖u p k‖ ≤ C
structure CompletedLFunctionRules : Prop where
  zero : HasCompletedLFunction 0 0 0 0
  add {u u' μ μ' c c' P P'} : Bdd u → Bdd u' → HasCompletedLFunction u μ c P → HasCompletedLFunction u' μ' c' P' → HasCompletedLFunction (u + u') (μ + μ') (c + c') (P + P')
  twist {u μ c P} (β : ℝ) : HasCompletedLFunction u μ c P → HasCompletedLFunction (fun p k => exp (β * ((k : ℕ) * Real.log (p : ℕ) : ℝ) * I) * u p k) (μ.map (· - β * I)) c (P.map (· + β))
  out {u μ c P} : Bdd u → (∀ p, Rat (u p)) → (∀ m ∈ μ, 0 ≤ m.re) → HasCompletedLFunction u μ c P →
    (∃ w : ℂ, HasFunctionalEquation₂ u (star u) fun s => w * exp (c * s) * Gam μ s) ∧ Local.IsLogDerivTerms u ∧ (P = 0 → HasEntireContinuation u)
def St_xi : Prop := St_gam → CompletedLFunctionGrowthStep → CompletedLFunctionRules

end GeneralLinearForms.Converse
