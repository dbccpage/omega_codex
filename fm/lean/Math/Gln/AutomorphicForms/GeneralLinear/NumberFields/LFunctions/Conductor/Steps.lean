import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LocalParameters.StepStatements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Steps

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros QuaternionForms QuaternionForms.Cone LanglandsGroupTheory
open Automorphic (IsChar)
open scoped Classical ComplexConjugate ContDiff

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link
open GeneralLinearForms.SelbergMembership (ig)

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
abbrev HasRationalFunctionalEquation := HasFunctionalEquation fun p : Nat.Primes => ((p : ℕ) : ℝ)
def down (γ : Sys K) (p : Nat.Primes) : Multiset ℂ := ∑ᶠ w ∈ {w : Pl ℚ | ((p : ℕ) : 𝓞 ℚ) ∈ w.asIdeal}, inductionToRat γ w
def U (S : Finset Nat.Primes) (β : Nat.Primes → Multiset ℂ) (μ : Multiset ℂ) (s : ℂ) : ℂ := ig μ s * ∏ p ∈ S, eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s))
def St_cancel : Prop := ∀ S β β' (μ μ' : Multiset ℂ) (N N' : ℝ) (ε ε' : ℂ), (∀ p ∈ S, ∀ z ∈ β p + β' p, z ≠ 0 ∧ ‖z‖ ≤ 1) → (∀ m ∈ μ + μ', 0 ≤ m.re) → 0 < N → 0 < N' → ε ≠ 0 →
  (∀ s, ε * (N : ℂ) ^ (1 / 2 - s) * U S β μ s * conj (U S β' μ' (1 - conj s)) = ε' * (N' : ℂ) ^ (1 / 2 - s) * U S β' μ' s * conj (U S β μ (1 - conj s))) →
  (∀ p ∈ S, β p = β' p) ∧ μ = μ' ∧ N = N' ∧ ε = ε'
structure FunctionalEquationRules : Prop where
  uniq : ∀ {β μ N ε β' μ' N' ε'}, HasRationalFunctionalEquation β μ N ε → HasRationalFunctionalEquation β' μ' N' ε' → β =ᶠ[cofinite] β' → β = β' ∧ μ = μ' ∧ N = N' ∧ ε = ε'
  zero : HasRationalFunctionalEquation 0 0 1 1
  add : ∀ {β μ N ε β' μ' N' ε'}, HasRationalFunctionalEquation β μ N ε → HasRationalFunctionalEquation β' μ' N' ε' → HasRationalFunctionalEquation (β + β') (μ + μ') (N * N') (ε * ε')
  twist : ∀ {β μ N ε} (τ : ℝ), HasRationalFunctionalEquation β μ N ε → HasRationalFunctionalEquation (fun p => (β p).map (((p : ℕ) : ℂ) ^ (τ * I) * ·)) (μ.map (· - τ * I)) N (ε * (N : ℂ) ^ (τ * I))
  star : ∀ {β μ N ε}, HasRationalFunctionalEquation β μ N ε → HasRationalFunctionalEquation (fun p => (β p).map conj) (μ.map conj) N (conj ε)
  down : ∀ (K : Type) [Field K] [NumberField K] (β : Sys K) μ N ε, (∃ D, ∀ v, (β v).card ≤ D ∧ ∀ z ∈ β v, z ≠ 0 ∧ ‖z‖ ≤ 1) → (HasFunctionalEquation q β μ N ε ↔ HasRationalFunctionalEquation (down β) μ N ε)
def St_eqn : Prop := St_cancel → FunctionalEquationRules
def mass0 (F : LG p → ℂ) : ENNReal := ∫⁻ g in {g : LG p | WeilGroup.deg g.1 = 0}, .ofReal (F 1 - F g).re ∂WeilGroup.measure p
def St_codim : Prop := ∀ (p : Nat.Primes) (J : Subgroup (WeilGroup p)) d (F : LG p → ℂ), QuaternionForms.Local.Fields.Inertial J → (IsChar d fun τ : J => F (τ, 1)) →
  0 ≤ codim J F ∧ IntegrableOn (codim J F) (Set.Ioi 1) ∧
  .ofReal (swanIntegral J F) = ∫⁻ s in Set.Ioi (1 : ℝ), ∫⁻ τ, .ofReal (F 1 - F (τ, 1)).re ∂QuaternionForms.Ram.prob (QuaternionForms.Local.up (WeilGroup.ramificationGroup p) J s) ∧
  ∃ s ≥ (1 : ℝ), ∀ τ ∈ QuaternionForms.Local.up (WeilGroup.ramificationGroup p) J s, ∀ σ ∈ J, F (σ * τ, 1) = F (σ, 1)
def Mass : Prop := ∀ (p : Nat.Primes) d (F : LG p → ℂ) β, IsChar d F → Means F β → (∀ β', Means F β' → β' = β) ∧ β.card ≤ d ∧
  mass0 F = .ofReal (artin (WeilGroup.inertia p) F β * Real.log p)
def St_mass : Prop := St_codim → Mass
def IsFourierDualMeasure (ν : ℝ → ℝ) (c : ℝ) (m : Measure ℝ) : Prop := ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → Integrable η m ∧
  HasSum (fun γ => ν γ * ∫ ξ, η ξ * Real.cos (γ * ξ)) (c * (∫ ξ, η ξ * Real.cosh (ξ / 2)) - ∫ ξ, η ξ ∂m)
structure Maps {Z : Flow} (θ : Nat.Primes → Z) (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, LG p →ₜ* Z) (κ : Measure Z) (S : Spectrum Z) : Prop where
  crossing : IsCrossing κ S
  real : ∀ w, Z.pos (ι w) = QuaternionForms.WeilReal.pos w
  pos : ∀ p g, Z.pos (j p g) = WeilGroup.deg g.1 * Real.log p
  large : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (f : Z →ₜ* G), Galois.NoSmallSubgroups G →
    ∀ᶠ p : Nat.Primes in cofinite, (∀ g, WeilGroup.deg g.1 = 0 → f (j p g) = 1) ∧ ∀ g, WeilGroup.deg g.1 = 1 → IsConj (f (θ p)) (f (j p g))
  terms : ∀ (ρ : URep Z) b, IsTerms κ ρ b → (∀ G, FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) G → Arch b G) ∧
    ∀ (p : Nat.Primes) M, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) M → ∀ s : ℂ, 0 < s.re → M s = GaussianFoundations.Statement.factorAt b p s
  equation : ∀ (ρ : URep Z) gamma (M : Nat.Primes → ℂ → ℂ), FactorOf QuaternionForms.WeilReal.Basic (fun x => ρ.char (ι x)) gamma →
    (∀ p : Nat.Primes, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j p x)) (M p)) → ∃ r, QuaternionForms.HasEquation gamma M r
  cross : ∀ χ ∈ Irr Z, ∃ c m, IsFourierDualMeasure (fun γ => (χ 1).re * S.m 1 (-γ) - S.m χ (-γ)) c m ∧ m {0} = ∑' p, mass0 fun g => χ (j p g)
def St_cross : Prop := ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] (Z : Flow) (S : FiniteCoverTheory.Stage L Z), Equipped L →
  ∃ ι j κ Sp, Maps (frob S.E.toCover) ι j κ Sp ∧ ∃ e : ∀ p : Nat.Primes, GaussianFoundations.Motives.Qbar →+* PadicAlgCl p, ∀ p g a, e p (S.T.galois (j p g) a) = g.1 • e p a
def lk (σ γ : ℝ) : ℝ := Real.log (((σ + 3 / 2) ^ 2 + γ ^ 2) / ((σ - 1 / 2) ^ 2 + γ ^ 2)) / 2
def St_atom : Prop := ∀ ν c m, (Summable fun γ : ℝ => |ν γ| / (1 + γ ^ 2)) → IsFourierDualMeasure ν c m →
  m {0} ≠ ⊤ ∧ Tendsto (fun σ : ℝ => ∑' γ, ν γ * lk σ γ) atTop (𝓝 (-(m {0}).toReal))
def St_zeta : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ μ ε, HasFunctionalEquation q (ch 1 : Sys K) μ |(discr K : ℝ)| ε
def St_xi : Prop := ∀ (b : ℝ → ℂ) (D r : ℕ) (n : ℝ → ℕ) (μ : Multiset ℂ) (β : Nat.Primes → Multiset ℂ), (LFun.Formula b D r fun t => n t) → r ≤ D →
  (Arch b fun s => (μ.map fun m => Gammaℝ (s + m)).prod) → (μ.card = D ∧ ∀ m ∈ μ, 0 ≤ m.re) → (∀ p, (β p).card ≤ D ∧ ∀ z ∈ β p, z ≠ 0 ∧ ‖z‖ ≤ 1) →
  (∀ (p : Nat.Primes) (s : ℂ), 0 < s.re → GaussianFoundations.Statement.factorAt b p s = (eulerFactorPolynomial (β p) (((p : ℕ) : ℂ) ^ (-s)))⁻¹) → ∃ N ε, HasRationalFunctionalEquation β μ N ε ∧
  (Summable fun γ => (n γ : ℝ) / (1 + γ ^ 2)) ∧ (∀ σ ≥ (2 : ℝ), Summable fun γ => n γ * lk σ γ) ∧
  Tendsto (fun σ : ℝ => (∑' γ, n γ * lk σ γ) - D * Real.log (σ / (2 * Real.pi))) atTop (𝓝 (Real.log N))
def RationalConductorFormula {Z : Flow} (ι : QuaternionForms.WeilReal →ₜ* Z) (j : ∀ p : Nat.Primes, LG p →ₜ* Z) : Prop := ∀ d (φ : Z → ℂ), IsChar d φ → ∃ β μ ε, ∃ a : Nat.Primes →₀ ℝ,
  HasRationalFunctionalEquation β μ (a.prod fun p x => ((p : ℕ) : ℝ) ^ x) ε ∧ FiniteCoverTheory.HasShifts (fun w => φ (ι w)) μ ∧
  ∀ p, Means (fun g => φ (j p g)) (β p) ∧ a p = artin (WeilGroup.inertia p) (fun g => φ (j p g)) (β p)
def RationalConductorFormulaStep : Prop := FunctionalEquationRules → St_codim → Mass → St_atom → St_zeta → St_xi → ∀ (Z : Flow) (θ : Nat.Primes → Z) ι j κ S, Maps θ ι j κ S → RationalConductorFormula ι j
def HerbrandIntegralFormula : Prop := ∀ (p : Nat.Primes) (J : Subgroup (WeilGroup p)) (f : WeilGroup p → ENNReal), QuaternionForms.Local.Fields.Inertial J → Measurable f →
  (∀ w s, ∫⁻ τ, f (w * τ * w⁻¹) ∂QuaternionForms.Ram.prob (WeilGroup.ramificationGroup p s) = ∫⁻ τ, f τ ∂QuaternionForms.Ram.prob (WeilGroup.ramificationGroup p s)) ∧ ((∀ τ ∈ WeilGroup.inertia p, τ ∉ J → f τ = 0) →
    J.relIndex (WeilGroup.inertia p) * ∫⁻ s in Set.Ioi (1 : ℝ), ∫⁻ τ, f τ ∂QuaternionForms.Ram.prob (WeilGroup.ramificationGroup p s) =
      ∫⁻ u in Set.Ioi (1 : ℝ), ∫⁻ τ, f τ ∂QuaternionForms.Ram.prob (QuaternionForms.Local.up (WeilGroup.ramificationGroup p) J u))
def NumberFieldConductorFormulaStep : Prop := FunctionalEquationRules → St_codim → Mass → St_zeta → HerbrandIntegralFormula → ∀ (M : Model) ι, RationalConductorFormula ι M.j → M.Rules → M.PlacesHaveEmbeddings → M.Well → ∀ (K : Type) [Field K] [NumberField K], Conductor K M.fam

def One : Prop := ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Large L] (Z : Flow) (S : FiniteCoverTheory.Stage L Z), Equipped L →
  ∃ ι j κ Sp, Maps (frob S.E.toCover) ι j κ Sp ∧ RationalConductorFormula ι j ∧ ∃ e : ∀ p : Nat.Primes, GaussianFoundations.Motives.Qbar →+* PadicAlgCl p, ∀ p g a, e p (S.T.galois (j p g) a) = g.1 • e p a

end GeneralLinearForms.EpsilonFactors₂
