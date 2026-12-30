import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.GrowthDefs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GaussianField.SteinbergTestClasses

open NumberField Filter Complex RamanujanSelberg MeasureTheory Topology
open scoped Classical ComplexConjugate ComplexOrder

noncomputable section
namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Steinberg
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.ConverseTheoremPreliminaries (tR)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry rA)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
open GeneralLinearForms.Descent (IR)

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] (S : Finset (Pl k))
def Fam (γ : Sys k) {r : ℕ} (c : Fin r → Sys k) (n : Fin r → ℕ) : Prop := (∀ i, IsCuspidalSystemOfRank S (n i) (c i)) ∧ ∀ v ∉ S, γ v = ∑ i, c i v
def Big (lo hi : ℕ) (γ : Sys k) : Prop := ∃ (r : ℕ) (c : Fin r → Sys k) (n : Fin r → ℕ), Fam S γ c n ∧ (∀ i, lo < n i) ∧ ∑ i, n i ≤ hi
def Flat (N : ℕ) (γ : Sys k) : Prop := ∀ v ∉ S, (γ v).card ≤ N ∧ ∀ z ∈ γ v, ‖z‖ = 1
def HasSamePartialLFunction (α : Sys k) (S' : Finset (Pl k')) (β : Sys k') : Prop := ∀ Λ, IsEuler S (fun v => eulerFactorPolynomial (α v)) Λ ↔ IsEuler S' (fun v => eulerFactorPolynomial (β v)) Λ
def HasMeromorphicFactorization (γ : Sys k) (H : ℂ → ℂ) (U : Multiset ℝ) : Prop := (∃ N, Flat S N γ) ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧
  IsEuler S (fun v => eulerFactorPolynomial (γ v)) fun s => H s / (U.map fun u : ℝ => s - 1 - u * I).prod
end

def St_euler : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Finset (Pl ℚ)) (S : Finset (Pl K)) N α, Over P S → Flat S N α → HasSamePartialLFunction S α P (inductionToRat α)
def OrdersIndependentOmittedPlaces : Prop := ∀ (k : Type) [Field k] [NumberField k] (S S' : Finset (Pl k)) γ γ' H H' U U', HasMeromorphicFactorization S γ H U → HasMeromorphicFactorization S' γ' H' U' → γ =ᶠ[cofinite] γ' →
  ∀ s : ℂ, 0 < s.re → (s.re < 1 → analyticOrderAt H s = analyticOrderAt H' s) ∧ (U = 0 → H' s ≠ 0 → H s ≠ 0)
def RiemannHypothesisIsobaric : Prop := ∀ γ : Sys ℚ, IsWeaklyAutomorphic γ → ∃ S H U, HasMeromorphicFactorization S γ H U ∧ ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0

def St_cond : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) c, AnalyticConductorGrowth S c → ∀ (N j₀ : ℕ) (A b : ℝ) (B : ℕ → ℝ), ∀ θ > (1 : ℝ), ∃ C : ℝ,
  ∀ γ r (d : Fin r → Sys k) n Λ (W : ℝ → ℝ), Fam S γ d n → (∀ i, 2 ≤ n i) → ∑ i, n i ≤ N → IsEntirePartialLFunction₃ S γ Λ → (∀ y, 1 ≤ W y ∧ ∀ y', |y' - y| ≤ 1 → W y' ≤ A * W y) →
    (∀ j ≥ j₀, Even j → ∀ y : ℝ, ‖Λ (1 / 2 - (j : ℕ) + y * I)‖ ≤ B j * W y ^ (j + b : ℝ)) → ∀ y, ∏ i, c (d i) y ≤ C * W y ^ θ
def St_testOf : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] n (D : Data k n), ∀ m ≥ 1, ∀ α, U.TestOf D m α →
  JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m D.ℓ α ∧ ∃ τ, IsCuspidalSystemOfRank D.S m τ ∧ τ =ᶠ[cofinite] sysOf α
def St_criterion : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] [Field k'] [NumberField k'] (n : ℕ), ∀ e ≥ 1, ∃ m > n * e + 1,
  ∀ (D : Data k (n * e)) (S' : Finset (Pl k')) c c' (π : Sys k') (π' : Sys k) (M : ℕ), AnalyticConductorGrowth D.S c → AnalyticConductorGrowth S' c' → IsCuspidalSystemOfRank S' n π → Big D.S 0 e π' →
    (∀ α τ, U.TestOf D m α → IsCuspidalSystemOfRank D.S m τ → τ =ᶠ[cofinite] sysOf α →
      ∃ Y, Big S' n M Y ∧ HasSamePartialLFunction S' Y D.S (tn π' τ) ∧ HasSamePartialLFunction S' (tn π Y) D.S (tn (cj D.sys) τ)) → IsWeaklyAutomorphic D.sys
def Crit : Prop := ∀ (k k' : Type) [Field k] [NumberField k] [Field k'] [NumberField k'] (n e : ℕ) (a π' : Sys k) (π : Sys k') S₀ S₀', 1 ≤ e →
  (∀ᶠ v in cofinite, (a v).card = n * e ∧ ∀ z ∈ a v, ‖z‖ = 1) → IsCuspidalSystemOfRank S₀' n π → Big S₀ 0 e π' →
  (∀ m > n * e + 1, ∃ᶠ ℓ : ℕ in atTop, ℓ.Prime ∧ (∀ v : Pl k, (ℓ : 𝓞 k) ∈ v.asIdeal → q v = ℓ) ∧ ∃ (M : ℕ) (P₀ : Finset (Pl ℚ)), ∀ P ⊇ P₀, ∀ S S', Over P S → Over P S' →
    ∀ (α : Pl k → Fin m → ℂ) τ, JacquetLanglandsSteinberg.TestOn {z | ln z = 0} m ℓ α → IsCuspidalSystemOfRank S m τ → τ =ᶠ[cofinite] sysOf α →
      ∃ Y, Big S' n M Y ∧ ∀ p ∉ P, inductionToRat Y p = inductionToRat (tn π' τ) p ∧ inductionToRat (tn π Y) p = inductionToRat (tn a τ) p) → IsWeaklyAutomorphic a
def St_unr : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) (Y : RealIsobaricSum k) γ, Has Y γ →
  (∀ v ∉ S, (lr γ v).card = Y.rank ∧ ∀ z ∈ lr γ v, ‖z‖ = 1) → ∃ c, Fam S (lr γ) c fun i => (Y.f i).n
def LocalFactorsProductInduction : Prop := ∀ (k : Type) [Field k] [NumberField k] (S : Finset (Pl k)) n (τ : Sys k), IsCuspidalSystemOfRank S n τ →
  (∀ γ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic (tn γ τ) → ∀ v ∉ S, lr (tn γ τ) v = ten (lr γ v) (τ v)) ∧ (IsWeaklyAutomorphic (inductionToRat τ) → lr (inductionToRat τ) = inductionToRat (lr τ))

structure ArchimedeanParameterRules (Φ : Sys ℚ → Multiset CharacterEntry) : Prop where
  ht : ∀ γ, IsWeaklyAutomorphic γ → (Φ γ).map (fun x => (x.1, -conj x.2)) = Φ γ ∧ ∀ x ∈ Φ γ, |x.2.re| < 1 / 2
  dual : ∀ γ, IsWeaklyAutomorphic γ → Φ (cj γ) = (Φ γ).map fun x => -x
  inf : ∀ γ, IsWeaklyAutomorphic γ → HasIsobaricInfinitesimalCharacter₂ γ fun _ => (Φ γ).map (rA ℂ)
  zero : ∀ γ δ, IsWeaklyAutomorphic γ → IsWeaklyAutomorphic δ → ∃ S H U, HasMeromorphicFactorization S (IR GaussianRationalField (tn γ δ)) H U ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re < 1 →
    (((tR (Φ γ) (Φ δ)).count (0, -s) : ℕ) : ℕ∞) ≤ analyticOrderAt H s
def St_phi : Prop := St_euler → St_moves → ∃ Φ, ArchimedeanParameterRules Φ
structure Family (M : ℕ) (P₀ : Finset (Pl ℚ)) (σ : ℤ → Sys ℚ) : Prop where
  flat : ∀ a, Flat P₀ (M + 2) (σ a)
  pos : ∀ (X j : ℕ), ∀ v ∉ P₀, 0 ≤ ∑ a ∈ Finset.range X, ∑ a' ∈ Finset.range X, FunctorialLifts₂.ps j (σ (a - a') v)
  cusp : ∀ a ≠ 0, IsCuspidalSystemOfRank P₀ (M + 2) (σ a) ∧ ∃ L, HasIsobaricInfinitesimalCharacter₂ (σ a) L ∧ ∀ τ, M ≤ (L τ).count 0
  size : ∀ P ⊇ P₀, ∀ j ≥ 2, ∃ C : ℝ, ∀ a ≠ 0, ∃ Λ, IsEntirePartialLFunction₃ P (σ a) Λ ∧ ∀ y : ℝ, ‖Λ (1 / 2 - (j : ℕ) + y * I)‖ ≤ C * ((a : ℝ) ^ 2 * (1 + |y|) ^ (M + 2)) ^ j
def St_family : Prop := St_euler → St_unr → LocalFactorsProductInduction → AutomorphyOverRat → ∃ᶠ M in atTop, ∃ P₀ σ, Family M P₀ σ
def St_fejer : Prop := ∃ C₀ : ℝ, ∀ (P : Finset (Pl ℚ)) (N : ℕ), ∃ (E : ℕ → Sys ℚ → ℝ) (C : ℝ),
  (∀ J (ι : Type) (s : Finset ι) (α : ι → Sys ℚ), (∀ i ∈ s, Flat P N (α i)) → (∀ v ∉ P, ∀ j, 0 ≤ ∑ i ∈ s, FunctorialLifts₂.ps j (α i v)) → 0 ≤ ∑ i ∈ s, E J (α i)) ∧
  ∀ J ≥ 1, ∀ α, Flat P N α → E J α ≤ C * 3 ^ J ∧ ∀ Λ (M : ℕ) (B : ℝ), IsEntirePartialLFunction₃ P α Λ → (∀ s : ℂ, 1 / 2 < s.re → Λ s ≠ 0) → (M : ℕ∞) ≤ analyticOrderAt Λ (1 / 2) → 0 < B →
    (∀ s ∈ Metric.closedBall (3 : ℂ) 5, ‖Λ s‖ ≤ Real.exp B * ‖Λ 3‖) → E J α ≤ C₀ * B - M * (J - 1) / 2
def St_lines : Prop := ∀ (P : Finset (Pl ℚ)) (N d : ℕ) (C : ℝ), ∀ j ≥ (3 : ℝ), ∃ C' : ℝ, ∀ A ≥ (1 : ℝ), ∀ α Λ, Flat P N α → IsEntirePartialLFunction₃ P α Λ →
  (∀ x y : ℝ, |x| ≤ j → ‖Λ (x + y * I)‖ ≤ C * A * (1 + |y|) ^ d) → ∀ s ∈ Metric.closedBall (3 : ℂ) 5, ‖Λ s‖ ≤ C' * A ^ (5 / (j + 3)) * ‖Λ 3‖

end GeneralLinearForms.NoTransfers
