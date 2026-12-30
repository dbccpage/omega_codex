import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Defs

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Converse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)
open GeneralLinearForms.Local (sm)

abbrev Terms := Nat.Primes → ℕ+ → ℂ
def EulerProductOfTerms (u : Terms) (s : ℂ) : ℂ := exp (∑' x : Nat.Primes × ℕ+, u x.1 x.2 / (x.2 : ℕ) * ((x.1 : ℕ) : ℂ) ^ (-((x.2 : ℕ) * s)))
def IsSmall (u : Terms) : Prop := (∃ D : ℝ, ∀ p j, ‖u p j‖ ≤ D * √((p : ℕ) : ℝ) ^ (j : ℕ)) ∧
  ∀ p : Nat.Primes, ∃ A B : Multiset ℂ, (∀ z ∈ A + B, ‖z‖ ^ 2 < (p : ℕ)) ∧ ∀ j : ℕ+, u p j = ps j A - ps j B
def NoZerosOrPolesAtLargeHeight (h : ℂ → ℂ) : Prop := Meromorphic h ∧ ∃ T : ℝ, ∀ s : ℂ, T < |s.im| → meromorphicOrderAt h s = 0
def HasFunctionalEquation₂ (u u' : Terms) (h : ℂ → ℂ) : Prop := IsSmall u ∧ IsSmall u' ∧ NoZerosOrPolesAtLargeHeight h ∧ ∃ L L' : ℂ → ℂ, Meromorphic L ∧ Meromorphic L' ∧
  (∀ s : ℂ, 2 < s.re → L s = EulerProductOfTerms u s ∧ L' s = EulerProductOfTerms u' s) ∧ (fun s => L (1 - s)) =ᶠ[codiscrete ℂ] h * L'
def IsEnt (u : Terms) (Λ : ℂ → ℂ) : Prop := Differentiable ℂ Λ ∧ (∀ s : ℂ, 2 < s.re → Λ s = EulerProductOfTerms u s) ∧
  ∀ a : ℝ, ∃ (C : ℝ) (n : ℕ), ∀ s : ℂ, |s.re| ≤ a → ‖Λ s‖ ≤ C * (1 + |s.im|) ^ n
def HasEntireContinuation (u : Terms) : Prop := ∃ Λ, IsEnt u Λ
def dirichletCharacterTerms {m : ℕ} (χ : DirichletCharacter ℂ m) : Terms := fun p j => χ (p : ℕ) ^ (j : ℕ)
def legendre (ℓ : ℕ) : Terms := fun p j => (jacobiSym (p : ℕ) ℓ : ℂ) ^ (j : ℕ)
def Within (S : Finset Nat.Primes) (m : ℕ) : Prop := m ≠ 0 ∧ ∀ p : Nat.Primes, (p : ℕ) ∣ m → p ∈ S
def IsRoot (k K : Type) [Field k] [Field K] [Algebra k K] (ℓ : ℕ) : Prop := Module.finrank k K = 2 ∧ ∃ z : K, z ^ 2 = -ℓ ∧ z ∉ Set.range (algebraMap k K)
open Weights.Statement in
def HasGalois {K : Type} [Field K] [NumberField K] (α : Sys K) : Prop := ∃ (n : ℕ) (M : Type) (_ : Field M) (_ : NumberField M) (Q : Pl K → Polynomial M)
  (ρ : Reps 2 K M n) (e : M →+* ℂ) (w : ℕ), IsSystem Q ρ ∧ ∀ᶠ v in cofinite, rootsIn e (Q v) = (α v).map fun z : ℂ => z * (√(ResidueFieldSize v) ^ w : ℝ)
def pairs {d : ℕ} (t : Fin d → ℝ) (x : ℕ) : Multiset ℂ := ∑ i, {(x : ℂ) ^ (t i * I), (x : ℂ) ^ (-(t i * I))}

structure Twists (d : ℕ) (S : Finset Nat.Primes) (k : Type) [Field k] [NumberField k] : Type 1 where
  T : Type
  α : T → Sys k
  (u u' : T → Terms)
  C : T → ℝ
  ε : T → ℂ
  pos (τ) : 0 < C τ ∧ ε τ ≠ 0
  zero (τ) : ∀ p ∈ S, u τ p = 0 ∧ u' τ p = 0
  form (τ) : (∃ f : Form k, ∀ᶠ v in cofinite, Sat v f.φ (α τ v)) ∧ ∀ᶠ p in cofinite, ∀ j : ℕ+, u τ p j = sm (α τ) p j ∧ u' τ p j = u τ p j ∧ conj (u τ p j) = u τ p j
  pure (τ) : HasGalois (α τ) ∨ ∃ M > 0, 8 ∣ M ∧ ∀ ℓ : ℕ, ℓ.Prime → M ∣ ℓ + 1 → ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra k K), IsRoot k K ℓ ∧ HasGalois (res K (α τ))
  fe : ∃ g : ℂ → ℂ, ∀ τ, HasFunctionalEquation₂ (u τ) (u' τ) fun s => ε τ * g s * (C τ : ℂ) ^ s
  twist (m) (χ : DirichletCharacter ℂ m) : Within S m → ∃ g : ℂ → ℂ, ∀ τ, ∃ c : ℂ, HasFunctionalEquation₂ (dirichletCharacterTerms χ * u τ) (star (dirichletCharacterTerms χ) * u' τ) fun s => c * g s * (C τ : ℂ) ^ s
  converse (t : ℕ → Fin d → ℝ) (g : ℂ → ℂ) : letI a : Terms := fun p j => ps j (pairs (t p) p)
    (∀ τ, ∃ Λ, IsEnt (a * u τ) Λ ∧ ∀ s : ℂ, 3 ≤ s.re → Λ (1 - s) = g s * (ε τ * (C τ : ℂ) ^ s) ^ (2 * d) * EulerProductOfTerms (a * u' τ) s) →
    ∃ Y : RealIsobaricSum k, ∀ᶠ v : Pl k in cofinite, Y.HasIsobaricSatakeParameters v (pairs (t (Ideal.absNorm v.asIdeal).minFac) (Ideal.absNorm v.asIdeal))
def TwistedConverseTheorem : Prop := ∀ d ≥ 1, ∀ S : Finset Nat.Primes, Within S 6 → ∃ (k : Type) (_ : Field k) (_ : NumberField k), Module.finrank ℚ k = 4 ∧
  (∀ p ∈ S, ∀ v : Pl ℚ, ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal → Descent.Splits k v) ∧ Nonempty (Twists d S k)

def PotentialOfConverseAndTransfers : Prop := TwistedConverseTheorem → Descent.RationalInductionAndBaseChange → Descent.Potential

end GeneralLinearForms.Converse
