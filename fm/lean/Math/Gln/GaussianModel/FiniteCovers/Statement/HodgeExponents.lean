import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCovers
import Gln.GaussianModel.FiniteCovers.Statement.AlgebraicCuspForms
import Mathlib.NumberTheory.NumberField.CMField

namespace FiniteCoverTheory.Statement.Covers
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory Filter NumberField
open QuaternionForms (WeilReal)
open scoped AdeleRing ComplexConjugate Classical

section
variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {F : Type} [Field F] [NumberField F] {d : ℕ}
  (Λ : Labels N F) (ι : WeilReal →ₜ* Z)

noncomputable def localAdele (τ : F →+* ℂ) (u : ℂ) : 𝔸[F] :=
  1 + infiniteAdele (atEmbedding τ ((if ComplexEmbedding.IsReal τ then u * conj u else u) - 1))

def HasLabel (g : Z) (τ : F →+* ℂ) : Prop := ∀ (η : Ideles.Class F →ₜ* Circle) χ,
  (HasEigenvalues (d := 1) Λ χ fun v => {(η (Ideles.primeClass v) : ℂ)}) →
    ∀ (u : ℂˣ) x (y : Ideles.Idele F), x.1 = g * ι (toWeil u) * g⁻¹ → y.1 = localAdele τ u → (χ x).1.trace = (η y : ℂ)⁻¹

def HasExponentsAt (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ) (a : ℕ) (τ : F →+* ℂ) (h : Multiset ℕ) : Prop :=
  (∀ n ∈ h, n ≤ a) ∧ ∀ g (u : ℂˣ) x, HasLabel Λ ι g τ → x.1 = g * ι (toWeil u) * g⁻¹ →
    ‖u.1‖ ^ a * (ρ x).1.trace = (h.map fun n => u.1 ^ n * conj u.1 ^ (a - n)).sum

end

def Labelled : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F),
  (∀ g, ∃! τ, HasLabel Λ ι g τ) ∧ (∀ τ, ∃ g, HasLabel Λ ι g τ) ∧ ∀ (d a : ℕ) ρ τ, HasWeight (d := d) ι ρ a → ∃! h, HasExponentsAt Λ ι ρ a τ h

def Divisible : Prop := Always fun Z N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ (m : (F →+* ℂ) → ℕ),
  (∀ τ, ∃ h, HasExponentsAt (d := d) Λ ι ρ a τ h ∧ ∀ n ∈ h, m τ ≤ n) →
    ∃ H : OpenSubgroup Z, H.1 ≤ Λ.group ∧ (∃ᶠ p in cofinite, ∃ θ ∈ H, IsFrobenius N p θ) ∧
      ∀ᶠ p : Nat.Primes in cofinite, ∀ θ : Λ.group, θ.1 ∈ H → IsFrobenius N p θ → ∃ v, ∃ x : 𝓞 F, Λ.IsFrob v θ ∧ v.asIdeal = .span {x} ∧
        IsIntegral ℤ ((√p : ℂ) ^ a * (ρ θ).1.trace / ∏ τ : F →+* ℂ, τ x ^ m τ)

def ConjugateExponents : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ ρ' α α' (σ : ℂ ≃+* ℂ),
  HasWeight (d := d) ι ρ a → HasEigenvalues Λ ρ α → HasEigenvalues (d := d) Λ ρ' α' →
    (∀ᶠ v in cofinite, polynomial α' a v = (polynomial α a v).map σ) →
      ∀ τ h, HasExponentsAt Λ ι ρ a τ h → HasExponentsAt Λ ι ρ' a (.comp σ τ) h

def EqualExponents : Prop := Always fun _ N ι => ∀ (F : Type) [Field F] [NumberField F] (Λ : Labels N F) (d a : ℕ) ρ (τ τ' : F →+* ℂ) h,
  HasWeight (d := d) ι ρ a → (∀ K : Subfield F, IsTotallyReal K ∨ IsCMField K → ∀ x ∈ K, τ x = τ' x) →
    HasExponentsAt Λ ι ρ a τ h → HasExponentsAt Λ ι ρ a τ' h

end FiniteCoverTheory.Statement.Covers
