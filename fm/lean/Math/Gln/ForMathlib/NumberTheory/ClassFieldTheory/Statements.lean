import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Density.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.Frobenius.Defs
import Gln.ForMathlib.NumberTheory.ClassFieldTheory.IdealNorm

noncomputable section
namespace ClassFieldTheory
open NumberField AlgebraicNumberTheory
open scoped Classical IsMulCommutative

def ChebotarevStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (σ : Gal(L/K)),
    BoundedNearOne (fun s => primeSum (fun v : NonzeroPrime K => if Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ then 1 else 0) s
      - ((Nat.card {τ : Gal(L/K) // IsConj σ τ} : ℝ) / Nat.card Gal(L/K) * logPole s : ℝ)) ∧
    NumberField.Set.HasDirichletDensity {v : NonzeroPrime K | Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ IsFrobeniusAbove v σ}
      ((Nat.card {τ : Gal(L/K) // IsConj σ τ} : ℝ) / Nat.card Gal(L/K))

def ArtinReciprocityStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsAbelianGalois K L],
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m₀ ↔ ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m₀ ∣ m →
        (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ σ : Gal(L/K), IsFrobeniusAbove v σ ↔ σ = artinMap L (ofPrime v)) ∧
        (coprimeIdeals m).map (artinMap L) = ⊤ ∧ (artinMap L).ker ⊓ coprimeIdeals m = normGroup L m

def ExistenceStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K)) (H : Subgroup (IdealGroup K)),
    m ≠ ⊥ → rayIdeals m ≤ H → H ≤ coprimeIdeals m →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsAbelianGalois K L),
      (∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      (coprimeIdeals m).map (artinMap L) = ⊤ ∧ (artinMap L).ker ⊓ coprimeIdeals m = H ∧ normGroup L m ≤ H

def GaloisToHeckeStatement : Prop :=
  ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ),
    ∃ (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ), m ≠ ⊥ ∧ (∀ v : NonzeroPrime K, v.asIdeal ∣ m → ¬ Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal) ∧
      IsRayCharacter m χ ∧ ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m → ∀ σ : Gal(L/K), IsFrobeniusAbove v σ → ψ σ = χ v

def HeckeToGaloisStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : Ideal (𝓞 K)) (χ : NonzeroPrime K → ℂˣ), m ≠ ⊥ → IsRayCharacter m χ →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : IsGalois K L)
      (ψ : Gal(L/K) →* ℂˣ), ∀ v : NonzeroPrime K, ¬ v.asIdeal ∣ m →
        Algebra.IsUnramifiedIn (𝓞 L) v.asIdeal ∧ ∀ σ : Gal(L/K), IsFrobeniusAbove v σ → ψ σ = χ v

def KroneckerWeberStatement : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsAbelianGalois ℚ L],
    ∃ n : ℕ, 0 < n ∧ Nonempty (L →ₐ[ℚ] CyclotomicField n ℚ)

end ClassFieldTheory
