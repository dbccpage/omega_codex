import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Varieties.FrobeniusPointCounts
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Parameters.ReciprocityStatement

open NumberField Filter RamanujanSelberg Matrix
open GeneralLinearForms.SatakeSystemBackground (eulerFactorPolynomial)
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.MainStatements₂.Varieties
open Recip Variety
variable {K : Type} [Field K] [NumberField K] {ℓ : ℕ} [Fact ℓ.Prime] (X : Variety K)

def betti (τ : K →+* ℂ) (j : ℕ) : ℕ := Module.finrank ℂ (DeRham.cohomology (X.cone τ) j)
def hodge (τ : K →+* ℂ) (j a : ℕ) : ℕ := Module.finrank ℂ (DeRham.piece (X.cone τ) j a)

def IsCohomology {b : ℕ → ℕ} (j : PadicAlgCl ℓ ≃+* ℂ) (H : ∀ i, Adic K ℓ (b i)) : Prop :=
  (∀ i ≤ 2 * X.d, Unramified (H i)) ∧ ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ →
    (∀ i ≤ 2 * X.d, ∀ z ∈ ((H i σ⁻¹).val.charpoly.map (j : PadicAlgCl ℓ →+* ℂ)).roots, ‖z‖ ^ 2 = q v ^ i) ∧
    ∀ (F : Type) [Field F] [Finite F] (φ : 𝓞 K →+* F) (m : ℕ), RingHom.ker φ = v.asIdeal → Nat.card F = Ideal.absNorm v.asIdeal ^ m →
      ((X.points φ).ncard : PadicAlgCl ℓ) = ∑ i ∈ Finset.range (2 * X.d + 1), (-1) ^ i * (H i (σ⁻¹ ^ m)).val.trace
def FromGeometry {n : ℕ} (r : Adic K ℓ n) : Prop := ∃ (X : Variety K) (j : PadicAlgCl ℓ ≃+* ℂ) (b : ℕ → ℕ) (H : ∀ i, Adic K ℓ (b i)) (i : ℕ) (m : ℤ) (t : Adic K ℓ (b i)),
  IsCohomology X j H ∧ i ≤ 2 * X.d ∧ IsTateTwist m (H i) t ∧ Subquotient r t

structure InDegree (α : Pl K → ℕ → Multiset ℂ) (i : ℕ) : Prop where
  unique (α') : X.Counts α' → ∀ᶠ v in cofinite, α' v i = α v i
  card (τ) : ∀ᶠ v in cofinite, (α v i).card = betti X τ i
  compatible : ∃ (b : ℕ) (f : Pl K → Polynomial ℤ), (∀ᶠ v in cofinite, (f v).map (Int.castRingHom ℂ) = monic (α v i)) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ r : Adic K ℓ b, ∀ᶠ v in cofinite, HasPolynomial r v ((f v).map (Int.castRingHom _))
  adic (ℓ : ℕ) [Fact ℓ.Prime] (j₀) (b : ℕ → ℕ) (H : ∀ i, Adic K ℓ (b i)) : IsCohomology X j₀ H → Arithmetic (H i) ∧ ∀ j : PadicAlgCl ℓ ≃+* ℂ, PureOf j (H i) (-i) (normalised α i) ∧
    ∀ᶠ v in cofinite, ∀ σ, IsFrobenius v σ → ∀ x : PadicAlgCl ℓ, j (1 - x • (H i σ⁻¹).val).det = eulerFactorPolynomial (α v i) (j x)
  pole : ∃ n, HasPole (normalised α i) n ∧ (Odd i → n = 0) ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j) (b : ℕ → ℕ) (H : ∀ i, Adic K ℓ (b i)), IsCohomology X j H →
    tateRank (H i) (-i) ≤ n ∧ (Semisimple (fun σ => (H i σ).val) → n = tateRank (H i) (-i))

def pointsOver (F : Type) [Field F] : Set ((𝓞 K →+* F) × Projectivization F (Fin (X.d + X.c + 1) → F)) := {x | x.2 ∈ X.points x.1}
def CountsOver (N : ℕ) (α : ℕ → ℕ → Multiset ℂ) : Prop := ∀ p ≥ N, p.Prime → (∀ i, ∀ a ∈ α i p, ‖a‖ ^ 2 = p ^ i) ∧
  ∀ (F : Type) [Field F] [Finite F] (m : ℕ), Nat.card F = p ^ m → ((pointsOver X F).ncard : ℂ) = ∑ i ∈ Finset.range (2 * X.d + 1), (-1) ^ i * powerSum m (α i p)
def HasseWeil (i : ℕ) (a : ℕ → Multiset ℂ) : Prop := ∃ P : Isobaric ℚ, (∀ᶠ v in cofinite, ∀ p : ℕ, q v = p → P.roots v = (a p).map fun z : ℂ => z / (√p ^ i : ℝ)) ∧
  (∃ μ T Λ, IsCompletion P μ T Λ) ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ ∀ μ T Λ, IsCompletion P μ T Λ → ∀ s, Λ s = ε * conj (Λ (1 - conj s))

variable (K) in
structure Over : Prop where
  weil (X : Variety K) : ∃ α, X.Counts α
  hodge (X : Variety K) (τ) : ∀ j ≤ 2 * X.d, FiniteDimensional ℂ (DeRham.cohomology (X.cone τ) j) ∧ (DeRham.cohomology (X.cone τ) j = ⨆ a, DeRham.piece (X.cone τ) j a) ∧
    betti X τ j = ∑ a ∈ Finset.range (j + 1), hodge X τ j a ∧ ∀ a ≤ j, hodge X τ j (j - a) = hodge X τ j a
  cohomology (X : Variety K) (ℓ : ℕ) [Fact ℓ.Prime] : ∃ (b : ℕ → ℕ) (H : ∀ i, Adic K ℓ (b i)), (∀ i ≤ 2 * X.d, Semisimple fun σ => (H i σ).val) ∧ ∀ j, IsCohomology X j H
  degrees (X : Variety K) (α) : X.Counts α → ∀ i ≤ 2 * X.d, InDegree X α i
  geometry (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (r : Adic K ℓ n) : FromGeometry r → Arithmetic r ∧ ∃ w, ∀ j, ∃ a, PureOf j r w a
  hasseWeil (X : Variety K) : (∃ N α, CountsOver X N α) ∧ ∀ N α, CountsOver X N α → ∀ i ≤ 2 * X.d, HasseWeil i (α i)
  satoTate (J : Type) [Fintype J] (a : J → Pl K → Multiset ℂ) : (∀ i, OfVariety (a i)) → ∃ (n : J → ℕ) (Γ : Subgroup (∀ i, ComplexUnitaryGroup₂ (n i))), CompactSpace Γ ∧
    ∃ g : Pl K → Γ, (∀ᶠ v in cofinite, ∀ i, unitaryMatrixEigenvalues ((g v).val i) = a i v) ∧ Equidistributed g

structure Free : Prop where
  fields (K : Type) [Field K] [NumberField K] : Over K

structure OnGood (𝒢 : FieldClass) (K : Type) [Field K] [NumberField K] : Prop where
  weight (X : Variety K) (P) : X.IsAutomorphic P → ∀ i ≤ 2 * X.d, ∀ π ∈ P i, Algebraic {π} i
  selfDual (X : Variety K) (P) : X.IsAutomorphic P → ∀ i ≤ 2 * X.d, dual (P i) = P i
  form (X : Variety K) (P α) : X.IsAutomorphic P → X.Counts α → ∀ i ≤ 2 * X.d, IsFormOf (-i) (normalised α i) (P i)
  geometry (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) (n : ℕ) (r : Adic K ℓ n) : FromGeometry r → ∃ w a P, PureOf j r w a ∧ IsFormOf w a P

end GeneralLinearForms.MainStatements₂.Varieties
