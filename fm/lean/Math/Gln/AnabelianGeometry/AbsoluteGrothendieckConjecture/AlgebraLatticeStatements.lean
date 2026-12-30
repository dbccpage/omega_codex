import Mathlib

open Matrix Polynomial

namespace AbsoluteGrothendieck

def cartanLemmaCoordinates : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] (n : ℕ) (d : Fin (n + 1) → Derivation ℚ E E)
    (θ : Fin (n + 1) → E) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E),
    (∀ i j, d i (θ j) = if i = j then 1 else 0) →
    (∀ k, ∑ j, θ j * M j k = 0) →
    (∀ i j k, d i (M j k) = d k (M j i)) →
    M.IsSymm

def closedFormsLinearRelationStatement : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] (n : ℕ) (d : Fin (n + 1) → Derivation ℚ E E)
    (θ : Fin (n + 1) → E) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) E),
    (∀ i j, d i (θ j) = if i = j then 1 else 0) →
    (∀ k, ∑ j, θ j * M j k = 0) →
    (∀ i j k, d i (M j k) = d k (M j i)) →
    M ≠ 0 →
    (∀ i j k l, M i k * M j l - M i l * M j k = 0) →
    (∃ ρ : E, ∃ y : Fin (n + 1) → E, ρ ≠ 0 ∧ y ≠ 0 ∧ (∀ j k, M j k = ρ * y j * y k) ∧
        ∑ j, θ j * y j = 0) ∧
    (∀ (ρ : E) (y : Fin (n + 1) → E), ρ ≠ 0 → (∀ j k, M j k = ρ * y j * y k) → y 0 = 1 →
        (∀ i j k, d i (y j) * y k = d k (y j) * y i) ∧ ∃ i j, d i (y j) ≠ 0)

def cartanHypothesesSatisfiable : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (d : Fin 2 → Derivation ℚ E E)
    (θ : Fin 2 → E) (M : Matrix (Fin 2) (Fin 2) E),
    (∀ i j, d i (θ j) = if i = j then 1 else 0) ∧
    (∀ k, ∑ j, θ j * M j k = 0) ∧
    (∀ i j k, d i (M j k) = d k (M j i)) ∧
    M ≠ 0 ∧
    (∀ i j k l, M i k * M j l - M i l * M j k = 0)

def magnusKoszulPairNotRegular : Prop :=
  ∀ (R T : Type) [CommRing R] [IsDomain R] [AddCommGroup T] [Module R T]
    (f₁ f₂ : R) (I : Ideal R) (d : T →ₗ[R] R) (m₁ m₂ : T),
    RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂] → f₁ ≠ 0 → I ≠ ⊤ → (∀ t, d t ∈ I) →
    d m₁ = f₁ → d m₂ = f₂ → f₁ • m₂ = f₂ • m₁ → False

def coprimeWeaklyRegularFree : Prop :=
  ∀ (R T : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [AddCommGroup T] [Module R T] [Module.Free R T] (f₁ f₂ : R),
    f₁ ≠ 0 → f₂ ≠ 0 → IsRelPrime f₁ f₂ →
    RingTheory.Sequence.IsWeaklyRegular T [f₁, f₂]

def regularSequenceSatisfiable : Prop :=
  ∃ (f₁ f₂ : MvPolynomial (Fin 2) ℚ),
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) ℚ) [f₁, f₂]

def isotropyStatement : Prop :=
  ∀ (k : Type) [Field k] (X : Type) [Fintype X] [DecidableEq X]
    (N N' : Type) [AddCommGroup N] [Module k N] [AddCommGroup N'] [Module k N']
    [FiniteDimensional k N] [FiniteDimensional k N']
    (Nx : X → Submodule k N) (Nx' : X → Submodule k N') (b : N →ₗ[k] N' →ₗ[k] k)
    (K : Submodule k N) (K' : Submodule k N'),
    DirectSum.IsInternal Nx → DirectSum.IsInternal Nx' →
    (∀ n, (∀ n', b n n' = 0) → n = 0) → (∀ n', (∀ n, b n n' = 0) → n' = 0) →
    (∀ x y, x ≠ y → ∀ n ∈ Nx x, ∀ n' ∈ Nx' y, b n n' = 0) →
    K = (⨆ x, K ⊓ Nx x) → K' = (⨆ x, K' ⊓ Nx' x) →
    (∀ n, (∀ n' ∈ K', b n n' = 0) → n ∈ K) →
    ∀ x, Module.finrank k (Nx x) = 1 → Module.finrank k (Nx' x) = 1 → K' ⊓ Nx' x = ⊥ →
      Nx x ≤ K

def mahlerCoeffsOfPeriodic : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ) (f : ℤ_[p] → ℤ_[p]),
    (∀ x, f (x + (p : ℤ_[p]) ^ k) = f x) →
    ∀ n : ℕ, (p : ℤ_[p]) ^ (n / p ^ k) ∣ (fwdDiff 1)^[n] f 0

def wittFrobeniusTwistsSurjective : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
    Function.Surjective (fun x : WittVector p k => x - WittVector.frobenius x) ∧
    (∀ j : ℕ, 1 ≤ j → Function.Bijective
        (fun x : WittVector p k => x - (p : WittVector p k) ^ j * WittVector.frobenius x)) ∧
    Function.Bijective
      (fun x : WittVector p k => (p : WittVector p k) * x - WittVector.frobenius x)

def wittKerOneSubFrobenius : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (x : WittVector p k),
    WittVector.frobenius x = x ↔
      x ∈ Set.range (WittVector.map (ZMod.castHom (dvd_refl p) k))

section Gauss

variable {F : Type} [NontriviallyNormedField F]

noncomputable def abGaussP (q : F[X]) : NNReal := q.support.sup (fun i => ‖q.coeff i‖₊)

noncomputable def abGaussR (f : RatFunc F) : NNReal := abGaussP f.num / abGaussP f.denom

end Gauss

def polynomialMatrixLatticeLemma : Prop :=
  ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (m : ℕ) (g : Matrix (Fin m) (Fin m) (RatFunc F)), g.det ≠ 0 →
    ∃ e : Matrix (Fin m) (Fin m) F[X],
      (∀ i j, abGaussR ((g⁻¹ * e.map (algebraMap F[X] (RatFunc F))) i j) ≤ 1) ∧
      abGaussR (g⁻¹ * e.map (algebraMap F[X] (RatFunc F))).det = 1 ∧
      ∃ c : F, c ≠ 0 ∧ ∃ h : F[X], abGaussP h < 1 ∧ e.det = C c * (1 + h)

end AbsoluteGrothendieck
