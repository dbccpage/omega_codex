import Mathlib

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

noncomputable def dividedPolynomial {K N : Type*} [Field K] [CommRing N] [Algebra K N]
    (F : K[X]) (x : N) : N[X] :=
  (F.map (algebraMap K N)) /ₘ (X - C x)

def dividedPolynomialRootIdentity : Prop :=
  ∀ (K N : Type) [Field K] [CommRing N] [IsDomain N] [Algebra K N] (F : K[X]) (x y : N),
    aeval x F = 0 → aeval y F = 0 →
    ∑ i ∈ Finset.range F.natDegree, (dividedPolynomial F x).coeff i * y ^ i =
      if y = x then (F.map (algebraMap K N)).derivative.eval x else 0

def dividedPolynomialGaloisIdentity : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (x : N), IsIntegral K x →
    ∀ σ : N ≃ₐ[K] N,
      ∑ i ∈ Finset.range (minpoly K x).natDegree, (dividedPolynomial (minpoly K x) x).coeff i * σ x ^ i =
        if σ x = x then ((minpoly K x).map (algebraMap K N)).derivative.eval x else 0

def dividedPolynomialCoeffMem : Prop :=
  ∀ (K N : Type) [Field K] [CommRing N] [Algebra K N] (R : Subring N) (F : K[X]) (x : N),
    (∀ i, algebraMap K N (F.coeff i) ∈ R) → x ∈ R → ∀ i, (dividedPolynomial F x).coeff i ∈ R

def hasTraceIdentity {K N : Type*} [Field K] [Field N] [Algebra K N] (R : Set N)
    (D S : (N ≃ₐ[K] N) → Prop) (d : N) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → N), (∀ i, a i ∈ R ∧ b i ∈ R) ∧
    ∀ σ, D σ → ∑ i, a i * σ (b i) = if S σ then d else 0

def traceIdentityTower : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (R : Subring N)
    (S : (N ≃ₐ[K] N) → Prop) (d d' : N), S 1 →
    hasTraceIdentity (K := K) (R : Set N) (fun _ => True) S d →
    hasTraceIdentity (K := K) (R : Set N) S (fun σ => σ = 1) d' →
    hasTraceIdentity (K := K) (R : Set N) (fun _ => True) (fun σ => σ = 1) (d * d')

def isRootClosedConstantSet {N : Type*} [Field N] (p : ℕ) (v : AddValuation N (WithTop ℝ)) (C : Set N) :
    Prop :=
  (∀ c ∈ C, ∀ n : ℕ, 0 < n → ∃ d ∈ C, d ^ n = c) ∧ (∃ ζ ∈ C, IsPrimitiveRoot ζ p) ∧ (∀ q : ℚ, ∃ c ∈ C, v c = ((q : ℝ) : WithTop ℝ)) ∧
    v (p : N) = ((1 : ℝ) : WithTop ℝ)

def integralIsPthPowerMod {N : Type*} [Field N] (p : ℕ) (v : AddValuation N (WithTop ℝ)) (K : Set N)
    (δ : ℝ) : Prop :=
  ∀ a ∈ K, 0 ≤ v a → ∃ y ∈ K, 0 ≤ v y ∧ ((δ : ℝ) : WithTop ℝ) ≤ v (a - y ^ p)

def hasConstValuesAndPthPowersMod {N : Type*} [Field N] (p : ℕ) (v : AddValuation N (WithTop ℝ)) (C K : Set N) :
    Prop :=
  (∀ x ∈ K, x ≠ 0 → ∃ c ∈ C, v c = v x) ∧ ∃ δ : ℝ, 0 < δ ∧ integralIsPthPowerMod p v K δ

def inertiaIsPGroup : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (p : ℕ) [Fact p.Prime]
    (v : AddValuation N (WithTop ℝ)) (C : Set N),
    C ⊆ Set.range (algebraMap K N) → (∀ x : N, x ≠ 0 → ∃ c ∈ C, v c = v x) →
    0 < v (p : N) → ∀ σ : N ≃ₐ[K] N, IsOfFinOrder σ → (∀ x, v (σ x) = v x) →
    (∀ w, 0 ≤ v w → 0 < v (σ w - w)) → ∃ k : ℕ, orderOf σ = p ^ k

def almostPurityUnramifiedStep : Prop :=
  ∀ (N : Type) [Field N] (p : ℕ) [Fact p.Prime] (v : AddValuation N (WithTop ℝ))
    (K L : Subfield N) (F : N[X]) (x : N), K ≤ L → x ∈ L → 0 ≤ v x → 0 < v (p : N) →
    F.Monic → (∀ i, F.coeff i ∈ K ∧ 0 ≤ v (F.coeff i)) → F.eval x = 0 →
    v (F.derivative.eval x) = 0 →
    (∀ z ∈ L, 0 ≤ v z → ∃ f : N[X], (∀ i, f.coeff i ∈ K ∧ 0 ≤ v (f.coeff i)) ∧ z = f.eval x) →
    (∃ δ : ℝ, 0 < δ ∧ integralIsPthPowerMod p v (K : Set N) δ) →
    ∃ δ : ℝ, 0 < δ ∧ integralIsPthPowerMod p v (L : Set N) δ

def almostPurityKummerStep : Prop :=
  ∀ (N : Type) [Field N] [CharZero N] (p : ℕ) [Fact p.Prime] (v : AddValuation N (WithTop ℝ))
    (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N] (y : N),
    isRootClosedConstantSet p v (C : Set N) → C ≤ K → (∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) →
    y ^ p ∈ K → y ∉ K →
    hasConstValuesAndPthPowersMod p v (C : Set N) (K : Set N) →
    hasConstValuesAndPthPowersMod p v (C : Set N) ((IntermediateField.adjoin K {y} : IntermediateField K N) : Set N) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x : N, ∃ c ∈ C, v c < ((ε : ℝ) : WithTop ℝ) ∧ 0 ≤ v x ∧
      IntermediateField.adjoin K {x} = IntermediateField.adjoin K {y} ∧
      (∀ i, 0 ≤ v (algebraMap K N ((minpoly K x).coeff i))) ∧
      ∃ u : N, v u = 0 ∧ ((minpoly K x).map (algebraMap K N)).derivative.eval x = c * u

def almostPurityLemma : Prop :=
  ∀ (N : Type) [Field N] [CharZero N] (p : ℕ) [Fact p.Prime] (v : AddValuation N (WithTop ℝ))
    (C K : Subfield N) [FiniteDimensional K N] [IsGalois K N],
    isRootClosedConstantSet p v (C : Set N) → C ≤ K → (∀ σ : N ≃ₐ[K] N, ∀ z, v (σ z) = v z) →
    hasConstValuesAndPthPowersMod p v (C : Set N) (K : Set N) →
    hasConstValuesAndPthPowersMod p v (C : Set N) Set.univ ∧
      ∀ ε : ℝ, 0 < ε → ∃ c ∈ C, v c < ((ε : ℝ) : WithTop ℝ) ∧
        hasTraceIdentity {z : N | 0 ≤ v z} (fun _ : N ≃ₐ[K] N => True) (fun σ => σ = 1) c

def almostPurityTraceConsequence : Prop :=
  ∀ (K N : Type) [Field K] [Field N] [Algebra K N] (v : AddValuation N (WithTop ℝ))
    (n : ℕ) (a b : Fin n → N) (c : N), c ≠ 0 → (∀ i, 0 ≤ v (a i)) →
    (∀ σ : N ≃ₐ[K] N, ∑ i, a i * σ (b i) = if σ = 1 then c else 0) →
    ∀ H : Finset (N ≃ₐ[K] N), 1 ∈ H → ∃ i, v (∑ σ ∈ H, σ (b i)) ≤ v c

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
