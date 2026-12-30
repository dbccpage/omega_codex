import Mathlib

namespace MD.ValuationDeterminants

open Matrix

def spanOrders {I F : Type*} [LinearOrder I] [Field F] {M : ℕ} (h : Fin M → I → F) : Set I :=
  {ν | ∃ g ∈ Submodule.span F (Set.range h), g ν ≠ 0 ∧ ∀ μ, μ < ν → g μ = 0}

def evalMat {I F : Type*} {M : ℕ} (h : Fin M → I → F) (ν : Fin M → I) :
    Matrix (Fin M) (Fin M) F :=
  Matrix.of fun i j => h j (ν i)

def topLeft {F : Type*} {M r0 : ℕ} (hr : r0 ≤ M) (Y : Matrix (Fin M) (Fin M) F) :
    Matrix (Fin r0) (Fin r0) F :=
  Y.submatrix (Fin.castLE hr) (Fin.castLE hr)

def tailIdx (M r0 : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i => r0 ≤ i.val

def SmithFormRankLemma : Prop :=
  ∀ (R F : Type) [CommRing R] [Field F] [Algebra R F], Function.Injective (algebraMap R F) →
    ∀ (M r : ℕ) (x : R) (B C : Matrix (Fin M) (Fin M) R),
      (B.map (algebraMap R F)).rank ≤ r → x ^ (M - r) ∣ (B + x • C).det

def TopD0abs : Prop :=
  ∀ (F : Type) [Field F] (abv : AbsoluteValue F ℝ), IsNonarchimedean (⇑abv) →
    ∀ (M r : ℕ) (x : F) (B C : Matrix (Fin M) (Fin M) F),
      (∀ i j, abv (B i j) ≤ 1) → (∀ i j, abv (C i j) ≤ 1) → abv x ≤ 1 → B.rank ≤ r →
      abv (B + x • C).det ≤ abv x ^ (M - r)

def SpanOrdersEnumeration : Prop :=
  ∀ (I F : Type) [LinearOrder I] [WellFoundedLT I] [Field F] (M : ℕ) (h : Fin M → I → F),
    LinearIndependent F h →
      (∃ ν : Fin M → I, StrictMono ν ∧ Set.range ν = spanOrders h) ∧
      ∀ ν : Fin M → I, StrictMono ν → Set.range ν = spanOrders h →
        (evalMat h ν).det ≠ 0 ∧
        ∀ (i : Fin M) (g : I → F), g ∈ Submodule.span F (Set.range h) →
          (∀ j : Fin M, j < i → g (ν j) = 0) → ∀ μ, μ < ν i → g μ = 0

def TriangularDeterminantBound : Prop :=
  ∀ (F : Type) [Field F] (abv : AbsoluteValue F ℝ), IsNonarchimedean (⇑abv) →
    ∀ (M r0 : ℕ) (hr : r0 ≤ M) (X : Matrix (Fin M) (Fin M) F) (β : ℝ) (ε : Fin M → ℝ),
      (∀ c : Matrix (Fin M) (Fin M) F, (∀ a b, abv (c a b) ≤ 1) →
        abv (topLeft hr (X * c)).det ≤ β) →
      (∀ i : Fin M, r0 ≤ i.val → ∀ c : Fin M → F, (∀ a, abv (c a) ≤ 1) →
        (∀ j : Fin M, j < i → (X *ᵥ c) j = 0) → abv ((X *ᵥ c) i) ≤ ε i) →
      abv X.det ≤ β * ∏ i ∈ tailIdx M r0, ε i

def TriangularSeriesBound : Prop :=
  ∀ (I F : Type) [LinearOrder I] [WellFoundedLT I] [Field F] (abv : AbsoluteValue F ℝ),
    IsNonarchimedean (⇑abv) →
    ∀ (M r0 : ℕ) (hr : r0 ≤ M) (h : Fin M → I → F) (ν : Fin M → I),
      LinearIndependent F h → StrictMono ν → Set.range ν = spanOrders h →
      ∀ (β : ℝ) (ε : Fin M → ℝ),
        (∀ c : Matrix (Fin M) (Fin M) F, (∀ a b, abv (c a b) ≤ 1) →
          abv (topLeft hr (evalMat h ν * c)).det ≤ β) →
        (∀ i : Fin M, r0 ≤ i.val → ∀ c : Fin M → F, (∀ a, abv (c a) ≤ 1) →
          (∀ μ, μ < ν i → ∑ a, c a * h a μ = 0) → abv (∑ a, c a * h a (ν i)) ≤ ε i) →
        abv (evalMat h ν).det ≤ β * ∏ i ∈ tailIdx M r0, ε i

def AdjugateColumnVector : Prop :=
  ∀ (F : Type) [Field F] (abv : AbsoluteValue F ℝ), IsNonarchimedean (⇑abv) →
    ∀ (M : ℕ) (X : Matrix (Fin (M + 1)) (Fin (M + 1)) F), (∀ i j, abv (X i j) ≤ 1) →
      ∃ c : Fin (M + 1) → F, (∀ a, abv (c a) ≤ 1) ∧
        (∀ j : Fin (M + 1), j < Fin.last M → (X *ᵥ c) j = 0) ∧ (X *ᵥ c) (Fin.last M) = X.det

def DeterminantOrderBound : Prop :=
  ∀ (I F : Type) [LinearOrder I] [WellFoundedLT I] [Field F] (abv : AbsoluteValue F ℝ),
    IsNonarchimedean (⇑abv) →
    ∀ (et : I → ℝ), Monotone et →
    ∀ (M : ℕ) (h : Fin (M + 1) → I → F) (ν : Fin (M + 1) → I),
      LinearIndependent F h → (∀ a μ, abv (h a μ) ≤ 1) →
      StrictMono ν → Set.range ν = spanOrders h →
    ∀ (l : F), abv l < 1 →
    ∀ (k r : ℕ) (Zk : ℝ) (c : I → F) (AA : Submodule F (I → F)) (A : Fin (M + 1) → I → F),
      FiniteDimensional F AA → Module.finrank F AA ≤ r →
      (∀ μ, abv (c μ) = 1) → (∀ a, A a ∈ AA) → (∀ a μ, abv (A a μ) ≤ 1) →
      (∀ a μ, abv (h a μ - c μ * A a μ) ≤ abv l ^ k) →
      (∀ g ∈ AA, g ≠ 0 → ∃ ν0 : I, et ν0 ≤ Zk ∧ ∀ μ, abv (g μ) ≤ abv (g ν0)) →
      abv (evalMat h ν).det ≤ abv l ^ (k * (M + 1 - r)) ∧
      (abv l ^ k < abv (evalMat h ν).det → et (ν (Fin.last M)) ≤ Zk)

def AlgebraicIntegerNormBound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (Δ : NumberField.RingOfIntegers K), Δ ≠ 0 →
    ∀ (B : ℝ), (∀ σ : K →+* ℂ, ‖σ (Δ : K)‖ ≤ B) →
    ∀ (l : ℕ), l.Prime → ∀ (P : Ideal (NumberField.RingOfIntegers K)), P ≠ ⊤ →
      ((l : NumberField.RingOfIntegers K) ∈ P) →
      ∀ n : ℕ, Δ ∈ P ^ n → (n : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.logb (l : ℝ) B

def ZeroLemmaSets : Prop :=
  ∀ (C0 : ℝ) (d c : ℕ) (S : ℕ → Set ℕ),
    (∀ D, (S D).Finite) → (∀ D, 1 ≤ D → ((S D).ncard : ℝ) ≤ C0 * (D : ℝ) ^ d) →
    (∀ D, 0 ∈ S D) → (∀ a b, ∀ x ∈ S a, ∀ y ∈ S b, x + y ∈ S (a + b)) →
    (∀ D n, n ∈ S D → (n + 1) / 2 ∈ S (D + c)) →
    ∃ Z : ℝ, ∀ D, 1 ≤ D → ∀ n ∈ S D, (n : ℝ) ≤ Z * (D : ℝ) ^ (d * (d + 1))

def ZeroLemmaPowerSeries : Prop :=
  ∀ (k : Type) [Field k] (C0 : ℝ) (d c : ℕ) (V : ℕ → Submodule k (PowerSeries k)),
    Monotone V → (∀ D, FiniteDimensional k (V D)) →
    (∀ D, 1 ≤ D → (Module.finrank k (V D) : ℝ) ≤ C0 * (D : ℝ) ^ d) →
    (1 : PowerSeries k) ∈ V 0 → (∀ a b, ∀ f ∈ V a, ∀ g ∈ V b, f * g ∈ V (a + b)) →
    (∀ (D n : ℕ) (g : PowerSeries k), g ∈ V D → g.order = (n : ℕ∞) →
      ∃ g' ∈ V (D + c), g'.order = (((n + 1) / 2 : ℕ) : ℕ∞)) →
    ∃ Z : ℝ, ∀ D, 1 ≤ D → ∀ (g : PowerSeries k) (n : ℕ), g ∈ V D → g.order = (n : ℕ∞) →
      (n : ℝ) ≤ Z * (D : ℝ) ^ (d * (d + 1))

def DivisibilityOfZeroEstimate : Prop :=
  ∀ (I F : Type) [Field F] (abv : AbsoluteValue F ℝ), IsNonarchimedean (⇑abv) →
    ∀ (et : I → ℝ) (Z : ℝ) (Q : Submodule F (I → F)),
      (∀ A ∈ Q, A ≠ 0 → ∃ ν0 : I, et ν0 ≤ Z ∧ ∀ μ, abv (A μ) ≤ abv (A ν0)) →
      ∀ (φ P R : I → F) (t : ℝ), P ∈ Q → φ = P + R → (∀ μ, abv (R μ) ≤ t) →
        (∀ μ, et μ ≤ Z → φ μ = 0) → ∀ μ, abv (φ μ) ≤ t

def WeightSetZeroEstimate : Prop :=
  ∀ (C C' : ℝ) (D w0 d0 : ℕ) (S : ℕ → Set ℝ),
    (∀ W, (S W).Finite) → (∀ W, 1 ≤ W → ((S W).ncard : ℝ) ≤ C * (W : ℝ) ^ D) →
    (∀ W, ∀ x ∈ S W, 0 ≤ x) → (∀ a b, ∀ x ∈ S a, ∀ y ∈ S b, x + y ∈ S (a + b)) →
    (∀ d j : ℕ, d0 ≤ d → ∃ T : Set ℝ, T ⊆ S (w0 + 2 * d + 2 * j) ∧
      (d : ℝ) ^ ((D : ℝ) - 1 / 2) ≤ (T.ncard : ℝ) ∧ ∀ t ∈ T, t ≤ C' * (d : ℝ) ^ 2) →
    ∃ C'' : ℝ, ∀ W, 1 ≤ W → ∀ x ∈ S W, x ≤ C'' * (W : ℝ) ^ 4

def IndependenceOfDistinctMaxima : Prop :=
  ∀ (I F : Type) [LinearOrder I] [Field F] (abv : AbsoluteValue F ℝ), IsNonarchimedean (⇑abv) →
    ∀ (m : ℕ) (g : Fin m → I → F) (ν : Fin m → I), Function.Injective ν →
      (∀ t, g t (ν t) ≠ 0) → (∀ t μ, abv (g t μ) ≤ abv (g t (ν t))) →
      (∀ t μ, μ < ν t → abv (g t μ) < abv (g t (ν t))) →
      LinearIndependent F g

def NormLowerBoundAbsoluteValue : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (abv : AbsoluteValue K ℝ), IsNonarchimedean (⇑abv) →
    ∀ (l : ℕ), l.Prime → abv (l : K) < 1 →
    ∀ (Δ : NumberField.RingOfIntegers K), Δ ≠ 0 →
    ∀ (B : ℝ), (∀ σ : K →+* ℂ, ‖σ (Δ : K)‖ ≤ B) →
    ∀ n : ℕ, abv (Δ : K) ≤ abv (l : K) ^ n →
      (n : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Real.logb (l : ℝ) B

end MD.ValuationDeterminants
