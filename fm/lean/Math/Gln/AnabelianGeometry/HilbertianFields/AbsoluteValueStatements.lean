import Gln.AnabelianGeometry.HilbertianFields.SpecializationStatements
set_option autoImplicit false
namespace HilbertianFields
open Polynomial Filter Topology

def MonicRootsAlongUltrafilter {I K : Type} [Field K] (U : Ultrafilter I) (t : I → K) (g : ℕ) : Set (I → K) :=
  {ξ | ∃ h : K[X][X], h.Monic ∧ (∀ i, (h.coeff i).natDegree ≤ g) ∧ ∀ᶠ j in U, h.evalEval (t j) (ξ j) = 0}

def NewtonPolynomialApproximation : Prop := ∀ (K O : Type) [Field K] [CommRing O] [IsLocalRing O] [Algebra K O] (t β : O) (N : ℕ) (h : K[X][X]),
  ¬ IsUnit t → (h.map (evalRingHom 0)).Separable → ∃ Y : O[X], ∀ (c : K) (ξ : O), aevalAeval (c • t) ξ h = 0 →
    ¬ IsUnit (ξ - β) → t ^ N ∣ ξ - Y.eval (algebraMap K O c)
def LagrangeInterpolationOfApproximants : Prop := ∀ (K Ω J : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Set K) (ξ : K → Ω) (W : J → Submodule K Ω)
  (Y : J → Polynomial Ω) (D : ℕ), C.Infinite → (∀ j, (Y j).natDegree ≤ D) → (∀ j, ∀ c ∈ C, ξ c - (Y j).eval (algebraMap K Ω c) ∈ W j) →
  (∀ Δ ∈ Submodule.span K (ξ '' C), (∀ j, Δ ∈ W j) → Δ = 0) → ∃ φ : Polynomial Ω, ∀ c ∈ C, φ.eval (algebraMap K Ω c) = ξ c
def PolynomialRootDescent : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (C : Set K) (t : Ω) (φ : Polynomial Ω) (h : K[X][X]),
  (∀ z : Ω, IsAlgebraic K z → z ∈ Set.range (algebraMap K Ω)) → C.Infinite → t ≠ 0 → h.Monic →
  (∀ c ∈ C, aevalAeval (c • t) (φ.eval (algebraMap K Ω c)) h = 0) → ∃ P : K[X], h.IsRoot P
def PolynomialRootOfValuationRings : Prop := ∀ (K Ω J : Type) [Field K] [Field Ω] [Algebra K Ω] [Finite J] (O : J → ValuationSubring Ω) (t : Ω)
  (h : K[X][X]) (C : Set K) (ξ : K → Ω) (N : ℕ), (∀ z : Ω, IsAlgebraic K z → z ∈ Set.range (algebraMap K Ω)) →
  (∀ j c, algebraMap K Ω c ∈ O j) → t ≠ 0 → (∀ j, t⁻¹ ∉ O j) → h.Monic → (h.map (evalRingHom 0)).Separable → C.Infinite →
  (∀ c ∈ C, aevalAeval (c • t) (ξ c) h = 0) → (∀ Δ ∈ Submodule.span K (ξ '' C), (∀ j, Δ / t ^ N ∈ O j) → Δ = 0) →
  ∃ P : K[X], h.IsRoot P
def BoundedElementsValuationSubring : Prop := ∀ (I K : Type) [Field K] (U : Ultrafilter I) (v : AbsoluteValue K ℝ), ∃ O : ValuationSubring (FieldUltrapower₂ U K),
  ∀ z : I → K, ultrapowerMk₂ U z ∈ O ↔ ∃ B : ℝ, ∀ᶠ j in U, v (z j) ≤ B
def RootlessHilbertianOfLiouvilleBound : Prop := ∀ (I K J : Type) [Field K] [Finite J] [Nonempty J] (U : Ultrafilter I) (t : I → K)
  (v : J → AbsoluteValue K ℝ), (∀ j, t j ≠ 0) → (∀ i, Tendsto (fun j => v i (t j)) U (𝓝 0)) →
  (∀ g, ∃ N : ℕ, ∀ Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U t g), (∀ i, ∃ B : ℝ, ∀ᶠ j in U, v i (Δ j) ≤ B * v i (t j) ^ N) →
    ∀ᶠ j in U, Δ j = 0) → RootlessHilbertian K
def NonarchimedeanOfTwoLeOne : Prop := ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ), v 2 ≤ 1 → IsNonarchimedean v
def MonicRootAbsoluteValueBound : Prop := ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (h : K[X][X]) (g : ℕ), h.Monic →
  (∀ i, (h.coeff i).natDegree ≤ g) → ∃ B : ℝ, (∀ t ξ, h.evalEval t ξ = 0 → v ξ ≤ B * max 1 (v t) ^ g) ∧
    (IsNonarchimedean v → (∀ i j, v ((h.coeff i).coeff j) ≤ 1) → B = 1)
def RootSpanAbsoluteValueBound : Prop := ∀ (I K V : Type) [Field K] (U : Ultrafilter I) (t : I → K) (g : ℕ) (v : V → AbsoluteValue K ℝ),
  (∀ a ≠ 0, {p | v p a ≠ 1}.Finite) → ∀ Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U t g), ∃ B : V → ℝ, {p | B p ≠ 1}.Finite ∧ (∀ p, 1 ≤ B p) ∧
    ∀ᶠ j in U, ∀ p, v p (Δ j) ≤ B p * max 1 (v p (t j)) ^ g
def RootSpanCommonDenominator : Prop := ∀ (I K : Type) [Field K] (R : Subring K) (U : Ultrafilter I) (x y : I → K) (g : ℕ),
  (∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) → (∀ j, x j ∈ R ∧ y j ∈ R ∧ y j ≠ 0) →
  ∀ Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U (fun j => x j / y j) g), ∃ d ∈ R, d ≠ 0 ∧ ∀ᶠ j in U, IsIntegral R (d * y j ^ g * Δ j)
def RootlessHilbertianOfDiscreteSubring : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K]
  (v : AbsoluteValue K ℝ), (∀ r : R, r ≠ 0 → 1 ≤ v (algebraMap R K r)) → (∃ r : R, 1 < v (algebraMap R K r)) → RootlessHilbertian K
def EquationWithNonzeroConstantTerm : Prop := ∀ (I K : Type) [Field K] (R : Subring K) (U : Ultrafilter I) (t Δ : I → K) (g n : ℕ),
  (∀ z : K, ∃ a ∈ R, ∃ b ∈ R, z = a / b) → (∀ j, t j ≠ 0) → Δ ∈ Submodule.span K (MonicRootsAlongUltrafilter U t g) → (∀ᶠ j in U, Δ j ≠ 0) →
  ∃ p : K[X][X], p.coeff 0 ≠ 0 ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ ∀ᶠ j in U, p.evalEval (t j) (Δ j / t j ^ n) = 0
def RegularPairQuasiRegular : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (x y : R) (D : ℕ) (e : ℕ → R), x ≠ 0 → (∀ z, x ∣ z * y → x ∣ z) →
  ∑ j ∈ Finset.range (D + 1), e j * x ^ j * y ^ (D - j) = 0 → ∀ j ≤ D, e j ∈ Ideal.span {x, y}
def AbsoluteValueExtendsToFractionField : Prop := ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (v : AbsoluteValue R ℝ),
  ∃ w : AbsoluteValue K ℝ, ∀ r, w (algebraMap R K r) = v r
def RootlessHilbertianOfTwoGeneratedIdeals : Prop := ∀ (R R₁ K J : Type) [CommRing R] [CommRing R₁] [IsDomain R₁] [IsIntegrallyClosed R₁] [Field K] [Algebra R K]
  [IsFractionRing R K] [Finite J] [Nonempty J] (ι : R →+* R₁) (v : J → AbsoluteValue R₁ ℝ) (x : R), Function.Injective ι →
  x ≠ 0 → (∀ i, v i (ι x) < 1) → (∀ (z : R₁) (n : ℕ), ι x ^ n ∣ z ↔ ∀ i, v i z ≤ v i (ι x) ^ n) →
  (∀ c : R, c ≠ 0 → ∃ (e : ℕ) (y : R), (∀ i, v i (ι y) = 1) ∧ ι c ∉ Ideal.span {ι x ^ e, ι y}) → RootlessHilbertian K
def AdicAbsoluteValueExists : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (x : R), Prime x → (∀ z : R, (∀ n, x ^ n ∣ z) → z = 0) →
  ∃ v : AbsoluteValue R ℝ, v x < 1 ∧ (∀ z n, x ^ n ∣ z ↔ v z ≤ v x ^ n) ∧ ∀ y, ¬ x ∣ y → v y = 1
def PowerSeriesValuationRingIntegrallyClosed : Prop := ∀ (F : Type) [Field F] (v : Valuation F NNReal), IsIntegrallyClosed (PowerSeries v.integer)
def AssociatedPrimeDiscreteValuationRing : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R] (x b : R) (Q : Ideal R)
  [Q.IsPrime], x ≠ 0 → (∀ a, a ∈ Q ↔ x ∣ a * b) → IsDiscreteValuationRing (Localization.AtPrime Q)
def RootlessHilbertianNoetherianNormalDomain : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R], ¬ Ring.KrullDimLE 1 R →
  RootlessHilbertian (FractionRing R)
def RootlessHilbertianUniqueFactorization : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R], ¬ Ring.KrullDimLE 1 R →
  RootlessHilbertian (FractionRing R)
def RootlessHilbertianRatAndRatFunc : Prop := RootlessHilbertian ℚ ∧ ∀ (k : Type) [Field k], RootlessHilbertian (RatFunc k)
def FiniteOverRationalFunctionField₂ : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.Transcendental k K],
  ∃ (k' : Type) (_ : Field k') (_ : Algebra (RatFunc k') K), FiniteDimensional (RatFunc k') K
def TotallyRealNumbersGaloisPythagorean : Prop := IsGalois ℚ TotallyRealNumbers ∧ (∀ a ∈ TotallyRealNumbers, a ^ 2 ≠ -1) ∧ ∀ a ∈ TotallyRealNumbers, ∃ b ∈ TotallyRealNumbers, b ^ 2 = 1 + a ^ 2
def NonsquaresOfRootlessHilbertian : Prop := ∀ (K : Type) [Field K] [CharZero K], RootlessHilbertian K → (∃ a : K, ¬ IsSquare a) ∧ ∃ a : K, ¬ IsSquare (1 + a ^ 2)
def HenselianNotRootlessHilbertian : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K], HenselianRing R (IsLocalRing.maximalIdeal R) → ¬ IsField R → ¬ RootlessHilbertian K

theorem hilbertianNormalDomain_of_noetherian_of_uniqueFactorization (n : HilbertianOfRootlessHilbertian) (a : RootlessHilbertianNoetherianNormalDomain) (b : RootlessHilbertianUniqueFactorization) : HilbertianNormalDomain := fun R _ _ h hh => by
  rcases hh with ⟨_, _⟩ | _
  · exact n _ (a R h)
  · exact n _ (b R h)
theorem henselianNotHilbertian_of_not_rootlessHilbertian (a : OneVariableOfHilbertian) (b : RootlessHilbertianOfOneVariable) (c : HenselianNotRootlessHilbertian) : HenselianNotHilbertian := fun R K _ _ _ _ _ _ h f hK => c R K h f (b K (a K hK))
theorem hilbertIrreducibilityFinitelyGenerated_of_ratAndRatFunc (n : HilbertianOfRootlessHilbertian) (f : HilbertianFiniteOrPurelyInseparable) (b : RootlessHilbertianRatAndRatFunc) (g : FiniteOverRationalFunctionField₂) : HilbertIrreducibilityFinitelyGenerated :=
  ⟨fun K _ _ => f ℚ K (n _ b.1) (.inl inferInstance), fun k K _ _ _ _ _ => by
    obtain ⟨k', _, _, h⟩ := g k K
    exact f (RatFunc k') K (n _ (b.2 k')) (.inl h)⟩

end HilbertianFields
