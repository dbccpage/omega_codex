import Mathlib
set_option autoImplicit false
namespace HilbertianFields
open Polynomial IntermediateField

def Hilbertian (K : Type) [Field K] : Prop :=
  ∀ (r : ℕ) (F : Finset (MvPolynomial (Fin r) K)[X]) (g : MvPolynomial (Fin r) K), g ≠ 0 →
    (∀ f ∈ F, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial (Fin r) K)))).Separable) →
    ∃ a : Fin r → K, MvPolynomial.eval a g ≠ 0 ∧ ∀ f ∈ F, Irreducible (f.map (MvPolynomial.eval a))

def HilbertianIffOneVariable : Prop := ∀ (K : Type) [Field K], Hilbertian K ↔ ∀ f : K[X][X], f.Monic → Irreducible f →
  (f.map (algebraMap _ (RatFunc K))).Separable → {a : K | Irreducible (f.map (evalRingHom a))}.Infinite

def TiedConjugatesCriterion : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E] (M : IntermediateField K E)
  (S : Finset E), Hilbertian K → (∀ y ∈ S, y ∈ M) → (∀ d : ℕ, ∃ L : Finset E, ∀ x ∈ M, (minpoly K x).natDegree ≤ d →
    ∀ a : Gal(E/K), (∀ y ∈ L, a y = y) → (∀ c : Gal(E/K), (∃ y ∈ S, c y ≠ y) → a (c x) = c x) → a x = x) → Hilbertian M

def HilbertianFiniteOrPurelyInseparable : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M], Hilbertian K →
  FiniteDimensional K M ∨ IsPurelyInseparable K M → Hilbertian M

def HilbertianSmallExtension : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M] [Algebra.IsAlgebraic K M], Hilbertian K →
  (∀ d : ℕ, 0 < d → {L : IntermediateField K M | Module.finrank K L = d}.Finite) → Hilbertian M

def KuykTheorem : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M] [IsAbelianGalois K M], Hilbertian K → Hilbertian M

def WeissauerTheorem : Prop := ∀ (K N M : Type) [Field K] [Field N] [Field M] [Algebra K N] [Algebra N M] [IsGalois K N]
  [FiniteDimensional N M], Hilbertian K → ¬ IsPurelyInseparable N M → Hilbertian M

def HaranDiamondTheorem₂ : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (M₁ M₂ M : IntermediateField K E)
  [IsGalois K M₁] [IsGalois K M₂], Hilbertian K → M ≤ M₁ ⊔ M₂ → ¬ M ≤ M₁ → ¬ M ≤ M₂ → Hilbertian M

noncomputable def abelianSimpleCompositum {K E : Type} [Field K] [Field E] [Algebra K E] (F : IntermediateField K E) : IntermediateField K E :=
  (sSup {L : IntermediateField F E | IsGalois F L ∧ (IsSimpleGroup Gal(L/F) ∨ IsMulCommutative Gal(L/F))}).restrictScalars K

def HilbertianAbelianSimpleLength : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (F : ℕ → IntermediateField K E) (n : ℕ)
  (M : IntermediateField K E) [IsGalois K (F 0)], Hilbertian K → (∀ i < n, F (i + 1) ≤ abelianSimpleCompositum (F i)) →
  M ≤ F n → ¬ M ≤ F 0 ∨ F 0 = ⊥ → Hilbertian M

def Torsion : Prop := ∀ (K E A : Type) [Field K] [Field E] [Algebra K E] [Normal K E] [AddCommGroup A]
  [DistribMulAction Gal(E/K) A] (n : ℕ) (M : IntermediateField K E), Hilbertian K →
  (∀ ℓ : ℕ, ℓ.Prime → {P : A | ℓ • P = 0}.encard ≤ ℓ ^ n) →
  (∀ P : A, IsOpen (MulAction.stabilizer Gal(E/K) P : Set Gal(E/K))) →
  (∀ a : Gal(E/K), (∀ P : A, IsOfFinAddOrder P → a • P = P) → ∀ x ∈ M, a x = x) → Hilbertian M

def HilbertianAdicRepresentationFields : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [Normal K E] (n : ℕ)
  (ρ : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Gal(E/K) →* GL (Fin n) ℚ_[ℓ]) (M : IntermediateField K E), Hilbertian K →
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], Continuous (ρ ℓ)) →
  (∀ a : Gal(E/K), (∀ (ℓ : ℕ) [Fact ℓ.Prime], ρ ℓ a = 1) → ∀ x ∈ M, a x = x) → Hilbertian M

def HilbertianLinearGaloisCompositum : Prop := ∀ (K E : Type) [Field K] [Field E] [Algebra K E] [IsGalois K E] (n : ℕ) (M : IntermediateField K E),
  Hilbertian K → M ≤ sSup {L : IntermediateField K E | FiniteDimensional K L ∧ IsGalois K L ∧
    ∃ (k : Type) (_ : Field k) (ρ : Gal(L/K) →* GL (Fin n) k), Function.Injective ρ} → Hilbertian M

def HilbertianProductFormula : Prop := ∀ (K V : Type) [Field K] (v : V → AbsoluteValue K ℝ) (β : V → ℝ), (∀ p, 0 < β p) →
  (∃ p, (v p).IsNontrivial) → (∀ a ≠ 0, {p | v p a ≠ 1}.Finite ∧ ∏ᶠ p, v p a ^ β p = 1) → Hilbertian K

def HilbertIrreducibilityFinitelyGenerated : Prop := (∀ (K : Type) [Field K] [NumberField K], Hilbertian K) ∧
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] [Algebra.Transcendental k K], Hilbertian K

def HilbertianGeneralizedKrullDomain : Prop := ∀ (R K V : Type) [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K] (v : V → Valuation K NNReal),
  (∀ a ≠ 0, {p | v p a ≠ 1}.Finite) → (∀ a : K, a ∈ Set.range (algebraMap R K) ↔ ∀ p, v p a ≤ 1) →
  (∀ p q, p ≠ q → ∃ a : R, v p (algebraMap R K a) < 1 ∧ v q (algebraMap R K a) = 1) →
  (∃ (p : V) (P : Ideal R), P ≠ ⊥ ∧ ¬ P.IsMaximal ∧ ∀ a, a ∈ P ↔ v p (algebraMap R K a) < 1) → Hilbertian K

def HilbertianNormalDomain : Prop := ∀ (R : Type) [CommRing R] [IsDomain R], ¬ Ring.KrullDimLE 1 R →
  (IsNoetherianRing R ∧ IsIntegrallyClosed R) ∨ UniqueFactorizationMonoid R → Hilbertian (FractionRing R)

def HilbertianPowerSeries : Prop := ∀ (A : Type) [CommRing A] [IsDomain A] (v : Valuation A NNReal), (∀ a, v a ≤ 1) → (∀ a ≠ 0, v a ≠ 0) →
  (∃ a ≠ 0, v a ≠ 1) → Hilbertian (FractionRing (PowerSeries A))

def HilbertianMvPowerSeries₂ : Prop := ∀ (A σ : Type) [CommRing A] [IsDomain A] [Nontrivial σ] [Finite σ],
  Hilbertian (FractionRing (MvPowerSeries σ A))

def HenselianNotHilbertian : Prop := ∀ (R K : Type) [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K], HenselianRing R (IsLocalRing.maximalIdeal R) → ¬ IsField R → ¬ Hilbertian K

abbrev RatAlgebraicClosure₄ := AlgebraicClosure ℚ
noncomputable def RatMaximalAbelianExtension : IntermediateField ℚ RatAlgebraicClosure₄ := adjoin ℚ {a | IsOfFinOrder a}
noncomputable def TotallyRealNumbers : IntermediateField ℚ RatAlgebraicClosure₄ := adjoin ℚ {a | ((minpoly ℚ a).map (algebraMap ℚ ℝ)).Splits}
noncomputable def RatSolvableClosure : IntermediateField ℚ RatAlgebraicClosure₄ := solvableByRad ℚ RatAlgebraicClosure₄

def HilbertianExamplesAndCounterexamples : Prop := Hilbertian RatMaximalAbelianExtension ∧ Hilbertian ↥(TotallyRealNumbers ⊔ adjoin ℚ {a | a ^ 2 = -1}) ∧ ¬ Hilbertian TotallyRealNumbers ∧ ¬ Hilbertian RatSolvableClosure ∧
  ¬ Hilbertian RatAlgebraicClosure₄ ∧ ¬ Hilbertian ℝ ∧ (∀ (k : Type) [Field k] [Finite k], ¬ Hilbertian k) ∧
  (∀ (p : ℕ) [Fact p.Prime], ¬ Hilbertian ℚ_[p]) ∧ ∀ (k : Type) [Field k], ¬ Hilbertian (LaurentSeries k)

end HilbertianFields
