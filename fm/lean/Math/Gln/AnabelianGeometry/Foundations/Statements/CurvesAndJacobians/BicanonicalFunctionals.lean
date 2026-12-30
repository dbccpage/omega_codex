import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section W

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def IsBicanonicalFunctional {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (ks : C.F → Ω) : Prop :=
  (∀ q ∈ B.LSp (2 • Δ.K₀), ∀ q' ∈ B.LSp (2 • Δ.K₀), ks (q + q') = ks q + ks q') ∧
    (∀ (c : Ω), ∀ q ∈ B.LSp (2 • Δ.K₀), ks (c • q) = c * ks q) ∧
    ∀ q ∈ B.LSp (2 • Δ.K₀), q ∈ C.FunctionSubfieldOver (k0 K k Ω) → ks q ∈ k0 K k Ω

variable (k) in
def IsNonzeroBicanonicalFunctional {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (ks : C.F → Ω) : Prop :=
  IsBicanonicalFunctional k Δ ks ∧ ∃ q ∈ B.LSp (2 • Δ.K₀), ks q ≠ 0

def IteratedCartierImage (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (c : ℕ) (D : C.Dv) : Set C.F :=
  (Δ.CartierOperator p)^[c] '' (Δ.FormsWithBoundedPoles (p ^ c • D) : Set C.F)

variable (k) in
def OrG (p h : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D → (Δ.FormsWithBoundedPoles D : Set C.F) ⊆ StableCartierImage p Δ D

def IsCompatibleDifferentialMapPair (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (ks : C.F → Ω) (ks' : C'.F → Ω) (E c : ℕ)
    (D : C.Dv) (D' : C'.Dv) (A : Δ.FormsWithBoundedPoles (p ^ E • D) →ₗ[Ω] C'.F) (B : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F) :
    Prop :=
  (∀ h, A h ∈ IteratedCartierImage p Δ' c (p ^ E • D')) ∧ (∀ η, B η ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D))) ∧
    (A ≠ 0 ∨ ∃ η : Δ'.FormsWithBoundedPoles (-(p ^ E • D')), (η : C'.F) ∈ IteratedCartierImage p Δ' c (-(p ^ E • D')) ∧ B η ≠ 0) ∧
    ∀ e ≤ E, ∀ (h : Δ.FormsWithBoundedPoles (p ^ E • D)) (η : Δ'.FormsWithBoundedPoles (-(p ^ E • D'))),
      (η : C'.F) ∈ IteratedCartierImage p Δ' c (-(p ^ E • D')) →
      ks' ((Δ'.CartierOperator p)^[e] (A h) * (Δ'.CartierOperator p)^[e] η) = ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] (B η))

variable (k) in
def PrD (p : ℕ) {C C' : Cv K Ω} (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω) : Prop :=
  ∀ (E c n : ℕ), 2 ≤ n → ∀ f ∈ T.Sec (k0 K k Ω) n 0, f ≠ 0 →
    ∃ (τ : T.M) (D : C.Dv) (D' : C'.Dv) (A : Δ.FormsWithBoundedPoles (p ^ E • D) →ₗ[Ω] C'.F)
      (B : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F),
      f τ ≠ 0 ∧ HasThetaPullbackDatum C T π τ D ∧ HasThetaPullbackDatum C' T π' τ D' ∧ IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c D D' A B

variable (k) in
def I1 (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ n : ℤ, n ≠ 0 → (∀ P V : C.CurvePlace₂, C.IsGenericPointOver (k0 K k Ω) P → n • π P = n • π V → V = P) ∧
    ∀ t : ZarhinThetaJacobians.ThetaQuotientGroup T, (∀ V : C.CurvePlace₂, ∃ V' : C.CurvePlace₂, n • π V' = n • π V + t) → t = 0

def NonzeroMultipleCondition (C : Cv K Ω) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ c : ZarhinThetaJacobians.ThetaQuotientGroup T, ¬ ∀ V : C.CurvePlace₂, ∃ V' : C.CurvePlace₂, n • (π V + π V') = c

def Sl (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Submodule Ω C.F :=
  Submodule.span Ω {x | ∃ (a : T.M) (E : C.Dv) (f : C.F), HasThetaPullbackDatum C T π a E ∧ f ≠ 0 ∧
    B.IsDivOf Ω C.F f (p • E) ∧ x = Δ.dl f}

variable (k) in
def AgreeUpToSignAndTranslation {C C' : Cv K Ω} (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∃ n : ℤ, n ≠ 0 ∧ ∃ (ε : ℤˣ) (P' : C'.CurvePlace₂) (P : C.CurvePlace₂) (c : T.M), C'.IsGenericPointOver (k0 K k Ω) P' ∧
    C.IsGenericPointOver (k0 K k Ω) P ∧ T.IsFixedOverSubfield (k0 K k Ω) c ∧ n • π' P' = (ε : ℤ) • n • π P + ZarhinThetaJacobians.cl T c

end W

def IsAdjointPair₂ {R Y Y' Z Z' I : Type} [Field R] [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
    [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z'] (β : I → Y →ₗ[R] Y' →ₗ[R] R)
    (β' : I → Z →ₗ[R] Z' →ₗ[R] R) (A : Y →ₗ[R] Z) (B : Z' →ₗ[R] Y') : Prop :=
  ∀ (i : I) (y : Y) (η : Z'), β' i (A y) η = β i y (B η)

section W2

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

variable (k) in
def R4 (p : ℕ) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (T : ThetaVarietyData K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (ρ : G →* (C.F ≃ₐ[Ω] C.F)), ¬ p ∣ Fintype.card G ∧
    (∀ g, ρ g ∈ RationalAutomorphisms k C) ∧ (∀ g, ∀ ω ∈ Sl p Δ T π, Δ.sh (ρ g) ω ∈ Sl p Δ T π) ∧
    ∃ χ : Fin 4 → G →* Ωˣ, (∀ (i j : Fin 4) (e : ℕ), χ i = χ j ^ p ^ e → i = j) ∧
      ∀ i, ∃ ω ∈ Sl p Δ T π, ω ≠ 0 ∧ ∀ g, Δ.sh (ρ g) ω = ((χ i g : Ωˣ) : Ω) • ω

end W2

def BicanonicalAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ ks : C.F → Ω, IsNonzeroBicanonicalFunctional k Δ ks → ∃ E₀ : ℕ, ∀ E ≥ E₀, ∀ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a →
    HasThetaPullbackDatum C T π a D → ∀ t ∈ StableTensorDifferentials p Δ Δ (p ^ E • D, -(p ^ E • D)),
      (∀ e ≤ E, ks (LinearMap.mul' Ω C.F ((C2 p Δ Δ)^[e] t)) = 0) → t = 0

def BicanonicalAuxiliaryB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ ks : C.F → Ω, IsNonzeroBicanonicalFunctional k Δ ks → OrG k p h Δ T π →
  ∃ (E n : ℕ), ∃ f ∈ T.Sec (k0 K k Ω) n 0, 2 ≤ n ∧ f ≠ 0 ∧ ∀ (τ : T.M) (D : C.Dv), f τ ≠ 0 →
    HasThetaPullbackDatum C T π τ D → ∀ h' ∈ Δ.FormsWithBoundedPoles (-(p ^ E • D)),
      (∀ e ≤ E, ∀ h ∈ Δ.FormsWithBoundedPoles (p ^ E • D), ks ((Δ.CartierOperator p)^[e] h * (Δ.CartierOperator p)^[e] h') = 0) → h' = 0

def Hh : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C C' : Cv K Ω, C.IsCurveModel → C'.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C') (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T)
    (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω), Mor k C T π → Mor k C' T π' →
    IsBicanonicalFunctional k Δ ks → IsBicanonicalFunctional k Δ' ks' → PrD k p Δ Δ' T π π' ks ks' →
  ∀ (E c : ℕ) (a : T.M) (D : C.Dv) (D' : C'.Dv), T.Gen h (k0 K k Ω) a → HasThetaPullbackDatum C T π a D →
    HasThetaPullbackDatum C' T π' a D' → ∃ (A : Δ.FormsWithBoundedPoles (p ^ E • D) →ₗ[Ω] C'.F) (B : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F),
      IsCompatibleDifferentialMapPair p Δ Δ' ks ks' E c D D' A B

def OrY : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    (∃ (a : T.M) (D : C.Dv), T.Gen h (k0 K k Ω) a ∧ HasThetaPullbackDatum C T π a D ∧
      Set.InjOn (Δ.CartierOperator p) (Δ.FormsWithBoundedPoles (p • D) : Set C.F)) → OrG k p h Δ T π

def Lin3 : Prop :=
  ∀ (R : Type) [Field R] (Y Y' Z Z' I : Type) [AddCommGroup Y] [Module R Y] [AddCommGroup Y']
    [Module R Y'] [AddCommGroup Z] [Module R Z] [AddCommGroup Z'] [Module R Z']
    [FiniteDimensional R Y] [FiniteDimensional R Y'] [FiniteDimensional R Z] [FiniteDimensional R Z'],
    Module.finrank R Y = Module.finrank R Y' → Module.finrank R Z = Module.finrank R Z' →
  ∀ (β : I → Y →ₗ[R] Y' →ₗ[R] R) (β' : I → Z →ₗ[R] Z' →ₗ[R] R),
    (∀ t : TensorProduct R Y Y', (∀ i, TensorProduct.lift (β i) t = 0) → t = 0) →
    (∀ t : TensorProduct R Z Z', (∀ i, TensorProduct.lift (β' i) t = 0) → t = 0) →
  ∀ (A : Y →ₗ[R] Z) (B : Z' →ₗ[R] Y'), IsAdjointPair₂ β β' A B → (A ≠ 0 ∨ B ≠ 0) →
    Function.Bijective A ∧ Function.Bijective B ∧
      ∀ (A' : Y →ₗ[R] Z) (B' : Z' →ₗ[R] Y'), IsAdjointPair₂ β β' A' B' → ∃ c : R, A' = c • A ∧ B' = c • B

def BicanonicalAuxiliaryD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ C' : Cv K Ω, C'.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C' → ∀ (Δ' : CoordinateDerivation₂ C') (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C' T π' →
    SumMapGenericallyInjective C' C' (k0 K k Ω) T π' (-π') → Find C' T π' (-π') →
  ∀ (ks : C.F → Ω) (ks' : C'.F → Ω), IsNonzeroBicanonicalFunctional k Δ ks → IsNonzeroBicanonicalFunctional k Δ' ks' → OrG k p h Δ T π →
    PrD k p Δ Δ' T π π' ks ks' →
    ¬ (SumMapGenericallyInjective C' C (k0 K k Ω) T π' π ∧ HasFiniteMultipleSumFibres C' C T π' π)

def ThE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
    T8 T p h (k0 K k Ω) → TorsionZeroCountBound T p h (k0 K k Ω) →
  ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) → Find C T π (-π) →
  ∀ C' : Cv K Ω, C'.IsCurveModelWithThetaCharacteristic → IsNonHyperellipticGenusGeThree C' → ∀ (Δ' : CoordinateDerivation₂ C') (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C' T π' →
    SumMapGenericallyInjective C' C' (k0 K k Ω) T π' (-π') → Find C' T π' (-π') →
  ∀ (ks : C.F → Ω) (ks' : C'.F → Ω), IsNonzeroBicanonicalFunctional k Δ ks → IsNonzeroBicanonicalFunctional k Δ' ks' → OrG k p h Δ T π →
    PrD k p Δ Δ' T π π' ks ks' →
    I1 k C T π → I1 k C' T π' → AgreeUpToSignAndTranslation k T π π'

def InfiniteFibreProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C₁ C₂ : Cv K Ω, C₁.IsCurveModel → C₂.IsCurveModel → ∀ (π₁ : C₁.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C₁ T π₁ → Mor k C₂ T π₂ →
  ∀ (L : IntermediateField K Ω) (x : T.M) (𝒮 : Set (C₁.CurvePlace₂ × C₂.CurvePlace₂)), IsAlgClosedFiniteTrdeg L → T.IsFixedOverSubfield L x →
    𝒮 ⊆ {V | π₁ V.1 + π₂ V.2 = ZarhinThetaJacobians.cl T x} → 𝒮.Infinite →
    ∃ (W₁ : C₁.CurvePlace₂) (W₂ : C₂.CurvePlace₂), π₁ W₁ + π₂ W₂ = ZarhinThetaJacobians.cl T x ∧ (C₁.IsGenericPointOver L W₁ ∨ C₂.IsGenericPointOver L W₂) ∧
      ∃ V ∈ 𝒮, ∃ s : Sp Ω, s.IsSpecializationOver L ∧
        ∃ (u : ValuationSubring C₁.F) (rd : u →+* C₁.F) (rp : C₁.CurvePlace₂ → C₁.CurvePlace₂)
          (u₂ : ValuationSubring C₂.F) (rd₂ : u₂ →+* C₂.F) (rp₂ : C₂.CurvePlace₂ → C₂.CurvePlace₂),
          C₁.IsCurveReductionAlong (k0 K k Ω) s u rd rp ∧ C₂.IsCurveReductionAlong (k0 K k Ω) s u₂ rd₂ rp₂ ∧ rp W₁ = V.1 ∧ rp₂ W₂ = V.2

def SumOfTwoCurvesProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π →
    SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) ∧ Find C T π (-π)

def NHz : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ (Δ : CoordinateDerivation₂ C) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T), Mor k C T π →
    I1 k C T π → NonzeroMultipleCondition C T π → R4 k p Δ T π → C.IsCurveModelWithThetaCharacteristic → Jac → IsNonHyperellipticGenusGeThree C

def Y1 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i → T₀.IsThetaVariety p k C.g →
  ∀ ι : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T, Function.Injective ι → ∀ n₀ : ℤ, n₀ ≠ 0 →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T,
    (∀ (V : C.CurvePlace₂) (y : T₀.M), (i y : C.Dv) = C.pnt V - C.pnt C.inf → π V = ι (n₀ • ZarhinThetaJacobians.cl T₀ y)) →
    2 ≤ C.g → I1 k C T π ∧ (IsNonHyperellipticGenusGeThree C → SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) ∧ Find C T π (-π))

def E6 : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C C' : Cv K Ω, C.IsCurveModel → C'.IsCurveModel → ∀ (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C T π → Mor k C' T π' → I1 k C T π → I1 k C' T π' → SumMapGenericallyInjective C C (k0 K k Ω) T π (-π) →
    2 ≤ C.g → ¬ (SumMapGenericallyInjective C' C (k0 K k Ω) T π' π ∧ HasFiniteMultipleSumFibres C' C T π' π) → AgreeUpToSignAndTranslation k T π π'

def E7 : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h →
  ∀ C C' : Cv k Ω, C.IsCurveModel → C'.IsCurveModel → ∀ (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    Mor k C T π → Mor k C' T π' → I1 k C T π → AgreeUpToSignAndTranslation k T π π' →
  ∃ (e : ℕ) (ε : ℤˣ) (ψ : C.FunctionSubfieldOver (k0 k k Ω) →+* C'.FunctionSubfieldOver (k0 k k Ω)),
    (∀ c ∈ k0 k k Ω, ∀ hc : algebraMap Ω C.F c ∈ C.FunctionSubfieldOver (k0 k k Ω),
      (ψ ⟨_, hc⟩ : C'.F) = algebraMap Ω C'.F (c ^ p ^ e)) ∧
    ∀ (l j m : ℕ) (a : T.M) (D : C.Dv) (D' D'' : C'.Dv) (f : C.FunctionSubfieldOver (k0 k k Ω)), ¬ p ∣ l →
      l ^ j • a ∈ T.Λ → HasThetaPullbackDatum C T π a D → HasThetaPullbackDatum C' T π' a D' → f ≠ 0 →
      B.IsDivOf Ω C.F (f : C.F) (l ^ m • D) → B.IsDivOf Ω C'.F (ψ f : C'.F) (l ^ m • D'') →
      D'' - (ε : ℤ) • p ^ e • D' ∈ B.Prin Ω C'.F

end PadicSections.G.Mv
