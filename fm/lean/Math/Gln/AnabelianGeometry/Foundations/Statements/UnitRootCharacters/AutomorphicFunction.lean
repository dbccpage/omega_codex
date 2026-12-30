import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.OrderAtPlace
import Gln.AnabelianGeometry.Foundations.LFunctions.FunctionalEquation.DivisorFunction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

variable {l : ℕ} [Fact l.Prime] {ka K : Type} [Field ka] [Field K] [Algebra ka K]

def divisorCoeffOffPlaces {R : Type} [CommRing R] (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → R) (E : B.HDiv ka K) : R := if ∀ v ∈ Z, E v = 0 then laW 1 t E else 0
def U1 (Z : Finset (B.HPlace ka K)) (k : ℕ) (s : K) : Prop := s ≠ 0 ∧ ∀ z ∈ Z, Og z (s - 1) k
def OkZ (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l) : Prop := d.p.Prime ∧ l ≠ d.p ∧ d.v (d.p : EllAdicAlgClosure l) < 1 ∧ Finite ka ∧ CharP ka d.p ∧
  FunctionalEquationEnv d.g d.K0 d.om d.ψ d.pi ∧ d.x0.deg = 1 ∧ d.x0 ∉ Z ∧ Z.Nonempty ∧ (∀ z ∈ Z, z.deg = 1) ∧ d.la = divisorCoeffOffPlaces Z t
def RelZ (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (n : ℕ) (ga : Matrix (Fin 2) (Fin 2) K) (D : B.HDiv ka K) (ξ : B.HPlace ka K → K) (D' : B.HDiv ka K)
    (ξ' : B.HPlace ka K → K) : Prop := ∀ V, ∃ c : Kˣ, IsIntegralUnitDetAtPlace V ((c : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V)) ∧
  (V ∈ Z → Og V (((c : K) • (ballTriangularMatrixInv d D' ξ' V * ga * ballTriangularMatrix d D ξ V)) 1 0) n)
def InvZ (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (n : ℕ) : Prop := ∀ ga D D' ξ ξ', ga.det ≠ 0 → ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K →
  RelZ d Z n ga D ξ D' ξ' → WhittakerSum d D ξ = WhittakerSum d D' ξ'
def IsNotRayClassReducible (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l) : Prop := ¬ ∃ (k : ℕ) (h : B.HDiv ka K → (EllAdicAlgClosure l)ˣ), (∀ D D', h (D + D') = h D * h D') ∧
  (∀ s, U1 Z k s → h (dvF ka s) = 1) ∧ ∀ x ∉ Z, t x = (Nat.card ka : EllAdicAlgClosure l) ^ x.deg * h (Finsupp.single x 1) + ((h (Finsupp.single x 1))⁻¹ : (EllAdicAlgClosure l)ˣ)
def CuspidalityCondition (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (n : ℕ) : Prop := ∀ ga D D' ξ ξ', ga.det ≠ 0 → ξ ∈ PadicSections.K.RepartitionSpace ka K → ξ' ∈ PadicSections.K.RepartitionSpace ka K →
  Rel d ga D ξ D' ξ' → 2 * d.g - 2 + n * Z.card < D'.deg → WhittakerSum d D ξ = 0
def IsNondegenerateTraceFamily (p : ℕ) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l) : Prop := ∃ (E : Type) (_ : Field E) (_ : Algebra ℚ_[l] E) (_ : FiniteDimensional ℚ_[l] E)
    (_ : TopologicalSpace E) (_ : IsModuleTopology ℚ_[l] E) (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK K →* Matrix.GeneralLinearGroup (Fin 2) E),
  (∀ i k, Continuous fun g => (W g).val i k) ∧ (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → (∀ x ∈ Z, HE.below w ≠ x.1) → ∀ g, HE.InertAt g w → W g = 1) ∧
  (∀ g i k, InPowMulIntegralClosure l 3 ((W g).val i k - (1 : Matrix (Fin 2) (Fin 2) E) i k)) ∧ ¬ TauEqFourOnGeometricPart p W ∧
  ∀ x ∉ Z, ∀ g, IsFrobeniusOverPlace x g → j (W g).val.det = (Nat.card ka : EllAdicAlgClosure l) ^ x.deg ∧ j (W g).val.trace = t x
def H1 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → IsNondegenerateTraceFamily d.p Z t → ∀ L a, IsLevelOfConductorExponent L a → (∀ v, v ∈ L.Zs K ↔ ∃ x ∈ Z, x.1 = v) →
  @LevelLFunctionRoots.SatisfiesFunctionalEquation L _ _ _ _ _ l _ d.g d.K0 d.om d.ψ d.pi d.x0 d.la
def H2 : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ L a, IsLevelOfConductorExponent L a → (∀ v, v ∈ L.Zs K ↔ ∃ x ∈ Z, x.1 = v) → (∃ ch : Ide ka K →* (EllAdicAlgClosure l)ˣ, L.H Z ch) →
  @LevelLFunctionRoots.SatisfiesFunctionalEquation L _ _ _ _ _ l _ d.g d.K0 d.om d.ψ d.pi d.x0 d.la → InvZ d Z (4 * a)
def PhiEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → Z.card < Nat.card ka → ∃ (a : ℕ) (φ : K) (y : HE.Cl K) (ζ : (EllAdicAlgClosure l)ˣ), Even a ∧ (a * Z.card : ℤ) ≤ 2 * d.g + 6 * Z.card ∧ ASd d.p φ ((a - 1) • fD Z) y ζ
def WhittakerDataHeckeProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ (E₀ D : B.HDiv ka K) ξ (R : B.HDiv ka K → Finset (B.HPlace ka K → K)), 0 ≤ E₀ → (∀ v ∈ Z, E₀ v = 0) → ξ ∈ PadicSections.K.RepartitionSpace ka K →
  (∀ A, 0 ≤ A → A ≤ E₀ → (∀ r ∈ R A, r ∈ PadicSections.K.RrA (D + A)) ∧ ∀ η ∈ PadicSections.K.RrA (D + A), ∃! r, r ∈ R A ∧ η - r ∈ PadicSections.K.RrA (D + A - (E₀ - A))) →
  d.la E₀ * WhittakerSum d D ξ = ∑ᶠ (A : B.HDiv ka K) (_ : 0 ≤ A ∧ A ≤ E₀), ∑ r ∈ R A, WhittakerSum d (D + A - (E₀ - A)) (ξ + r)
def H3n : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → IsNondegenerateTraceFamily d.p Z t → IsNotRayClassReducible Z t
def WhittakerDataThirdProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ n, InvZ d Z n → IsNotRayClassReducible Z t → CuspidalityCondition d Z n
def H3f : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → ∀ n, InvZ d Z n → CuspidalityCondition d Z n → PhFin d
def WhittakerDataAutomorphyProperty : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → PhFin d → ∃ Fd : Subfield (EllAdicAlgClosure l), FiniteDimensional ℚ Fd ∧ ∀ x ∉ Z, t x ∈ Fd ∧ IsIntegral ℤ (t x)
def Aut : Prop := ∀ (l : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Field K] [Algebra ka K] (d : AD l ka K) (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → EllAdicAlgClosure l), OkZ d Z t → IsNondegenerateTraceFamily d.p Z t → 3 ≤ Z.card → Z.card < Nat.card ka →
  ∃ n : ℕ, (n * Z.card : ℤ) ≤ 8 * d.g + 24 * Z.card ∧ InvZ d Z n ∧ CuspidalityCondition d Z n ∧ PhFin d
def AutomorphicFirstImplication : Prop := CFz → HGz → ArtinInducedRootsAtWildLevel → H1
def AutomorphicSecondImplication : Prop := LevelCharacterConductor → GaussSumProductFormula → H2
def AutomorphicFunctionImplication : Prop := BId → HeckeCharacterHasGaloisCharacter → H3n
def ImplicationFromHypotheses : Prop := WhittakerDataHeckeProperty → WhittakerDataThirdProperty
def AutOf : Prop := ExistsLevelWithPlaces → ArtinSchreierConstantExists → PhiEx → H1 → H2 → H3n → WhittakerDataThirdProperty → H3f → Aut

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
