import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PointsAtInertPlaces.DegreeOnePlaces
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.Statements

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def TwoPowerKummerRootCondition (W : Subgroup (HE.GK ℚ)) : Prop := ∀ n : ℕ, ∃ L : ℕ, n ≤ L ∧ ∀ β : HE.Cl ℚ, β ≠ 0 →
  (∀ g ∈ W, g (β ^ 2 ^ L) = β ^ 2 ^ L) →
  (∀ i ∈ W, ∀ u : ValuationSubring (HE.Cl ℚ), IsOddPlace u → HE.InertAt i u → i β = β) →
    ∃ (j m : ℕ) (α : HE.Cl ℚ), (∀ g ∈ W, g α = α) ∧ β ^ 2 ^ L = (-1) ^ j * 2 ^ m * α ^ 2 ^ n

def IsIndexTwoSubgroupData (W : Subgroup (HE.GK ℚ)) (γ c : HE.GK ℚ) : Prop :=
  IsOpen (W : Set (HE.GK ℚ)) ∧ W.index = 2 ∧ γ ∉ W ∧
    (∀ (ζ : HE.Cl ℚ) (n : ℕ), ζ ^ 2 ^ n = 1 → γ ζ = ζ) ∧ c ∉ W ∧ (∃ φ, IsConjugationAndFrobeniusAtFive c φ) ∧ TwoPowerKummerRootCondition W

def K0 : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ h : ℕ, 1 ≤ h ∧
  ∀ (P : ValuationSubring K → Prop) (e : K) (L : ℕ), e ≠ 0 →
    (∀ v, P v → ∃ y : K, v.valuation e = v.valuation (y ^ L)) →
      ∃ α : K, α ≠ 0 ∧ ∀ v, P v → v.valuation (e ^ h) = v.valuation (α ^ L)

def K1q : Prop := ∀ (d : ℕ) (δ : HE.Cl ℚ) (u : ValuationSubring (HE.Cl ℚ)), Squarefree d →
  δ ^ 2 = -(d : HE.Cl ℚ) → IsOddPlace u →
    ∃ (η : HE.Cl ℚ) (i : HE.GK ℚ), η ≠ 0 ∧ HE.InertAt i u ∧ i δ = δ ∧ i η = -η ∧
      (∃ a b : ℚ, η ^ 2 = (a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ) ∧
      ∀ a b : ℚ, (a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ ≠ 0 →
        ∃ k : ℤ, u.valuation ((a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ) = u.valuation ((η ^ 2) ^ k)

def K2 : Prop := ∀ (d : ℕ) (δ : HE.Cl ℚ) (a b : ℚ), Squarefree d → 3 ≤ d → d % 8 ≠ 7 →
  δ ^ 2 = -(d : HE.Cl ℚ) →
  (∀ u : ValuationSubring (HE.Cl ℚ), IsOddPlace u → u.valuation ((a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ) = 1) →
    ∃ (j : ℕ) (m : ℤ), ((a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ) ^ 3 = (-1) ^ j * 2 ^ m

def G0 : Prop := ∀ (d : ℕ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), Squarefree d → 3 ≤ d → d % 8 ≠ 7 →
  δ ^ 2 = -(d : HE.Cl ℚ) → (∀ g, g ∈ W ↔ g δ = δ) → ∃ γ c, IsIndexTwoSubgroupData W γ c

def IsOpenKernelAdditiveCharacter (H : Subgroup (HE.GK ℚ)) {n : ℕ} (D : HE.GK ℚ → ZMod n) : Prop :=
  (∀ g ∈ H, ∀ h ∈ H, D (g * h) = D g + D h) ∧ IsOpen {g | g ∈ H ∧ D g = 0} ∧
    ∀ i ∈ H, ∀ u : ValuationSubring (HE.Cl ℚ), IsOddPlace u → HE.InertAt i u → D i = 0

def Tr : Prop := ∀ (H W : Subgroup (HE.GK ℚ)) (γ : HE.GK ℚ) (n : ℕ) (D : HE.GK ℚ → ZMod n),
  W.index = 2 → γ ∈ H → γ ∉ W → IsOpenKernelAdditiveCharacter (H ⊓ W) D →
    ∃ Ψ : HE.GK ℚ → ZMod n, IsOpenKernelAdditiveCharacter H Ψ ∧
      ∀ x ∈ H, (x ∈ W → Ψ x = D x + D (γ * x * γ⁻¹)) ∧ (x ∉ W → Ψ x = D (x * x))

def P3 : Prop := ∀ (c φ₅ : HE.GK ℚ) (z : HE.Cl ℚ) (H : Subgroup (HE.GK ℚ)) (n : ℕ)
  (Ψ : HE.GK ℚ → ZMod (2 ^ n)), IsConjugationAndFrobeniusAtFive c φ₅ → z ^ 4 = -1 → IsOpenKernelAdditiveCharacter H Ψ →
  (H = ⊤ ∧ Ψ c = 0 ∧ ∃ φ, IsDegreeOneFrobeniusOffS₂ S₂ 3 φ ∧ Ψ φ = 0) ∨
  ((∀ g, g ∈ H ↔ g (z + z⁻¹) = z + z⁻¹) ∧ (∀ h, Ψ (h * c * h⁻¹) = 0) ∧ ∃ φ, IsDegreeOneFrobeniusOffS₂ S₂ 7 φ ∧ Ψ φ = 0) ∨
  ((∀ g, g ∈ H ↔ g (z + z ^ 3) = z + z ^ 3) ∧
    ∀ u : ValuationSubring (HE.Cl ℚ), u.valuation 3 < 1 → ∃ φ, HE.Fr 3 φ u 1 ∧ Ψ φ = 0) →
  ∀ g ∈ H, Ψ g = 0

def UniformiserRootInertiaReduction : Prop := CyclotomicUnitValuationFacts → Q1 → K1q
def InertiaReductionOne : Prop := Q1 → K2
def InertiaReductionOne₂ : Prop := CyclotomicUnitValuationFacts → Q0 → Q1 → Q2 → K0 → K1q → K2 → G0
def InertiaReductionTwo : Prop := CyclotomicUnitValuationFacts → Q1 → N2 → M0 → Tr → P3

end UnramifiedTowerFamily
end G
end PadicSections
