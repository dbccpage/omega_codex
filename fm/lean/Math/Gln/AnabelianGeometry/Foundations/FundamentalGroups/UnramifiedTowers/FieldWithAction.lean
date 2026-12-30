import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo
import Gln.AnabelianGeometry.Foundations.NumberFields.JacobiSums.Separation

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def Kx {K : Type} [Field K] {M : Type} [Field M] (κ : HE.Cl K →+* M) {W : Subgroup (HE.GK K)}
    (σ : W →* RingAut M) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring M) (g : W) (y : M)
    (γ : HE.Cl K) : Prop :=
  (∀ a, κ a ∈ V ↔ a ∈ u) ∧ (∀ z, σ g z ∈ V ↔ z ∈ V) ∧ V.valuation (y - κ γ) < 1

def IsFixedRootOfQuotient {K : Type} [Field K] {M : Type} [Field M] (κ : HE.Cl K →+* M) {W : Subgroup (HE.GK K)}
    (σ : W →* RingAut M) (N : ℕ) (a : HE.Cl K) (y θ : M) : Prop :=
  θ ^ N * κ a = y ∧ ∀ g, σ g θ = θ

def IsCompatibleSmoothAction {K : Type} [Field K] (S : Set (ValuationSubring K)) {M : Type} [Field M] (κ : HE.Cl K →+* M)
    {W : Subgroup (HE.GK K)} (σ : W →* RingAut M) (T : M) : Prop :=
  (∀ (g : W) a, σ g (κ a) = κ (g.1 a)) ∧ (∀ y, IsOpen {g : W | σ g y = y}) ∧ (∀ g, σ g T = T) ∧
  (∀ (n : ℕ) (τ : M), τ ^ 2 ^ n = T → (∃ y, y ^ 2 = τ) ∧ ∀ m : ℕ, ∃ y, y ^ 2 ^ m = 1 - τ) ∧
  ∀ (g : W) (u : ValuationSubring (HE.Cl K)), Off S u →
    (HE.InertAt g.1 u → (∃ V : ValuationSubring M, Kx κ σ ⊤ V g T 0) ∧
      ∃ V : ValuationSubring M, Kx κ σ ⊤ V g (T ^ 2) 1) ∧
    ∀ p : ℕ, p.Prime → HE.Fr p g.1 u 1 → ∃ (V : ValuationSubring M) (γ : HE.Cl K),
      Kx κ σ u V g T γ ∧ u.valuation γ = 1 ∧ u.valuation (1 - γ) = 1

def IsCyclotomicRootFamily {K : Type} [Field K] {M : Type} [Field M] (κ : HE.Cl K →+* M) (n : ℕ) (θ : M)
    (f : HE.Cl K → M) : Prop :=
  ∀ ζ : HE.Cl K, ζ ^ 2 ^ n = -1 → f ζ ^ 2 ^ (n + 1) * (1 - κ ζ) = 1 - κ ζ * θ

def RootFamilyExponentRelation {K : Type} [Field K] {M : Type} [Field M] (κ : HE.Cl K →+* M) {W : Subgroup (HE.GK K)}
    (σ : W →* RingAut M) (n : ℕ) (f : HE.Cl K → M) (g : W) (R : ℕ) : Prop :=
  ∃ r : HE.Cl K → ℕ, (∀ ζ : HE.Cl K, ζ ^ 2 ^ n = -1 → σ g (f ζ) = κ (g.1 ζ) ^ r ζ * f (g.1 ζ)) ∧
    R = ∑ᶠ ζ ∈ {ζ : HE.Cl K | ζ ^ 2 ^ n = -1}, r ζ

def CyclotomicUnitValuationFacts : Prop := ForallOpenSubgroupPlaceData fun K _ _ S _ =>
  ((∀ (u : ValuationSubring (HE.Cl K)) (ζ : HE.Cl K) (n : ℕ),
      u.valuation 2 = 1 → ζ ^ 2 ^ n = 1 → ζ ≠ 1 → u.valuation (1 - ζ) = 1) ∧
    ∀ (M : Type) [Field M] (κ : HE.Cl K →+* M) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring M),
      (∀ a : HE.Cl K, κ a ∈ V ↔ a ∈ u) →
        (∀ a : HE.Cl K, V.valuation (κ a) < 1 ↔ u.valuation a < 1) ∧
          ∀ (y : M) (m : ℕ), 1 ≤ m → ∀ a ∈ u, V.valuation (y ^ m - κ a) < 1 →
            ∃ γ ∈ u, γ ^ m = a ∧ V.valuation (y - κ γ) < 1) ∧
  ∀ u : ValuationSubring (HE.Cl K), (Off S u → u.valuation 2 = 1) ∧
    ∀ (p : ℕ) (g : HE.GK K), p.Prime → u ≠ ⊤ → HE.Fr p g u 1 → u.valuation (p : HE.Cl K) < 1

def IsContinuousAdditiveCharacterOffS {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) {n : ℕ}
    (D : W → ZMod n) : Prop :=
  (∀ g h, D (g * h) = D g + D h) ∧ IsOpen {g | D g = 0} ∧
    ∀ (i : W) (u : ValuationSubring (HE.Cl K)), Off S u → HE.InertAt i.1 u → D i = 0

def N1 : Prop := ForallOpenSubgroupPlaceData fun _ _ _ S W => ∀ (n k : ℕ) (D : W → ZMod (2 ^ n)), IsContinuousAdditiveCharacterOffS S W D →
  (k < n → (∀ g, 2 ^ k ∣ (D g).val) → ∃ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ ∧
      (∀ g, ψ g = 1 ↔ 2 ^ (k + 1) ∣ (D g).val) ∧ (n = k + 2 → IsSquareRootCharacter W (-2) ψ → NegOneNotSumTwoSquaresInFixedField W → ψ = 1)) ∧
  (k ≤ n → SmallPrimeHypotheses S W → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S 3 g.1 ∨ IsDegreeOneFrobeniusOffS₂ S 5 g.1 → 2 ^ k ∣ (D g).val) →
    ∀ g, 2 ^ k ∣ (D g).val)

def N2 : Prop := ForallOpenSubgroupPlaceData fun _ _ _ S W => ∀ j m : ℕ, ∃ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ ∧
  IsSquareRootCharacter W ((-1) ^ j * 2 ^ m) ψ ∧ ∀ (p : ℕ) (g : W), p.Prime → IsDegreeOneFrobeniusOffS₂ S p g.1 →
    (p : ℤ) ∣ ((-1) ^ j * 2 ^ m) ^ ((p - 1) / 2) - (ψ g : ℤ)

def ForallFieldsWithAction (X : ∀ (K : Type) [Field K] [NumberField K], Set (ValuationSubring K) → ∀
    (W : Subgroup (HE.GK K)) (M : Type) [Field M], (HE.Cl K →+* M) → (W →* RingAut M) → M → Prop) :
    Prop :=
  ForallOpenSubgroupPlaceData fun K _ _ S W => (∃ u : ValuationSubring (HE.Cl K), Off S u) →
    ∀ (M : Type) [Field M] (κ : HE.Cl K →+* M) (σ : W →* RingAut M) (T : M), IsCompatibleSmoothAction S κ σ T →
      X K S W M κ σ T

def V0 : Prop := ForallFieldsWithAction fun _ _ _ S W M _ κ σ T => ∀ (n j m : ℕ) (y θ : M), y = T ∨ y = 1 - T →
  IsFixedRootOfQuotient κ σ (2 ^ n) ((-1) ^ j * 2 ^ m) y θ →
    ∃ (z : M) (ψ : W →* ℤˣ), z ^ 2 = θ ∧ IsUnramifiedQuadraticCharacter S W ψ ∧ ∀ g, σ g z = ((ψ g : ℤ) : M) * z

def V1 : Prop := ForallFieldsWithAction fun K _ _ S W M _ κ σ _ => ∀ (p m : ℕ) (g : W) (u : ValuationSubring (HE.Cl K))
  (V : ValuationSubring M) (θ : M) (γ : HE.Cl K), p.Prime → Off S u → HE.Fr p g.1 u 1 → 1 ≤ m →
    Kx κ σ u V g (θ ^ m) γ → u.valuation γ = 1 → σ g θ = θ →
    ∃ ξ : HE.Cl K, ξ ^ (p - 1) = 1 ∧ g.1 ξ = ξ ∧ Kx κ σ u V g θ ξ ∧
      ∀ (z : M) (ε : ℤˣ), z ^ 2 = θ → σ g z = ((ε : ℤ) : M) * z →
        ξ ^ ((p - 1) / 2) = ((ε : ℤ) : HE.Cl K)

def V3 : Prop := ForallFieldsWithAction fun _ _ _ S W M _ κ σ T => SmallPrimeHypotheses S W →
  (∃ y θ : M, (y = T ∨ y = 1 - T ∨ y * T = T - 1) ∧ IsFixedRootOfQuotient κ σ 2 (-1) y θ) ∧
    ∀ θ : M, IsFixedRootOfQuotient κ σ 2 (-1) T θ → ∃ θ' : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ'

def V4 : Prop := ForallFieldsWithAction fun K _ _ S W M _ κ σ T => ∀ (n : ℕ) (θ : M), IsFixedRootOfQuotient κ σ (2 ^ n) (-1) T θ →
  ∃ (f : HE.Cl K → M) (D : W → ZMod (2 ^ (n + 1))), IsCyclotomicRootFamily κ n θ f ∧ IsContinuousAdditiveCharacterOffS S W D ∧
    ∀ g, ∃ R : ℕ, RootFamilyExponentRelation κ σ n f g R ∧ D g = (R : ZMod (2 ^ (n + 1)))

def V5 : Prop := ForallFieldsWithAction fun K _ _ S W M _ κ σ _ => ∀ (n m k : ℕ) (θ : M) (f : HE.Cl K → M) (g : W)
  (R : ℕ) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring M) (ξ : HE.Cl K),
    IsCyclotomicRootFamily κ n θ f → RootFamilyExponentRelation κ σ n f g R → Off S u → Kx κ σ u V g θ ξ → g.1 ξ = ξ → ξ ^ 2 ^ m = 1 →
    m ≤ n → m + k = n + 1 →
    2 ^ k ∣ R ∧ ∀ (c m' : ℕ) (δ : HE.Cl K), c = 1 ∨ c = 2 → c ≤ m → m = m' + 1 →
      ξ ^ 2 ^ m' = -1 → δ ^ 2 ^ c = 2 → g.1 δ = -δ → ¬ 2 ^ (k + c) ∣ R

def V6 : Prop := ForallFieldsWithAction fun _ _ _ S W M _ κ σ T => SmallPrimeHypotheses S W → ∀ (n : ℕ) (θ : M), 2 ≤ n →
  IsFixedRootOfQuotient κ σ (2 ^ n) (-1) T θ → ∃ θ' : M, IsFixedRootOfQuotient κ σ (2 ^ (n + 1)) (-1) T θ'

def V7 : Prop := ForallFieldsWithAction fun K _ _ S W M _ κ σ T => SmallPrimeHypotheses S W → ∀ θ : M, IsFixedRootOfQuotient κ σ 4 (-1) T θ →
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring M) (γ : HE.Cl K),
    p.Prime → p % 4 = 1 → Off S u → HE.Fr p g.1 u 1 → Kx κ σ u V g T γ → u.valuation γ = 1 →
      u.valuation (γ + 1) < 1

def TowerActionFirstImplication : Prop := CyclotomicUnitValuationFacts → N2
def TowerActionSecondImplication : Prop := N2 → N1
def TowerActionThirdImplication : Prop := CyclotomicUnitValuationFacts → V0
def TowerActionFourthImplication : Prop := CyclotomicUnitValuationFacts → V1
def TowerActionFifthImplication : Prop := CyclotomicUnitValuationFacts → N2 → V0 → V1 → V3
def TowerActionSixthImplication : Prop := CyclotomicUnitValuationFacts → V4
def TowerActionSeventhImplication : Prop := CyclotomicUnitValuationFacts → V5
def TowerActionEighthImplication : Prop := CyclotomicUnitValuationFacts → N1 → N2 → V0 → V1 → V4 → V5 → V6
def TowerActionSeparationImplication : Prop := CyclotomicUnitValuationFacts → BrumerPadicLogarithms.PrimeFieldSqrtSequenceStartsAtOne → N1 → V1 → V4 → V5 → V6 → V7

end UnramifiedTowerFamily
end G
end PadicSections
