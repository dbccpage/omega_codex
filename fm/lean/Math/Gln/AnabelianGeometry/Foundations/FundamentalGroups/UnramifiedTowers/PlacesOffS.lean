import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.ResiduePoints

noncomputable section

namespace PadicSections
namespace G
namespace UnramifiedTowerFamily

open TwoAdicTowerPoints B HR GenusZeroSpecialisation Fin0

def Off {K : Type} [Field K] (S : Set (ValuationSubring K)) (u : ValuationSubring (HE.Cl K)) : Prop :=
  u ≠ ⊤ ∧ HE.below u ∉ S

def IsUnramifiedQuadraticCharacter {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) (ψ : W →* ℤˣ) :
    Prop :=
  IsOpen (ψ.ker : Set W) ∧ ∀ (i : W) (u : ValuationSubring (HE.Cl K)), Off S u → HE.InertAt i.1 u →
    ψ i = 1

def IsDegreeOneFrobeniusOffS₂ {K : Type} [Field K] (S : Set (ValuationSubring K)) (p : ℕ) (g : HE.GK K) : Prop :=
  ∃ u : ValuationSubring (HE.Cl K), Off S u ∧ HE.Fr p g u 1

def IsSquareRootCharacter {K : Type} [Field K] (W : Subgroup (HE.GK K)) (e : ℤ) (ψ : W →* ℤˣ) : Prop :=
  ∀ δ : HE.Cl K, δ ^ 2 = (e : HE.Cl K) → ∀ g : W, g.1 δ = ((ψ g : ℤ) : HE.Cl K) * δ

def FrobeniusSignCondition {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) (p : ℕ) (e : ℤ) :
    Prop :=
  (∃ g ∈ W, IsDegreeOneFrobeniusOffS₂ S p g) ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ → (∀ g : W, IsDegreeOneFrobeniusOffS₂ S p g.1 → ψ g = 1) →
    ψ = 1 ∨ IsSquareRootCharacter W e ψ

def NegOneNotSumTwoSquaresInFixedField {K : Type} [Field K] (W : Subgroup (HE.GK K)) : Prop :=
  ∀ a b : HE.Cl K, (∀ g ∈ W, g a = a ∧ g b = b) → a ^ 2 + b ^ 2 ≠ -1

def FrobeniusSeventeenInQuadraticKernels {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  ∃ g : W, IsDegreeOneFrobeniusOffS₂ S 17 g.1 ∧ ∀ ψ : W →* ℤˣ, IsUnramifiedQuadraticCharacter S W ψ → ψ g = 1

def PtS {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K))
    (s : W →* TripodPairGroup K 2) : Prop :=
  ∀ (p : ℕ) (g : W) (u : ValuationSubring (HE.Cl K)), p.Prime → Off S u → HE.Fr p g.1 u 1 →
    ∃ (V : ValuationSubring (TM K 2)) (x : HE.Cl K), LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V

def R3 {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  ∀ s : W →* TripodPairGroup K 2, IsSectionInertiaCommuting 2 W S s → PtS S W s ∨ KeepsResiduePointAtDegreeOne 2 W S s →
    ∃ x ∈ ({-1, 2, 2⁻¹} : Set (HE.Cl K)), ∃ V : ValuationSubring (TM K 2),
      LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def SmallPrimeHypotheses {K : Type} [Field K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)) : Prop :=
  FrobeniusSignCondition S W 3 (-2) ∧ FrobeniusSignCondition S W 5 (-1) ∧ (NegOneNotSumTwoSquaresInFixedField W ∨ FrobeniusSeventeenInQuadraticKernels S W)

def ForallOpenSubgroupPlaceData (X : ∀ (K : Type) [Field K] [NumberField K], Set (ValuationSubring K) → Subgroup (HE.GK K) → Prop) :
    Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)) (W : Subgroup (HE.GK K)),
    S.Finite → ContainsPlacesOverPrime 2 S → IsOpen (W : Set (HE.GK K)) → X K S W

def SmallPrimeHypothesesImplication : Prop := ForallOpenSubgroupPlaceData fun _ _ _ S W => SmallPrimeHypotheses S W → R3 S W

def SmallPrimeImplicationFullGroup : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : Set (ValuationSubring K)),
  S.Finite → ContainsPlacesOverPrime 2 S → FrobeniusSignCondition S ⊤ 3 (-2) → FrobeniusSignCondition S ⊤ 5 (-1) → (∀ a b : K, a ^ 2 + b ^ 2 ≠ -1) →
    R3 S ⊤

def SectionsExistAtHarmonicPoints : Prop := ForallOpenSubgroupPlaceData fun K _ _ S W => ∀ x ∈ ({-1, 2, 2⁻¹} : Set (HE.Cl K)),
  ∃ (s : W →* TripodPairGroup K 2) (V : ValuationSubring (TM K 2)),
    IsSectionInertiaCommuting 2 W S s ∧ PtS S W s ∧ LiesOverResiduePoint 2 ⊤ V x ∧ ∀ g, PreservesValuationSubring (s g) V

def One {K : Type} [Field K] (S : Set (ValuationSubring K)) (W W' : Subgroup (HE.GK K)) (δ : HE.Cl K)
    (u₀ : ValuationSubring (HE.Cl K)) : Prop :=
  δ ≠ 0 ∧ (∀ g ∈ W, g (δ ^ 2) = δ ^ 2) ∧ (∀ g, g ∈ W' ↔ g ∈ W ∧ g δ = δ) ∧ Off S u₀ ∧
    (∃ ι ∈ W, HE.InertAt ι u₀ ∧ ι δ = -δ) ∧
    ∀ i ∈ W, ∀ u : ValuationSubring (HE.Cl K), Off S u → HE.InertAt i u → i δ = -δ →
      ∃ h ∈ W, u = HE.act h u₀

def FixesElementAndPlace {K : Type} [Field K] (δ : HE.Cl K) (u₀ : ValuationSubring (HE.Cl K)) (τ : HE.GK K) : Prop :=
  τ δ = δ ∧ HE.act τ u₀ = u₀ ∨ τ δ = -δ ∧ τ * τ = 1

def LocalSubgroupStatement : Prop := ForallOpenSubgroupPlaceData fun K _ _ S W => ∀ (W' : Subgroup (HE.GK K)) (δ : HE.Cl K)
  (u₀ : ValuationSubring (HE.Cl K)) (ε : HE.Cl K) (p : ℕ) (e : ℤ), One S W W' δ u₀ →
    (∀ g ∈ W, IsDegreeOneFrobeniusOffS₂ S p g → g δ = δ) → ε ^ 2 = (e : HE.Cl K) → (∃ τ ∈ W, FixesElementAndPlace δ u₀ τ ∧ τ ε ≠ ε) →
    FrobeniusSignCondition S W p e → FrobeniusSignCondition S W' p e

def IsUnitSquareModThreeAndFive (d : ℤ) : Prop := d % 3 = 1 ∧ (d % 5 = 1 ∨ d % 5 = 4)

def D2 (d : ℤ) : Prop :=
  IsUnitSquareModThreeAndFive d ∧ ∃ q : ℕ, q.Prime ∧ q % 8 = 7 ∧ (d = q ∨ d = 2 * q ∨ d = -q)

def D3 (d : ℤ) : Prop :=
  IsUnitSquareModThreeAndFive d ∧ d ^ 8 % 17 = 1 ∧ ∃ q : ℕ, q.Prime ∧ (q % 8 = 3 ∨ q % 8 = 5) ∧ (d = -q ∨ d = -2 * q)

def D4 (d a b : ℤ) : Prop :=
  D2 d ∧ (∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ 2 * a ∧ a ^ 2 - d * b ^ 2 = -q) ∧
    ∀ r : ℤ, 15 ∣ r ^ 2 - d → IsUnitSquareModThreeAndFive (a + b * r)

def M1 : Prop := SmallPrimeHypotheses S₂ ⊤

def M2 : Prop := ∀ (d : ℤ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D2 d → δ ^ 2 = (d : HE.Cl ℚ) →
  (∀ g, g ∈ W ↔ g δ = δ) → SmallPrimeHypotheses S₂ W

def M3 : Prop := ∀ (d : ℤ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D3 d → δ ^ 2 = (d : HE.Cl ℚ) →
  (∀ g, g ∈ W ↔ g δ = δ) → SmallPrimeHypotheses S₂ W

def M4 : Prop := ∀ (d a b : ℤ) (δ η : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D4 d a b →
  δ ^ 2 = (d : HE.Cl ℚ) → η ^ 2 = (a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ → (∀ g, g ∈ W ↔ g η = η) →
    SmallPrimeHypotheses S₂ W

def QuadraticParametersInfinite : Prop := D2 31 ∧ D2 (-71) ∧ D3 (-26) ∧ D4 31 25 6 ∧ {d | D2 d ∧ 0 < d}.Infinite ∧
  {d | D2 d ∧ d < 0}.Infinite

def RationalAndQuadraticFieldCases : Prop := R3 S₂ ⊤ ∧
  (∀ (d : ℤ) (δ : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D2 d ∨ D3 d → δ ^ 2 = (d : HE.Cl ℚ) →
    (∀ g, g ∈ W ↔ g δ = δ) → R3 S₂ W) ∧
  ∀ (d a b : ℤ) (δ η : HE.Cl ℚ) (W : Subgroup (HE.GK ℚ)), D4 d a b →
    δ ^ 2 = (d : HE.Cl ℚ) → η ^ 2 = (a : HE.Cl ℚ) + (b : HE.Cl ℚ) * δ → (∀ g, g ∈ W ↔ g η = η) →
      R3 S₂ W

end UnramifiedTowerFamily
end G
end PadicSections
