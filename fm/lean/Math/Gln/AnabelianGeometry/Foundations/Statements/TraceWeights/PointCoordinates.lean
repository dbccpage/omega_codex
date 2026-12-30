import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedTowers.PlacesOffS
import Gln.AnabelianGeometry.Foundations.Curves.TowerPoints.ArithmeticAtTwo

noncomputable section

namespace PadicSections
namespace G
namespace TwoAdicTraceWeights

open TwoAdicTowerPoints UnramifiedTowerFamily B HR GenusZeroSpecialisation Fin0
open Classical

def co {K : Type} [Field K] {C : WeierstrassCurve.Affine K} : C.Point → Option (K × K)
  | .zero => none
  | .some (x := x) (y := y) _ => some (x, y)

def Tq {K : Type} [Field K] {C : WeierstrassCurve.Affine K} (P : ℕ → Fin 2 → C.Point) : Prop :=
  P 0 = 0 ∧ ∀ n, (∀ i, 2 • P (n + 1) i = P n i) ∧ ∀ a : Fin 2 → ℤ, ∑ i, a i • P n i = 0 → ∀ i, (2 : ℤ) ^ n ∣ a i

def ActsByTwoAdicMatrix {K : Type} [Field K] {C : WeierstrassCurve.Affine K} (P : ℕ → Fin 2 → C.Point) (φ : K → K)
    (A : GL (Fin 2) ℤ_[2]) : Prop :=
  ∀ (n : ℕ) (j : Fin 2) (a : Fin 2 → ℤ), (∀ i, (2 : ℤ_[2]) ^ n ∣ A.1 i j - (a i : ℤ_[2])) →
    co (∑ i, a i • P n i) = (co (P n j)).map (Prod.map φ φ)

def IsComplexConjugation₇ (c : HE.GK ℚ) : Prop := ∃ ι : HE.Cl ℚ →+* ℂ, ∀ x, ι (c x) = star (ι x)

def IsOpenTwoPowerIndexWithConjugations (W : Subgroup (HE.GK ℚ)) : Prop :=
  IsOpen (W : Set (HE.GK ℚ)) ∧ (∀ c, IsComplexConjugation₇ c → c ∈ W) ∧ ∃ k : ℕ, W.normalCore.index = 2 ^ k

def M2 (A : GL (Fin 2) ℤ_[2]) : Prop := ∀ i j, (2 : ℤ_[2]) ∣ (A.1 - 1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j

def IsCyclotomicDeterminant (g : HE.GK ℚ) (A : GL (Fin 2) ℤ_[2]) : Prop :=
  ∀ (n a : ℕ) (ζ : HE.Cl ℚ), ζ ^ 2 ^ n = 1 → (2 : ℤ_[2]) ^ n ∣ A.1.det - (a : ℤ_[2]) → g ζ = ζ ^ a

def TraceWeightNamedInput : Prop := ∀ (W : Subgroup (HE.GK ℚ)) (S : Set (ValuationSubring ℚ)) (r : W →* GL (Fin 2) ℤ_[2]),
  IsOpenTwoPowerIndexWithConjugations W → S.Finite → Continuous r → (∀ g, M2 (r g) ∧ IsCyclotomicDeterminant g.1 (r g)) →
  (∀ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u → HE.InertAt g.1 u →
    (r g).1.trace ^ 2 = 4 ∧ (Off S u → r g = 1)) →
  (∃ (g : W) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u ∧ HE.InertAt g.1 u ∧ r g ^ 2 ≠ 1) →
  (∀ (p f : ℕ) (g : W) (u : ValuationSubring (HE.Cl ℚ)), p.Prime → 1 ≤ f → Off S u → HE.Fr p g.1 u f →
    ∃ a : ℤ, (r g).1.trace = (a : ℤ_[2]) ∧ a ^ 2 ≤ 4 * (p : ℤ) ^ f) →
  ∃ (C : WeierstrassCurve.Affine (HE.Cl ℚ)) (P : ℕ → Fin 2 → C.Point), C.Δ ≠ 0 ∧
    (∀ g ∈ W, C.map (g : HE.Cl ℚ →+* HE.Cl ℚ) = C) ∧ Tq P ∧ ∀ g : W, ActsByTwoAdicMatrix P ⇑g.1 (r g)

def CentralizesProjectionKernel₂ (e : TripodPairGroup ℚ 2) : Prop := ∀ f ∈ (Tpi ℚ 2).ker, e * f = f * e

def RationalSectionPointCoordinates : Prop := ∀ (S : Set (ValuationSubring ℚ)) (s : (⊤ : Subgroup (HE.GK ℚ)) →* TripodPairGroup ℚ 2),
  S.Finite → ContainsPlacesOverPrime 2 S → IsSectionInertiaCommuting 2 ⊤ S s → PtS S ⊤ s ∨ KeepsResiduePointAtDegreeOne 2 ⊤ S s →
  (∃ (g : (⊤ : Subgroup (HE.GK ℚ))) (u : ValuationSubring (HE.Cl ℚ)), IsOddPlace u ∧ HE.InertAt g.1 u ∧ ¬ CentralizesProjectionKernel₂ (s g)) ∨
    (∃ (g : (⊤ : Subgroup (HE.GK ℚ))) (u : ValuationSubring (HE.Cl ℚ)) (V : ValuationSubring (TM ℚ 2))
      (x : HE.Cl ℚ), u ≠ ⊤ ∧ HE.Fr 5 g.1 u 1 ∧ LiesOverResiduePoint 2 u V x ∧ PreservesValuationSubring (s g) V) →
  ∃ (x : ℚ) (V : ValuationSubring (TM ℚ 2)), LiesOverResiduePoint 2 ⊤ V (x : HE.Cl ℚ) ∧ ∀ g, PreservesValuationSubring (s g) V

end TwoAdicTraceWeights
end G
end PadicSections
