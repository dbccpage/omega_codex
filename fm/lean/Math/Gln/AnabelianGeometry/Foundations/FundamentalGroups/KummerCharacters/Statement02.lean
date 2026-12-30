import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProEllQuotient.InertiaMatchingLemmas
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroTame.PointsReduction

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

def DualCharactersModPrimePower : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    3 ≤ n → HR.PtNorm a → ∀ x : Fin n → HR.MarkedLineGaloisGroup l a,
    (∀ i, ∃ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 ∧
      (Subgroup.zpowers (x i)).topologicalClosure = twStab W) →
    ∀ c : ℕ, 1 ≤ c →
      (∃ δ : Fin n → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c))), (∀ i, Continuous (δ i)) ∧
        ∀ i m : Fin n, i.1 ≠ 2 → m.1 ≠ 2 →
          δ i (x m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ c)) else 0)) ∧
      ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ c)), Continuous χ → Continuous χ' →
        (∀ m : Fin n, m.1 ≠ 2 → χ (x m) = χ' (x m)) → χ = χ'

def InertiaFixesKummerRootOtherPoint : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    HR.PtNorm a → ∀ (i m : Fin n) (ai : HE.Cl K), a i = some ai → m ≠ i → m.1 ≠ 2 →
    ∀ (c : ℕ) (y : HR.MarkedLineTower l a), y ^ (l ^ c) = HR.tM l a - HR.cM l a ai →
    ∀ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a m) V} _ W.1 →
      ∀ σ ∈ twStab W, σ y = y

def InertiaMovesKummerRootPrimitively : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    HR.PtNorm a → ∀ (i : Fin n) (ai : HE.Cl K), a i = some ai →
    ∀ (c : ℕ) (y : HR.MarkedLineTower l a), y ^ (l ^ c) = HR.tM l a - HR.cM l a ai →
    ∀ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 →
      ∃ σ ∈ twStab W, ∃ ζ : HE.Cl K, IsPrimitiveRoot ζ (l ^ c) ∧ σ y = HR.cM l a ζ * y

def KummerRootExists : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    HR.PtNorm a → ∀ (i : Fin n) (ai : HE.Cl K), a i = some ai → ∀ c : ℕ,
    ∃ y : HR.MarkedLineTower l a, y ^ (l ^ c) = HR.tM l a - HR.cM l a ai

def LiftStabilizesPlace : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (g : HE.GK K),
    (∀ i, Option.map (⇑g) (a i) = a i) → ∀ i : Fin n,
    ∀ W : towerPlace (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l (HR.ptS a),
      twOverSet (HE.Cl K) (RatFunc (HE.Cl K)) {V | HR.OverPt (a i) V} _ W.1 →
      ∃ gh : HR.MarkedLineTower l a ≃+* HR.MarkedLineTower l a, HR.FixesLineCoordinate l a gh ∧ (∀ x : HE.Cl K, gh (HR.cM l a x) = HR.cM l a (g x)) ∧
        ∀ y, gh y ∈ W.1 ↔ y ∈ W.1

def KummerTowerRootsOfUnityConstant : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)), l.Prime → (l : HE.Cl K) ≠ 0 →
    ∀ (c : ℕ) (z : HR.MarkedLineTower l a), z ^ (l ^ c) = 1 → ∃ ζ : HE.Cl K, ζ ^ (l ^ c) = 1 ∧ z = HR.cM l a ζ

def KummerTowerStabilizerOpen : Prop :=
  ∀ (K : Type) [Field K] (l n : ℕ) (a : Fin n → Option (HE.Cl K)) (y : HR.MarkedLineTower l a),
    IsOpen {σ : HR.MarkedLineGaloisGroup l a | σ y = y}

end GenusZeroPrimeToP
end G
end PadicSections
