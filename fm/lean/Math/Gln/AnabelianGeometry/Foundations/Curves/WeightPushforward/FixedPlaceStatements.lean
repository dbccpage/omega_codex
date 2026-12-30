import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.WeightPushforward.Statement

noncomputable section

namespace PadicSections
namespace G
namespace CcGEightD

open B HR

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

variable (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) [Fact l.Prime] (PP : ValuationSubring Qb)

def FixedPlaceCountFormula : Prop :=
  ∀ r x al ph e, T.Wt r x al ph e → ∃ A : Multiset Qbˣ, A.card = 2 * C.g ∧
    ∀ k, 1 ≤ k → ∀ th, isFrobeniusTransport C (Gla 1 1) x.1 (x.2.1 * k) th →
      vcOverTh C x.1 x.2.2 th ((ph : RingAut (puncturedTowerField (l := l) C x.1 x.2.2)) ^ k) →
      (ccFix x th).Finite ∧ ((ccFix x th).ncard : Qb) =
        (p : Qb) ^ (x.2.1 * k) + 1 - (A.map fun a : Qbˣ => (a : Qb) ^ k).sum - ((n + r : ℕ) : Qb)

def FrobeniusStabilizesPlaceOverFixed : Prop :=
  ∀ r x al ph e, T.Wt r x al ph e → ∀ th, isFrobeniusTransport C (Gla 1 1) x.1 x.2.1 th → vcOverTh C x.1 x.2.2 th ph →
    ∃ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
      ∀ y ∈ ccFix x th, familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y

def InducedWeightEffectiveBounded : Prop :=
  ∀ (Hs' U : Subgroup (T.E 1)), U ≤ Hs' → (U.subgroupOf Hs').FiniteIndex → ∃ B : ℕ,
    ∀ h, (∀ y, 0 ≤ (uMap PP (VirtualEigenvalueFunctions₂.IndF (ccDat T 1) Hs' U (fun _ => 1) h)).coeff y) ∧
      ((uMap PP (VirtualEigenvalueFunctions₂.IndF (ccDat T 1) Hs' U (fun _ => 1) h)).coeff.sum fun _ m => m) ≤ (B : ℤ)

end CcGEightD
end G
end PadicSections

end
