import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroDatum
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def kEq (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) (g : HE.GK K) :
    kF (K := K) p ≃+* kF (K := K) p where
  toFun x := ⟨g x, hk g x x.2⟩
  invFun x := ⟨g.symm x, hk g.symm x x.2⟩
  left_inv x := by ext; simp
  right_inv x := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

def trG (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) (g : HE.GK K) :
    RatFunc (kF (K := K) p) ≃+* RatFunc (kF (K := K) p) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv (kEq hk g))

def gOf (F : MarkedFamilyData p l n π)
    (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
    (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
    (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p) : CurveFamilyAnyGenus p l n K π where
  g := 0
  L _ := RatFunc (kF (K := K) p)
  A _ := AlgebraicClosure (RatFunc (kF (K := K) p))
  S s c := placeOverPoint (F.aK s c) (hP s c)
  al s := by rw [hS s]; exact F.al s
  tr g _ _ _ := trG hk g


section Bridge

variable (F : MarkedFamilyData p l n π)
  (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
  (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
  (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p)
  (PL : Set (ValuationSubring (HE.Cl K)))

def FamilyPointCorresponds {m b r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData (gOf F hP hS hk) PL F.Fm.Gla m b) r) (x' : PlaceDegreeTuple K r) : Prop :=
  x.1.s = x'.1 ∧ x.2.1 = x'.2.1 ∧ ∀ j, ∃ hc : x'.2.2 j ∈ kF (K := K) p,
    OverPt (some ⟨x'.2.2 j, hc⟩) (⟨(x.2.2 j).1, (x.2.2 j).2.2.1, (x.2.2 j).2.1⟩ :
      B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)))

def pointRelationOfFamily (m b j r : ℕ) (x y : PointTupleWithDegree (CurveFamilyPointData (gOf F hP hS hk) PL F.Fm.Gla m b) r) : Prop :=
  ∃ x' y' : PlaceDegreeTuple K r, FamilyPointCorresponds F hP hS hk PL x x' ∧ FamilyPointCorresponds F hP hS hk PL y y' ∧ F.Fm.same m b j r x' y'

open Classical in
def rootAsConstant (b : ℕ) (s : ValuationSubring (HE.Cl K)) : kF (K := K) p :=
  if h : F.Fm.ze b s ∈ kF (K := K) p then ⟨_, h⟩ else 1

end Bridge

def GenusZeroCalculusTransfer : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), Hyps p l n π c PL ka S →
    ∀ F : MarkedFamilyData p l n π, IsGenusZeroFamilyData p l n π c PL F →
    ∀ (hP : ∀ s c, ∃ V : B.HPlace (kF (K := K) p) (RatFunc (kF (K := K) p)), OverPt (F.aK s c) V)
      (hS : ∀ s, Set.range (fun c => placeOverPoint (F.aK s c) (hP s c)) = ptS (F.aK s))
      (hk : ∀ (g : HE.GK K) (x : HE.Cl K), x ∈ kF (K := K) p → g x ∈ kF (K := K) p)
      (_ : Fact l.Prime) (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
      FamilyCalculusWithZeros p l n PP (gOf F hP hS hk) PL F.Fm.Gla (rootAsConstant F) (pointRelationOfFamily F hP hS hk PL) 0 → Calc p l PP F.Fm

end HR
end G
end PadicSections
