import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerInstance.Statement

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

section CcGrpS

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}

def witnessPointPlace {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {m b : ℕ} {w : FrobeniusWitness C PL Gla m b} (y : PtG w) :
    HPlace (kF (K := K) p) (C.L w.s) :=
  ⟨y.1, y.2.2.1, y.2.1⟩

open Classical in
def ccEv {H : Type} [Group H] {Dat : Set H} {Hs : Subgroup H} (f : VirtualEigenvalueFunctions₂.SubgroupData Dat Hs → UnitsGroupRing₂) (h : H) : UnitsGroupRing₂ :=
  if hh : h ∈ Hs ∧ h ∈ Dat then f ⟨⟨h, hh.1⟩, hh.2⟩ else 0

def ccFix {r : ℕ} (x : PlaceTuplePoints C r) (th : C.L x.1 ≃+* C.L x.1) : Set (HPlace (kF (K := K) p) (C.L x.1)) :=
  {y | (∀ i, C.S x.1 i ≠ y) ∧ (∀ j, x.2.2 j ≠ y) ∧ isFixedPlace₂ C x.1 th y}

variable (T : VcTowG p l n K E0 π c0 S PL C Gp) [Fact l.Prime] (io : Qb →+* PadicAlgCl l)
  (PP : ValuationSubring Qb)

def pushforwardSumFixedPlaces : Prop :=
  ∀ r (Hs : Subgroup (T.E r)), IsOpen (Hs : Set (T.E r)) →
  ∀ f ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T (r + 1)) (Hs.comap (T.pr r)) io PP,
  ∃ f' ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T r) Hs io PP,
    ∀ x al ph e, T.Wt r x al ph e → T.pr r e ∈ Hs → ∀ th, isFrobeniusTransport C Gp x.1 x.2.1 th →
      vcOverTh C x.1 x.2.2 th ph →
      ∀ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
        (∀ y ∈ ccFix x th, familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y) →
        groupRingSumHom (ccEv f' (T.pr r e)) =
          ∑ᶠ y ∈ ccFix x th, groupRingSumHom (ccEv f (((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e))

def weightEffectiveBoundedRank : Prop :=
  ∀ r (Hs : Subgroup (T.E r)), IsOpen (Hs : Set (T.E r)) → ∃ B' : ℕ,
  ∃ w ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T (r + 1)) (Hs.comap (T.pr r)) io PP,
  ∃ w' ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T r) Hs io PP,
    (∀ x al ph e, T.Wt r x al ph e → T.pr r e ∈ Hs → ∀ th, isFrobeniusTransport C Gp x.1 x.2.1 th →
      vcOverTh C x.1 x.2.2 th ph →
      ∀ ga : HPlace (kF (K := K) p) (C.L x.1) → puncturedTowerGaloisGroup (l := l) C x.1 x.2.2,
        (∀ y ∈ ccFix x th, familyCompKeepsPlaceOver x.1 x.2.2 ph (ga y) y) →
        groupRingSumHom (ccEv w' (T.pr r e)) =
          ∑ᶠ y ∈ ccFix x th, groupRingSumHom (ccEv w (((al (ga y) : (T.pr r).ker) : T.E (r + 1)) * e))) ∧
    (∀ h, EffLe (uMap PP (w h)) B') ∧ ∀ h, ∃ e, uMap PP (w' h) = -e ∧ EffLe e B'

def ccRk {r : ℕ} {x : PlaceTuplePoints C r} (al : puncturedTowerGaloisGroup (l := l) C x.1 x.2.2 ≃ₜ* (T.pr r).ker)
    (U : Subgroup (T.pr r).ker) : ℕ :=
  letI : Algebra (kF (K := K) p) (IntermediateField.fixedField (U.comap al.toMulEquiv.toMonoidHom)) :=
    ((algebraMap (C.L x.1) (IntermediateField.fixedField (U.comap al.toMulEquiv.toMonoidHom))).comp
      (algebraMap (kF (K := K) p) (C.L x.1))).toAlgebra
  Nat.card (Pic0Tors (kF (K := K) p) (IntermediateField.fixedField (U.comap al.toMulEquiv.toMonoidHom))
    (ringChar (kF (K := K) p)))

open Classical in
def rankIndicatorFunctionExists : Prop :=
  ∀ r (Hs : Subgroup (T.E r)), IsOpen (Hs : Set (T.E r)) → ∀ (j : ℕ)
    (OO : Set (Subgroup (T.pr r).ker → ℕ)),
    (∀ y ∈ Hs.comap (T.pr r), ∀ ρ ∈ OO, (fun U => ρ (U.map (towerKernelConjEquiv T r y).toMulEquiv.toMonoidHom)) ∈ OO) →
    ∃ f ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T r) Hs io PP, ∀ x al ph e, T.Wt r x al ph e → T.pr r e ∈ Hs →
      uMap PP (ccEv f (T.pr r e)) =
        if (fun U => ccRk T al (U ⊔ FrattiniFrame.frattiniSeries₂ (T.pr r).ker l j)) ∈ OO then 1 else 0

end CcGrpS

section CcDescS

variable (p l : ℕ) [Fact l.Prime] (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb)

open Classical in
def ccDescL : Prop :=
  p.Prime → PP.valuation (p : Qb) < 1 →
  ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (Dat : Set H) (Hs H' : Subgroup H),
    H' ≤ Hs → IsOpen (H' : Set H) → (H'.subgroupOf Hs).Normal → (H'.subgroupOf Hs).FiniteIndex → VirtualEigenvalueFunctions₂.IsPowConjClosed Dat → ∀ Z : Set H, Z ⊆ Dat →
    (∀ h ∈ Z, ∀ g ∈ Hs, g * h * g⁻¹ ∈ Z) → (∀ h ∈ Dat, h ∈ Hs → ∀ k : ℕ, 1 ≤ k → (h ∈ Z ↔ h ^ k ∈ Z)) →
    (∃ f' ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l Dat H' io PP, ∀ h, uMap PP (f' h) = if (h.1 : H) ∈ Z then 1 else 0) →
    ∃ f ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l Dat Hs io PP, ∀ h, uMap PP (f h) = if (h.1 : H) ∈ Z then 1 else 0

end CcDescS

section CcINS

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gla : ℕ → ℕ → Subgroup (HE.GK K)}

def elementIsWitnessProjection (T : VcTowG p l n K E0 π c0 S PL C (Gla 1 1)) (m b : ℕ) : Prop :=
  ∀ r, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r, ∀ h, isPointElementOverPower T x h → h ∈ ccHs T Gla m b r →
    ∃ (al : puncturedTowerGaloisGroup (l := l) C (ccPt x).1 (ccPt x).2.2 ≃ₜ* (T.pr r).ker)
      (ph : puncturedTowerField (l := l) C (ccPt x).1 (ccPt x).2.2 ≃+* puncturedTowerField (l := l) C (ccPt x).1 (ccPt x).2.2)
      (e : T.E (r + 1)), T.Wt r (ccPt x) al ph e ∧ T.pr r e = h ∧
      ∃ th, isFrobeniusTransport C (Gla 1 1) (ccPt x).1 (ccPt x).2.1 th ∧ vcOverTh C (ccPt x).1 (ccPt x).2.2 th ph ∧
        (∀ y : PtG x.1, y ∈ NewFrobeniusFixedPoints (CurveFamilyPointData C PL Gla m b) x x.2.1 ↔ witnessPointPlace y ∈ ccFix (ccPt x) th) ∧
        (∀ V ∈ ccFix (ccPt x) th, ∃ y : PtG x.1, witnessPointPlace y = V) ∧
        ∀ y ∈ NewFrobeniusFixedPoints (CurveFamilyPointData C PL Gla m b) x x.2.1, ∀ ga, familyCompKeepsPlaceOver (ccPt x).1 (ccPt x).2.2 ph ga (witnessPointPlace y) →
          isPointElementOverPower T (⟨x.1, x.2.1, Fin.snoc x.2.2 y⟩ : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) (r + 1))
              (((al ga : (T.pr r).ker) : T.E (r + 1)) * e) ∧
            ((al ga : (T.pr r).ker) : T.E (r + 1)) * e ∈ ccHs T Gla m b (r + 1)

end CcINS

end HR
end G
end PadicSections
