import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.FamilyCalculus
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.Defs

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

variable {p l n : ℕ} {K : Type} [Field K] {E0 : Type} [Group E0] [TopologicalSpace E0]
  [IsTopologicalGroup E0] {π : E0 →* HE.GK K} {c0 : Fin n → π.ker} {S : Set (ValuationSubring K)}
  {PL : Set (ValuationSubring (HE.Cl K))} {C : CurveFamilyAnyGenus p l n K π} {Gp : Subgroup (HE.GK K)}
  {Gla : ℕ → ℕ → Subgroup (HE.GK K)} {m b : ℕ}

def ccPt {r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) : PlaceTuplePoints C r :=
  ⟨x.1.s, x.2.1, fun j => labelledPlace p l n x (Sum.inr j)⟩

def isPointElementOverPower (T : VcTowG p l n K E0 π c0 S PL C Gp) {r : ℕ} (x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r) (h : T.E r) :
    Prop :=
  hasAdmittedFamilyWitness T r (ccPt x) h ∧ ∃ g' : Gp, (g' : HE.GK K) = x.1.g ^ (x.2.1 / x.1.d) ∧ vcDownG T r h = T.q g'

def ccDat (T : VcTowG p l n K E0 π c0 S PL C Gp) (r : ℕ) : Set (T.E r) :=
  {h | ∃ x : PlaceTuplePoints C r, hasAdmittedFamilyWitness T r x h}

def ccHs (T : VcTowG p l n K E0 π c0 S PL C Gp) (Gla : ℕ → ℕ → Subgroup (HE.GK K)) (m b r : ℕ) :
    Subgroup (T.E r) :=
  (((Gla m b).subgroupOf Gp).map T.q).comap (vcDownG T r)

theorem mem_ccDat_of_ccOv (T : VcTowG p l n K E0 π c0 S PL C Gp) {r : ℕ} {x : PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r}
    {h : T.E r} (hv : isPointElementOverPower T x h) : h ∈ ccDat T r := ⟨ccPt x, hv.1⟩

def pointFunctionsOfGroupFunctions [Fact l.Prime] (T : VcTowG p l n K E0 π c0 S PL C Gp) (Gla : ℕ → ℕ → Subgroup (HE.GK K))
    (m b : ℕ) (io : Qb →+* PadicAlgCl l) (PP : ValuationSubring Qb) (r : ℕ) :
    Set (PointTupleWithDegree (CurveFamilyPointData C PL Gla m b) r → UnitsGroupRing₂) :=
  {e | ∃ f ∈ VirtualEigenvalueFunctions₂.VirtualEigenvalueFunctions l (ccDat T r) (ccHs T Gla m b r) io PP, ∀ x ∈ AXs (CurveFamilyPointData C PL Gla m b) r,
    ∀ (h : T.E r) (hv : isPointElementOverPower T x h) (hH : h ∈ ccHs T Gla m b r), e x = f ⟨⟨h, hH⟩, mem_ccDat_of_ccOv T hv⟩}

end HR
end G
end PadicSections
