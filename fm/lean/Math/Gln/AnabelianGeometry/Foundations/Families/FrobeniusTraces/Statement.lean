import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.GenusZeroDatum
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusTraces.Rings
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EigenvalueDifference.Statement
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PointSumUnitPart
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.CharacterSumOverRoots
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.EigenvalueFunctions.EulerProductPart02

noncomputable section

namespace PadicSections
namespace G
namespace HR

open ProjectiveLineFamily GenusZeroMaximalIdealLemmas

variable {p l n : ℕ} {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* HE.GK K}

def restrictPlacesToMembers (F : MarkedFamilyData p l n π) : (ValuationSubring (HE.Cl K) → HE.Cl K) →+* ({u // Mem F u} → HE.Cl K) :=
  RingHom.pi fun u => Pi.evalRingHom (fun _ => HE.Cl K) u.val

def DFx (F : MarkedFamilyData p l n π) (m b : ℕ) : Subring (ValuationSubring (HE.Cl K) → HE.Cl K) :=
  ((definableFunctionRing (GenusZeroFamily F m b) 0).map (resMem F m b)).comap (restrictPlacesToMembers F)

def RcHyp (p l n : ℕ) {K : Type} [Field K] (ka : Type) [Field ka] [Finite ka] [CharP ka p] [Algebra ka K]
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (S : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π) : Prop :=
  Hyps p l n π c PL ka S ∧ IsGenusZeroFamilyData p l n π c PL F

def RcLfSh : Prop :=
  ∀ (p l n : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (S : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π),
    RcHyp p l n ka π c S PL F → FamSh F.Fm p

def FrobeniusTraceDefClause : Prop :=
  ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker)
    (S : Set (ValuationSubring K)) (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π),
    RcHyp p l n ka π c S PL F → ∀ (PP : ValuationSubring Qb), PP.valuation (p : Qb) < 1 →
    ∀ RR, IsRingFamilyCalculus p l PP F.Fm RR → PolynomialZeroIndicatorDefinable p l PP F.Fm RR (DFx F) ∧ ContainsCuspFunctions F.Fm (DFx F)

def RcIn (p l n : ℕ) [Fact l.Prime] {K : Type} [Field K] {E : Type} [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] {π : E →* HE.GK K} (F : MarkedFamilyData p l n π) : Prop :=
  (∀ PP : ValuationSubring Qb, PP.valuation (p : Qb) < 1 →
    ∃ RR RP, IsRingFamilyCalculus p l PP F.Fm RR ∧ IsExtendedRingCalculus p l PP F.Fm RR (DFx F) RP) ∧ ContainsCuspFunctions F.Fm (DFx F) ∧
  EigenvalueDifferenceAlmostAllPlaces ∧ UnitRootOpenSubgroup ∧ VirtualEigenvalueFunctions₂.Eu ∧ VirtualEigenvalueFunctions₂.Pw ∧ JacobiPointSumUnitPart ∧ CharSumOverBinomialRoots

def FrobeniusTraceFirstClause : Prop :=
  ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π), RcHyp p l n ka π c S PL F → RcIn p l n F →
    ∀ (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) (D : HE.Datum K), D.PL = PL →
      IsDatumOfFamily p l n π F hF D → HE.FirstRootCondition p l D

def FrobeniusTraceSecondClause : Prop :=
  ∀ (p l n : ℕ) [Fact l.Prime] (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin n → π.ker) (S : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))) (F : MarkedFamilyData p l n π), RcHyp p l n ka π c S PL F → RcIn p l n F →
    GreenBrauerCharacters.Green → ∀ (hF : ∀ (g : HE.GK K) u, Mem F u → Mem F (HE.act g u)) (D : HE.Datum K), D.PL = PL →
      IsDatumOfFamily p l n π F hF D → HE.Rii p l D

def ExistsQbarValuationSubringOverPrime : Prop := ∀ p : ℕ, p.Prime → ∃ PP : ValuationSubring Qb, PP.valuation (p : Qb) < 1

theorem rOutR2_of (hSh : RefinedPlaceCalculusImplication) (hFS : RcLfSh) (hDef : FrobeniusTraceDefClause) (hT : EigenvalueDifferenceImplication) (hUH : UnitRootOpenSubgroupOfUnitRoot) (hEu : VirtualEigenvalueFunctions₂.Eu)
    (hPw : VirtualEigenvalueFunctions₂.Pw) (h7 : JacobiPointSumUnitPart) (hPr : CharSumOverBinomialRoots) (hRi : FrobeniusTraceFirstClause) (hRii : FrobeniusTraceSecondClause) (hexistsValSubring : ExistsQbarValuationSubringOverPrime) : ROutR2 := by
  intro hU hG p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy F hFX hC hF D hDP hLD
  have : Fact l.Prime := ⟨hy.2.1⟩
  have hH : RcHyp p l n ka π c S PL F := ⟨hy, hFX⟩
  have hIn : RcIn p l n F := by
    refine ⟨fun PP hPP => ?_, ?_, hT (hUH hU), hUH hU, hEu, hPw, h7, hPr⟩
    obtain ⟨RR, hRR⟩ := (calc_iff_isRingFamilyCalculus p l PP F.Fm).1 (hC ⟨hy.2.1⟩ PP hPP)
    obtain ⟨hD1, hD2⟩ := hDef p l n ka K E π c S PL F hH PP hPP RR hRR
    obtain ⟨RP, hRP⟩ := hSh p l PP K F.Fm RR (DFx F) hy.1 (hFS p l n ka K E π c S PL F hH) hRR hD1 hD2
    · exact ⟨RR, RP, hRR, hRP⟩
    · obtain ⟨PP, hPP⟩ : ∃ PP : ValuationSubring Qb, PP.valuation (p : Qb) < 1 := hexistsValSubring p hy.1
      obtain ⟨RR, hRR⟩ := (calc_iff_isRingFamilyCalculus p l PP F.Fm).1 (hC ⟨hy.2.1⟩ PP hPP)
      exact (hDef p l n ka K E π c S PL F hH PP hPP RR hRR).2
  exact ⟨hRi p l n ka K E π c S PL F hH hIn hF D hDP hLD,
    hRii p l n ka K E π c S PL F hH hIn hG hF D hDP hLD⟩

end HR
end G
end PadicSections
