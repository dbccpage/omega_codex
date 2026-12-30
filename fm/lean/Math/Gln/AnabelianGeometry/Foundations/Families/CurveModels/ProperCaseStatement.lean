import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGeneraReduction

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B

def LawG0Core : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ → CurveRealizationConclusion l 0 g π c

def CurveModelExistenceProperCase : Prop :=
  ∀ (p l g : ℕ) (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K]
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (π : E →* HE.GK K) (c : Fin 0 → π.ker) (S₀ : Set (ValuationSubring K))
    (PL : Set (ValuationSubring (HE.Cl K))), AllGeneraHypotheses p l 0 g π c PL ka S₀ →
    ∃ D : HE.Datum K, D.PL = PL ∧ HE.OmAx l D ∧ HE.EvAx p D ∧ IsLinkedDatumAllGenera p l 0 g π c PL D ∧
      (AllElementsConstant p D ∨ (HE.FirstRootCondition p l D ∧ HE.Rii p l D))

theorem lawG0Core_of_curveModelExistenceProperCase (hN : LocalFieldExtensionStatement) (hH : UnramifiedRankTwoRepExists) (h0 : FiniteFieldElementStatement) (hF : CurveModelExistenceProperCase) (hA : AlgebraicCaseAllGenera) (h3 : AlgebraicOfDegreeCondition)
    (h4 : F4G) : LawG0Core := by
  intro p l g ka K _ _ _ _ _ E _ _ _ _ _ _ π c S₀ PL hy
  obtain ⟨hp, hl, hpl, hK, hπ, hs, hS, hI, hPL, hD, hFr⟩ := hy
  have hy : AllGeneraHypotheses p l 0 g π c PL ka S₀ := ⟨hp, hl, hpl, hK, hπ, hs, hS, hI, hPL, hD, hFr⟩
  obtain ⟨D, hDP, hO, hE, hL, hX⟩ := hF p l g ka K E π c S₀ PL hy
  have hPl : HE.HasStableValuationRing D := by
    rcases hX with hAlg | ⟨hRi, hRii⟩
    · exact hA p l 0 g ka K E π c S₀ PL hy D hDP hO hE hL hAlg
    · have hR : HE.DensityEvaluationRootConditions p l D := ⟨(den_iff_isDensePlaceSet p D).2 (hDP ▸ hD), hO, hE, hRi, hRii⟩
      have hK0 := exists_kummerCharacters_of_hypotheses hR (kummerCharacterHypotheses_of_isFunField p l hp hl hpl ka K hK D hR)
      rcases compatibleDegreeReconstruction_of_degreeUpgrades PadicSections.e0 degreeUpgradesToCompatible_holds FunctionFieldChebotarev.weak_chebotarev_holds hN hH h0 p l hp hl hpl ka K hK D hR with h | h
      · exact h
      · exact hA p l 0 g ka K E π c S₀ PL hy D hDP hO hE hL (h3 p l 0 g ka K E π c S₀ PL hy D hDP hR hL hK0 h)
  exact h4 p l 0 g ka K E π c S₀ PL hy D hDP hO hE hL hPl

end HR
end G
end PadicSections
