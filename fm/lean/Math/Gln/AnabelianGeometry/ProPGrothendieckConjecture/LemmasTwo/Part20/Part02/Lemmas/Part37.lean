import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.GaloisActionOnZeros.NormalSubgroupFixingZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.SmallGroups.AbsoluteGroupNotSmall
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.PadicSeriesOnSheets.CharacterAndRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Vertex.Values
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.SheetsAndReduction.Levels
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.KummerClasses.Lifting.RootsOfAllOrders

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise

theorem valuesExistUnitValueOnto_holds : ValuesExistUnitValueOnto := by
  intro p _ X p2 A
  refine ⟨fun η e d zη zo => ?_, fun e s h u => ?_⟩
  · obtain ⟨N, -, gN, fN⟩ := CurvesOverTowers.exists_normal_closedSubgroupSmCondition_fixing_zero p2 CurvesOverTowers.smallGroupProperties_holds CurvesOverTowers.smallTowerSecondLemma_holds zo
    have ok := zo.1 η zη
    obtain ⟨S, fS, hS⟩ := (CurvesOverTowers.kummer_vertex_values_of_lemma CurvesOverTowers.levelsRanksParameters_holds p X p2 A 2 η e 0 d p2.symm zη ok).1
    refine ⟨S, N, fS, gN, fun g gS gi gK => ?_⟩
    obtain ⟨x, y, v⟩ := (hS g gS ⟨gi.1, gi.2.1, gi.2.2.1, gi.2.2.2 e ok.2.2.1.2.2.1, map_zero _⟩).2 (fN _ gK)
    have y0 : y = 0 := by
      obtain ⟨u, -, a, a', a'', -, -, -, -, -, hy⟩ := v
      rw [hy, zo.2.2.1]; simp
    exact ⟨x, y0 ▸ v⟩
  · by_cases j : s ∈ A.J
    · exact CurvesOverTowers.class_surjective_of_isUnit_apply p2 h j u
    · exact (not_isUnit_zero (h.2.1 s j ▸ u)).elim
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
