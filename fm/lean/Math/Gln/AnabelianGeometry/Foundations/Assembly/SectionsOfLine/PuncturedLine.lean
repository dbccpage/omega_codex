import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.PuncturedLine

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B HR AffineCurveCorrespondences

structure PuncturedLineSectionHypotheses : Prop where
  graphDichotomyOpenSubgroup : GraphDichotomyOpenSubgroupReduction
  ps : PsOf
  tq : AuxiliaryStatementOne
  auxiliary_statement : PuncturedLineSectionOfGraphDichotomy

theorem graphDichotomy_and_sectionKeepingSubfield (L : PuncturedLineSectionHypotheses) (hD : GraphDichotomy) (hBr : Br) (hKc : AffineCurveCorrespondences.KummerCharacterDataExists₂) (hTm : Tm) (hEa4 : DivisorsDetectExponents) :
    GraphDichotomyOnOpenSubgroup ∧ SectionKeepingSubfield ∧ PuncturedLineSectionProperty :=
  ⟨L.graphDichotomyOpenSubgroup hD, L.ps hBr hKc hTm hEa4, L.auxiliary_statement L.tq (L.graphDichotomyOpenSubgroup hD)⟩

end PuncturedLineSections
end G
end PadicSections
