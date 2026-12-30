import Gln.AnabelianGeometry.Foundations.Statements.SectionsOfLine.AlgebraicOverFunctionField

namespace PadicSections
namespace G
namespace PuncturedLineSections

open B Polynomial

structure AlgebraicSectionHypotheses : Prop where
  dk : AuxiliaryStatementTwo
  rd : SingleSingularTerm
  py : CharPPolynomialIdentity
  uq : AlgebraicSectionUniqueness
  ci : CiOf
  ch : ExponentOneHalfReduction
  c4 : SectionFourPointsReduction
  cn : SectionManyPointsReduction

theorem conclusion_of_algebraicSectionHypotheses (L : AlgebraicSectionHypotheses) : AuxiliaryStatementFive :=
  L.cn (L.c4 L.uq (L.ci L.dk L.rd L.py) (L.ch L.rd))

end PuncturedLineSections
end G
end PadicSections
