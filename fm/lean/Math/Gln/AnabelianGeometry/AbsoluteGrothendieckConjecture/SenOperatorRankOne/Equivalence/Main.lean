import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.Statements.VanishingClauses

namespace AbsoluteGrothendieck.SenOperatorRankOne.C

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenOperatorRankOne.Stmt

theorem LC_iff : leafDecompositionIffExists := by
  intro p _ Cp _ _ _ _ _ G _ _ _ _ S L Y N
  constructor
  · rintro ⟨XX, hA, E, mx, hB⟩
    exact ⟨XX, E, mx, hA, hB⟩
  · rintro ⟨XX, E, mx, hA, hB⟩
    exact ⟨XX, hA, E, mx, hB⟩

end AbsoluteGrothendieck.SenOperatorRankOne.C
