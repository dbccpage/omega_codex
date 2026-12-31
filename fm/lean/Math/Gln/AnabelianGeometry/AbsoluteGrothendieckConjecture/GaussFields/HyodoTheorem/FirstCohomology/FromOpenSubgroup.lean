import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.UniformStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.OneCoordinate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.CoordinateReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Uniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.ClosedSubfield
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.AxLemma.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Main

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

theorem hyodoSplittingOfSubgroupUniform_thm : HyodoSplittingOfSubgroupUniform := by
  intro hGa p _ N r0
  obtain ⟨C, hC, hGaC⟩ := hGa p N r0
  refine ⟨C + 3, fun CC _ _ _ _ _ S hN hr => ?_⟩
  have hU : ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ := fun ε r κ hK =>
    almostTraceOfTraceLemma_thm AbsoluteGrothendieck.GaussFields.AlmostPurity₂.almostPurity_holds p CC S ε r κ hK
  have hUq := kummerCoeffUniqueAt_log_natDegree S
  rw [hN] at hUq
  exact cocycleSplittingOfOneCoord_holds p CC S (C + 3)
    (cocycleSplittingOneCoordOfInputs_thm p CC S (Nat.log p N) C hC (kummerKernelCoboundaryAt_of S hU)
      (fun ε r κ hK => axLemmaTowerLimit_of_isKummerData S ε r κ hK) (hGaC CC S hN hr) hUq (axLemmaBaseField_holds S))

end AbsoluteGrothendieck.GaussFields.HyodoTheorem
