import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.FromIsometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.TraceLemma.Isometry
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.KummerDataHypothesesStatement

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.AlmostPurity₂

theorem almostTraceOfTraceLemma_thm : almostTraceOfTraceLemma := almostTraceOfTraceLemma_of_Isom af1_Isom_thm

theorem almostSurjectiveTraceAll_holds : AbsoluteGrothendieck.GaussFields.LogDerivativeLimits.almostSurjectiveTraceAll := fun p _ CC _ _ _ _ _ S ε r κ hK =>
  almostTraceOfTraceLemma_thm almostPurity_holds p CC S ε r κ hK

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
