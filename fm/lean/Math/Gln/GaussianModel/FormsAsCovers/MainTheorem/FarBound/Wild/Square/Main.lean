import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.BothFactors
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.InductiveStep.RankStep
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.RankReadings.Main

namespace FormsAsCovers.Summit.Far.WingBlurStep

theorem hasSteps (G : Main.Given) : HasSteps G := HasStep.hasSteps fun _ _ _ _ _ _ _ _ D rich alone slack =>
  (D.hasReads rich (imp_iff_not_or.1 alone) slack).hasRanks.step (imp_iff_not_or.1 alone)

end FormsAsCovers.Summit.Far.WingBlurStep
