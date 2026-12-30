import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.Assembly.Reachability
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups
variable (p : ℕ) [Fact p.Prime]

theorem mayerVietorisWeights_holds : MayerVietorisWeights p := MayerVietoris₂.mv_of p (Top.tree_vertices_reachable p)

end AbsoluteGrothendieck.SenWeightsSurfaceGroups
