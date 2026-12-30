import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.FromLefschetzAndComparison
import Gln.Functoriality.SmallRank.EtaleCohomology.Duality.Main
namespace MiddleDegreeVanishing
theorem vanishing_of_comparison (hB : UniformisedCohomology.Main) : Van := vanishing_of_weakLefschetz_of_comparison (fun p _ => by
  have := IdealConjugateAction.coefZMod p
  exact EtaleDuality.mainV4 _ _) hB
end MiddleDegreeVanishing
