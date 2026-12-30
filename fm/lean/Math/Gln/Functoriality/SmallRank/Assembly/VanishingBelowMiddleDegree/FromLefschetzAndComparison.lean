import Gln.Functoriality.SmallRank.Assembly.VanishingBelowMiddleDegree.FromWeakLefschetz
import Gln.Functoriality.SmallRank.ModuliSpaces.IntegralModels.TorusHomomorphismLift
import Gln.Functoriality.SmallRank.EtaleCohomology.HeckeOperatorsOnStrata.FrobeniusPolynomialIdentity
namespace MiddleDegreeVanishing
theorem vanishing_of_weakLefschetz_of_comparison (h4 : ∀ (p : ℕ) [Fact p.Prime], EtaleDuality.ProjectiveCorrespondenceStatement (ZMod p) p) (hB : UniformisedCohomology.Main) : Van :=
  vanishing_of_weakLefschetz_of_cohomVanishing MiddleDegreeVanishing.SG.weakLefschetzDataAtPrincipalLevels_holds h4 cohomVanishingAlgClosedBase_final hB
end MiddleDegreeVanishing
