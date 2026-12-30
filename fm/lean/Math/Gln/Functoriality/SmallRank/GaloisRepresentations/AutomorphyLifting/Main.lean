import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.Main
import Gln.Functoriality.SmallRank.TraceFormula.UnitarySpectralSide.FromTwistedTraceFormula
import Gln.Functoriality.SmallRank.TraceFormula.TwistedAssembly.Main

namespace AutomorphyLifting
theorem spec : UnitaryTraceFormula.TwistedSpectralExpansion := UnitaryTraceFormula.spec_of TwistedTraceFormula.spec
theorem gal0Main : GaloisRepresentationExistsOddRank := galoisRepresentationExistsOddRank_holds spec
theorem first_lifting_theorem_holds : MinimalLiftingOddRank := first_lifting_theorem_of_spectral spec
theorem second_lifting_theorem_holds : IharaAvoidanceParahoricOddRank := second_lifting_theorem_of_spectral spec
theorem towerDescent_holds : TowerDescentOddRank := tower_descent spec
theorem liftAMain : AutomorphyLiftingOddPrimeRank := automorphy_lifting_odd_rank spec
theorem liftBMain : LiftB := automorphy_lifting_split spec
theorem liftGMain : LiftG := liftGS spec
namespace E
theorem gal0Main : GaloisRepresentationExistsEveryRank := galoisRepresentationExistsEveryRank_holds (inp spec)
theorem first_lifting_theorem_holds : MinimalLiftingEveryRank := first_lifting_theorem_of_spectral (inp spec)
theorem second_lifting_theorem_holds : IharaAvoidanceParahoricEveryRank := second_lifting_theorem_of_spectral (inp spec)
theorem towerDescent_holds_everyRank : TowerDescentEveryRank := tower_descent (inp spec)
theorem lifting_every_rank_cm_field : AutomorphyLiftingStepCM := automorphy_lifting_step_cm spec
theorem split_lifting_every_rank_cm_field : AutomorphyLiftingSplitCM := automorphy_lifting_split_cm spec
end E
namespace X
theorem liftWMain : LiftW := lifting_any_weight spec
theorem liftMMain : LiftM := lifting_monodromy spec
theorem liftWFMain : LiftWF := lifting_any_weight_cm_field spec
theorem liftMFMain : LiftMF := lifting_monodromy_cm_field spec
theorem htWMain : HtW := hodgeTate_weights_any_weight spec
theorem thmBMain : SemisimpleAttachedRepresentations := any_weight_main_theorem_of_spectral spec
end X
theorem LiftingStatements.automorphyLiftingWeightAndMonodromy_holds : LiftingStatements.AutomorphyLiftingWeightAndMonodromy := LiftingStatements.lift2S spec
theorem LiftingStatements.lift : LiftingStatements.Lift := LiftingStatements.lift_of_spec spec
end AutomorphyLifting
