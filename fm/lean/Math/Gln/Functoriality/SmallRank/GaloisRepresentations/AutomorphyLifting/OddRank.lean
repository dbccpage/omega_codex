import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.LiftingTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.EllAdicCoefficients
import Gln.Functoriality.SmallRank.Assembly.UnitaryGroups.GaloisRepresentations
import Gln.Functoriality.SmallRank.GaloisRepresentations.Crystallinity.WeightZero

namespace AutomorphyLifting
variable (s : UnitaryTraceFormula.TwistedSpectralExpansion)
include s
theorem galoisRepresentationExistsOddRank_holds : GaloisRepresentationExistsOddRank := galoisRepresentationExistsOddRank_of_principalSeriesSplit (UnitaryTraceFormula.SpectralExpansionConsequences.galW s) (UnitaryTraceFormula.SpectralExpansionConsequences.galoisPrincipalSeriesSplit₂ s) attachedProperties_holds AutomorphicTensorProduct.TensorProductFromCohomology.global_property_holds
theorem inp : LiftingTheoremHypotheses := ⟨unitaryFormsExistOddRank_of_ascent_descent (galoisRepresentationExistsOddRank_holds s) (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s) UnitaryTraceFormula.seed' (UnitaryTraceFormula.SpectralExpansionConsequences.up s) (UnitaryTraceFormula.SpectralExpansionConsequences.down s) (UnitaryTraceFormula.SpectralExpansionConsequences.upIrr s) (UnitaryTraceFormula.SpectralExpansionConsequences.galDall s),
  galoisRepresentationExistsOddRank_holds s, Crystallinity.cr0_of' (UnitaryTraceFormula.SpectralExpansionConsequences.in1 s)⟩
theorem first_lifting_theorem_of_spectral : MinimalLiftingOddRank := (inp s).l1
theorem second_lifting_theorem_of_spectral : IharaAvoidanceParahoricOddRank := (inp s).l2
theorem tower_descent : TowerDescentOddRank := (inp s).de
theorem automorphy_lifting_odd_rank : AutomorphyLiftingOddPrimeRank := (inp s).liftA
theorem automorphy_lifting_split : LiftB := (inp s).liftB
theorem liftGS : LiftG := (inp s).liftG
end AutomorphyLifting
