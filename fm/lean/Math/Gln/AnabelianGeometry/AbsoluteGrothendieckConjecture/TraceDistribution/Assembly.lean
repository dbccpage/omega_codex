import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.WeightEndomorphism.FromTraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.BinomialEstimate
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PadicAlgebra.CyclotomicIrreducibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.FourierIntegrality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.PowerCompatibility.GroupEigenspaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Invariance.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TraceDistribution.Existence.Main

namespace AbsoluteGrothendieck.SecondMomentModules
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem weightEndomorphism_existsUnique : D1_Cut p := D1_thm p (AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p)

theorem weightEndomorphismLevelIndependent_holds : WeightEndomorphismLevelIndependent p := D1j_thm p (AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p)

theorem conjugationEndomorphism_exists : C1_Cut p := C1_thm p

theorem padicHomsFiniteDimensional_holds : PadicHomsFiniteDimensional p := HQ1_thm p

theorem traceOperatorsExist_holds : TraceOperatorsExist p := Exists_thm p (AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p)

theorem traceDistribution_exists_rational : T1_Cut p :=
  AbsoluteGrothendieck.SecondMomentModules.T1.traceDistribution_exists_rational_of_operators p (weightEndomorphism_existsUnique p) (weightEndomorphismLevelIndependent_holds p) (conjugationEndomorphism_exists p) (padicHomsFiniteDimensional_holds p) (AbsoluteGrothendieck.SecondMomentModules.Pure.E1_thm p)

theorem traceDistribution_fourier_integral : T2_Cut p := traceDistribution_fourier_integral_of_operators p (weightEndomorphism_existsUnique p) (conjugationEndomorphism_exists p) (padicHomsFiniteDimensional_holds p)

theorem traceDistribution_pow_compatible : T3_Cut p :=
  traceDistribution_pow_compatible_of_operators p (weightEndomorphism_existsUnique p) (conjugationEndomorphism_exists p) (padicHomsFiniteDimensional_holds p) (AbsoluteGrothendieck.SecondMomentModules.Pure.T3a_thm p)

theorem traceDistribution_invariant : T4_Cut p := AbsoluteGrothendieck.SecondMomentModules.TraceDistributionInvariance.traceDistribution_invariant_of_operators p (weightEndomorphism_existsUnique p) (conjugationEndomorphism_exists p)

theorem proPTraceVanishing_of_killing_of_traceBound (hO2F : FreeSubgroupKillingPolynomial p) (hO2S : SurfaceSubgroupKillingPolynomial p) (hAF : FreeSubgroupTraceBound p)
    (hAS : SurfaceSubgroupTraceBound p) : ProPTraceVanishing p :=
  M_of_cuts p (traceDistribution_exists_rational p) (traceDistribution_fourier_integral p) (traceDistribution_pow_compatible p) (traceDistribution_invariant p) hO2F hO2S hAF hAS

theorem freeOpenSubgroupsTraceVanishing_of_killing_of_traceBound (hO2F : FreeSubgroupKillingPolynomial p) (hAF : FreeSubgroupTraceBound p) : FreeOpenSubgroupsTraceVanishing p :=
  MFree_of_cuts p (traceDistribution_exists_rational p) (traceDistribution_fourier_integral p) (traceDistribution_pow_compatible p) (traceDistribution_invariant p) hO2F hAF

end
end AbsoluteGrothendieck.SecondMomentModules
