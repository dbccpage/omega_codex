import Mathlib
import Geometry.WeakHessian.LocalBounds.Young
import Geometry.WeakHessian.Sobolev.CompContDiff
import Geometry.WeakHessian.Sobolev.QuadraticCheegerEnergyComparable
import Geometry.WeakHessian.HeatFlow.CheegerHeatEntropyHopf
import Geometry.WeakHessian.Sobolev.WeakGradientContactDistance
import Geometry.WeakHessian.Transport.RerouteFiniteSubplanShort
import Geometry.WeakHessian.Geodesics.Join
import Geometry.WeakHessian.Sobolev.AnySubgradient
import Geometry.WeakHessian.Calculus.CompactEVI
import Geometry.WeakHessian.LocalBounds.SharpPointwise
import Geometry.WeakHessian.HeatFlow.HeatCZero
import Geometry.WeakHessian.Sobolev.LaplacianChain
import Geometry.WeakHessian.LocalBounds.OriginalCoreProducer
import Geometry.WeakHessian.HeatFlow.GeneratorEnergyDifferentiation
import Geometry.WeakHessian.HeatFlow.WeightedHeatSmoothing
import Geometry.WeakHessian.Transport.WeightedPlanHamiltonJacobi
import Geometry.WeakHessian.HeatFlow.WeightedHopfHeatCommutation
import Geometry.WeakHessian.HeatFlow.WeightedHeatTransportCoupling
import Geometry.WeakHessian.Entropy.IntervalEntropyDual
import Geometry.WeakHessian.Transport.TwoCouplingCost
import Geometry.WeakHessian.Calculus.LocalDistribution

namespace OAI

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

noncomputable section
attribute [local instance] Classical.propDecidable
namespace WeakHessian
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem every_geodesic [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (m : Measure X) (K N : ℝ) (hN : 1 < N)
    (hfull : FullSupport m) (hfinite : FiniteOnBoundedSets m) (hrcd : RCD m K N)
    (F G : X → ℝ) (hFbound : BoundedFunction F) (hFlip : GloballyLipschitz F)
    (hGbound : BoundedFunction G) (hGcont : Continuous G)
    (hHess : WeakHessianUpperBound m F G)
    (σ : Curve X) (hσ : IsGeodesic σ) : CurveSecondDerivativeBound F G σ := by
  let : ProperSpace X := properSpace_of_cd hN hrcd.1 hfull hfinite
  let : SigmaFinite m := sigmaFinite_of_finiteOnBoundedSets m hfinite (σ timeZero)
  obtain ⟨CF,hCF⟩ := hFbound
  obtain ⟨L,hL⟩ := hFlip
  obtain ⟨CG,hCG⟩ := hGbound
  apply local_midpoint_implies_curve_bound hL.continuous hGcont _ σ hσ
  intro γ hγ R c hR hshort hlocal
  exact hHess.rcd_local_midpoint hN hrcd hfull hfinite hL hCF hCG hGcont γ hγ hR hshort hlocal

end WeakHessian

end
end

end OAI
