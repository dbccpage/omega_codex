import Mathlib
import geometry.weak_hessian.local_bounds.Young
import geometry.weak_hessian.sobolev.CompContDiff
import geometry.weak_hessian.sobolev.QuadraticCheegerEnergyComparable
import geometry.weak_hessian.heat_flow.CheegerHeatEntropyHopf
import geometry.weak_hessian.sobolev.WeakGradientContactDistance
import geometry.weak_hessian.transport.RerouteFiniteSubplanShort
import geometry.weak_hessian.geodesics.Join
import geometry.weak_hessian.sobolev.AnySubgradient
import geometry.weak_hessian.calculus.CompactEVI
import geometry.weak_hessian.local_bounds.SharpPointwise
import geometry.weak_hessian.heat_flow.HeatCZero
import geometry.weak_hessian.sobolev.LaplacianChain
import geometry.weak_hessian.local_bounds.OriginalCoreProducer
import geometry.weak_hessian.heat_flow.GeneratorEnergyDifferentiation
import geometry.weak_hessian.heat_flow.WeightedHeatSmoothing
import geometry.weak_hessian.transport.WeightedPlanHamiltonJacobi
import geometry.weak_hessian.heat_flow.WeightedHopfHeatCommutation
import geometry.weak_hessian.heat_flow.WeightedHeatTransportCoupling
import geometry.weak_hessian.entropy.IntervalEntropyDual
import geometry.weak_hessian.transport.TwoCouplingCost
import geometry.weak_hessian.calculus.LocalDistribution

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
