import Mathlib
import Geometry.TamingCompatibility.DifferentialForms.ScalarSecondOrder
import Geometry.TamingCompatibility.Charts.CenterLocalJet
import Geometry.TamingCompatibility.DifferentialForms.FullGreenObservation
import Geometry.TamingCompatibility.DifferentialForms.SmoothInverseData
import Geometry.TamingCompatibility.Hodge.HodgeLocalKernel
import Geometry.TamingCompatibility.DifferentialForms.CounterexampleEnergyData
import Geometry.TamingCompatibility.Hodge.HodgeKernelCanonical
import Geometry.TamingCompatibility.Elliptic.ActualPrincipal
import Geometry.TamingCompatibility.Concentration.ActualHeatResidual
import Geometry.TamingCompatibility.Hodge.HodgeCompactCutoff
import Geometry.TamingCompatibility.HeatFlow.HodgeResolventSpatial
import Geometry.TamingCompatibility.DifferentialForms.CounterexampleMassEnergy
import Geometry.TamingCompatibility.Concentration.DefectMomentLimit
import Geometry.TamingCompatibility.Concentration.HodgeResidualEnergy
import Geometry.TamingCompatibility.Hodge.HodgeAtlasCorrection
import Geometry.TamingCompatibility.Charts.TripleAtlas

namespace OAI

section

noncomputable section
namespace TamingCompatibility
open Bundle ManifoldForms ManifoldHodge ManifoldLocalization GeometricHilbert GeometricHilbert.GeometricNormalCharts Set _root_.MeasureTheory _root_.OAI.MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
variable {X : Type*} [TopologicalSpace X] [ChartedSpace Space X] [IsManifold Model ∞ X]
attribute [local instance] unitMeasurable unitBorel unitT2

theorem taming_implies_compatibility
    [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (J : AlmostComplexStructure X)
    (h : ∃ α : TwoForm X, IsSymplectic α ∧ Tames α J) :
    ∃ η : TwoForm X, IsSymplectic η ∧ Compatible η J := by
  classical
  let : MeasurableSpace X := borel X
  let : BorelSpace X := ⟨rfl⟩
  obtain ⟨α,⟨hs,hc,_⟩,ht⟩ := h
  by_contra hn
  obtain ⟨A,hE,hD,hG⟩ := finite_triple_partition J α hs ht
  let E := fun p : A.centers => parametrixData J α hs ht p.val
  let D := fun p : A.centers => HodgeChart.data J α hs ht p.val
  let G := fun p : A.centers => GeometricChart.data J α hs ht p.val
  obtain ⟨μ,hμ,-,-,hann,-⟩ := exists_geometric_separating_current J α hs ht hn
  let := hμ
  obtain ⟨Q,haQ,hQ,hT,hnormal⟩ := separating_current_L2_correction J α hs ht hc A E hE D hD μ hann
  obtain ⟨S⟩ := concentrationActivationData_nonempty A J α hs ht E hE D hD G hG μ hann Q hT
  have hzero := concentration_forces_correction_zero A J α hs ht E hE D hD μ hann Q haQ hQ hT S
  rw [hzero,inner_zero_left] at hnormal
  norm_num at hnormal
end TamingCompatibility

end
end

end OAI
