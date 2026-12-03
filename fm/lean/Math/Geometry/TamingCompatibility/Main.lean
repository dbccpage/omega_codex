import Mathlib
import geometry.taming_compatibility.differential_forms.ScalarSecondOrder
import geometry.taming_compatibility.charts.CenterLocalJet
import geometry.taming_compatibility.differential_forms.FullGreenObservation
import geometry.taming_compatibility.differential_forms.SmoothInverseData
import geometry.taming_compatibility.hodge.HodgeLocalKernel
import geometry.taming_compatibility.differential_forms.CounterexampleEnergyData
import geometry.taming_compatibility.hodge.HodgeKernelCanonical
import geometry.taming_compatibility.elliptic.ActualPrincipal
import geometry.taming_compatibility.concentration.ActualHeatResidual
import geometry.taming_compatibility.hodge.HodgeCompactCutoff
import geometry.taming_compatibility.heat_flow.HodgeResolventSpatial
import geometry.taming_compatibility.differential_forms.CounterexampleMassEnergy
import geometry.taming_compatibility.concentration.DefectMomentLimit
import geometry.taming_compatibility.concentration.HodgeResidualEnergy
import geometry.taming_compatibility.hodge.HodgeAtlasCorrection
import geometry.taming_compatibility.charts.TripleAtlas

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
