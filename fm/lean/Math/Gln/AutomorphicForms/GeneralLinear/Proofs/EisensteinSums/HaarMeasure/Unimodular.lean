import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.HaarMeasure.RightInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Convolution.HaarInversion

open NumberField MeasureTheory Measure Matrix
open scoped Classical ENNReal NNReal Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity
open GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.EisensteinSums

theorem main : ArchimedeanHaarUnimodular := by
  intro k _ _ n
  let N : NormedRing (Matrix (Fin n) (Fin n) (EE k)) := Matrix.linftyOpNormedRing
  let _ : MeasurableSpace (Matrix (Fin n) (Fin n) (EE k)) := @borel _ N.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  have : @BorelSpace (Matrix (Fin n) (Fin n) (EE k)) N.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) (EE k)) := inferInstanceAs (SecondCountableTopology (_ → _ → _))
  have : SecondCountableTopology (GL (Fin n) (EE k)) := sc_units _
  have : LocallyCompactSpace (GL (Fin n) (EE k)) := Units.isOpenEmbedding_val.locallyCompactSpace
  refine ⟨⟨Measure.haar, inferInstance⟩, fun ν hν => ?_⟩
  have hr : ν.IsMulRightInvariant := @right_inv (Matrix (Fin n) (Fin n) (EE k)) N _ _ _ _ _
    (inferInstanceAs (BorelSpace (GL (Fin n) (EE k)))) det_lr ‹LocallyCompactSpace (GL (Fin n) (EE k))›
    ‹SecondCountableTopology (GL (Fin n) (EE k))› ν hν
  exact ⟨hr, GeneralLinearForms.Proofs₂.ConvolutionSelfAdjoint.inv_of_right ν, inferInstance⟩

end GeneralLinearForms.Proofs₂.ArchimedeanUnimodularity
