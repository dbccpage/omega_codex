import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IwasawaIntegrationMatrices

open Matrix MeasureTheory Topology Set
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration

variable {K : Type} [NormedField K] [ProperSpace K] {n : ℕ}

def e (g : GL (Fin n) K) : Mx n K := of.symm g.val

theorem emb : IsOpenEmbedding (e : GL (Fin n) K → Mx n K) := by
  let N : NormedRing (Matrix (Fin n) (Fin n) K) := Matrix.linftyOpNormedRing
  have : @CompleteSpace (Matrix (Fin n) (Fin n) K) N.toPseudoMetricSpace.toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → K))
  exact (Units.isOpenEmbedding_val : IsOpenEmbedding (Units.val : (Matrix (Fin n) (Fin n) K)ˣ → _))

instance instSecondCountableTopologyGeneralLinearGroupFin_automorphicForms : SecondCountableTopology (GL (Fin n) K) := emb.isEmbedding.secondCountableTopology
instance instLocallyCompactSpaceGeneralLinearGroupFin : LocallyCompactSpace (GL (Fin n) K) := emb.locallyCompactSpace
example : IsTopologicalGroup (GL (Fin n) K) := inferInstance
example : T2Space (GL (Fin n) K) := inferInstance

end GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
