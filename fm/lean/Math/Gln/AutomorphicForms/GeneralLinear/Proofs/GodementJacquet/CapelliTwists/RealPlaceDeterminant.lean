import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.CapelliTwists.NormPreservation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology ContDiff

noncomputable section
namespace GeneralLinearForms.GodementJacquet.NormPreservingTwist
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis
open GeneralLinearForms.Proofs₂.SmoothWordDerivatives (V U vl uv)
open GeneralLinearForms.GodementJacquet.RealDeterminantSmooth (smo_apply_mul_of_smoothAt cap_R)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem det_jInf_real (w : InfinitePlace k) (e : w.Completion ≃+* ℝ) (h : GL (Fin n) ℝ) :
    (GeneralLinearGroup.det (infinitePlaceEmbedding w e h : G k n)).val =
      1 + (Pi.single (M := fun w : InfinitePlace k => w.Completion) w (e.symm (h.val.det - 1)), 0) := by
  rw [GeneralLinearGroup.val_det_apply]
  exact GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb _ h

end GeneralLinearForms.GodementJacquet.NormPreservingTwist
