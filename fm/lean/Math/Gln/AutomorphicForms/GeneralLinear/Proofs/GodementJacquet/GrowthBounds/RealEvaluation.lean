import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealEvaluationScalars
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def evF [IsTotallyReal k] (τ : k →+* ℂ) : EE k →+* ℝ :=
  (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)

theorem realComponent_eq_map_infinitePart [IsTotallyReal k] (τ : k →+* ℂ) (g : G k n) : gr τ g = GeneralLinearGroup.map (evF τ) (glInfiniteComponent g) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => rfl

theorem map_realEval_scalar_eq_diagonalUnit [IsTotallyReal k] (τ : k →+* ℂ) (z : (EE k)ˣ) :
    GeneralLinearGroup.map (evF τ) (blockScalarDiagonal n z : GL (Fin n) (EE k)) = dg fun _ => Units.map (evF τ).toMonoidHom z := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  by_cases h : i = j
  · subst h; simp [blockScalarDiagonal, dg]
  · simp [blockScalarDiagonal, dg, h]

theorem ev_le [IsTotallyReal k] (τ : k →+* ℂ) (x : EE k) : |evF τ x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact le_trans (norm_le_pi_norm x.1 _) (norm_fst_le x)

end
end GeneralLinearForms.GodementJacquet.RealEvaluationScalars
