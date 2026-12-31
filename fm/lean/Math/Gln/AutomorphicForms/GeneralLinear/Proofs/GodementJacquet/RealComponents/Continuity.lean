import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.RealComponentContinuity
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def evF [IsTotallyReal k] (τ : k →+* ℂ) : EE k →+* ℝ :=
  (Pi.evalRingHom _ ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩).comp (RingHom.fst _ _)

theorem realComponent_eq_map_eval_infinitePart [IsTotallyReal k] (τ : k →+* ℂ) (g : G k n) : gr τ g = GeneralLinearGroup.map (evF τ) (glInfiniteComponent g) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => rfl

theorem ev_cont [IsTotallyReal k] (τ : k →+* ℂ) : Continuous (evF τ) :=
  (continuous_apply _).comp continuous_fst

theorem map_cont [IsTotallyReal k] (τ : k →+* ℂ) :
    Continuous (GeneralLinearGroup.map (n := Fin n) (evF τ)) := by
  refine Continuous.units_map _ ?_
  exact Continuous.matrix_map continuous_id (ev_cont τ)

theorem gr_cont [IsTotallyReal k] (hC : AdelicGLComponentProperties k n) (τ : k →+* ℂ) : Continuous (gr τ : G k n → GL (Fin n) ℝ) := by
  have : (gr τ : G k n → GL (Fin n) ℝ) = fun g => GeneralLinearGroup.map (evF τ) (glInfiniteComponent g) := funext (realComponent_eq_map_eval_infinitePart τ)
  rw [this]
  exact (map_cont τ).comp hC.cont.1

end GeneralLinearForms.GodementJacquet.RealComponentContinuity
