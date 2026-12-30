import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.OnePlace.AwayFromPlace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v2
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem unipotent_localComponent_of_unipotent₂ (v : Pl k) (y : G k m) (hy : Uni y) : Uni (gv v y) := by
  intro a b hab
  have h1 := hy a b hab
  show pv v (y.val a b) = _
  rw [h1]; split_ifs <;> simp

theorem unipotent_awayFromPlace (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k m) (v : Pl k) (y : G k m) (hy : Uni y) : Uni (awayFromPlace v y) := by
  intro a b hab
  have h1 := hy a b hab
  apply hb.ext
  · show (glInfiniteComponent (awayFromPlace v y)).val a b = _
    rw [archComponent_ofv hC]
    show pinf (y.val a b) = _
    rw [h1]
  · intro u
    show (gv u (awayFromPlace v y)).val a b = _
    by_cases hu : u = v
    · subst hu; rw [localComponent_ofv_eq_one hC]; simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
    · rw [localComponent_awayFromPlace_of_ne hC v u hu]
      show pv u (y.val a b) = _
      rw [h1]

end GeneralLinearForms.Proofs₂.ForcedZeros_Lib_v2
