import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.TestFunctionMeasurability
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix
open scoped ComplexConjugate

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_psi → AdelicTestFunctionMeasurable := by
  intro hbas hpsi k _ _ v n T N a b hb
  have B := hbas k
  have cv : Continuous fun y : G k n => (y.val : Matrix (Fin n) (Fin n) (Ad k)) := Units.continuous_val
  have cvec : ∀ i : Fin (n * n), Continuous fun y : G k n => MatrixZetaIntegrals.vec y.val i := fun i => cv.matrix_elem _ _
  have cvec' : Continuous fun y : G k n => MatrixZetaIntegrals.vec y.val := continuous_pi cvec
  unfold ThV
  refine Measurable.ite ?_ ?_ measurable_const
  · have : {y : G k n | ∀ u ≠ v, ∀ i, ‖pv u (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖} =
        ⋂ u, ⋂ (_ : u ≠ v), ⋂ i, {y : G k n | ‖pv u (MatrixZetaIntegrals.vec y.val i - MatrixZetaIntegrals.vec 1 i)‖ ≤ ‖pv u N.val‖} := by
      ext y; simp only [Set.mem_setOf_eq, Set.mem_iInter]
    rw [this]
    refine IsClosed.measurableSet (isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun i => ?_)
    exact isClosed_le (((B.cont.2.2 u).1.comp ((cvec i).sub continuous_const)).norm) continuous_const
  · refine Continuous.measurable ?_
    refine Continuous.mul (Complex.continuous_ofReal.comp (hb.comp (continuous_pi fun i => B.cont.1.comp (cvec i)))) ?_
    refine continuous_conj.comp ((hpsi k).2.2.1.comp (continuous_finset_sum _ fun u _ => ?_))
    refine (B.cont.2.2 u).2.comp ((B.cont.2.2 u).1.comp (continuous_const.mul ?_))
    exact continuous_finset_sum _ fun i _ => ((cvec i).sub continuous_const).mul continuous_const

end GeneralLinearForms.Proofs₂.TestFunctionMeasurability
