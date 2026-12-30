import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.RationalInfinitePlace
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalForms GeneralLinearForms.ClassicalMaassForms

theorem uniq {C : Type} [Ring C] (e e' : C ≃+* ℝ) : e' = e := by
  have h : (e.symm.trans e').toRingHom = RingHom.id ℝ := Subsingleton.elim _ _
  ext x
  have h2 : e' (e.symm (e x)) = e x := congrArg (fun f : ℝ →+* ℝ => f (e x)) h
  rwa [RingEquiv.symm_apply_apply] at h2

theorem noC {C : Type} [Ring C] (e : C ≃+* ℝ) (e' : C ≃+* ℂ) : False := by
  have h : (e (e'.symm I)) * (e (e'.symm I)) = -1 := by
    rw [← map_mul, ← map_mul, I_mul_I, map_neg, map_neg, map_one, map_one]
  nlinarith [mul_self_nonneg (e (e'.symm I))]

theorem main : ConverseTheoremPreliminaries.St_base → St_q2 := by
  intro _ n τ e Φ
  refine ⟨fun l h τ' => ?_, fun h w e' => ?_⟩
  · have : τ' = τ := Subsingleton.elim _ _
    subst this
    exact ⟨fun e' => by rw [uniq e e']; exact h, fun e' _ _ => (noC e e').elim⟩
  · have : w = InfinitePlace.mk τ := by
      rw [← InfinitePlace.mk_embedding w]
      congr 1
      exact Subsingleton.elim _ _
    subst this
    rw [uniq e e']; exact h

end GeneralLinearForms.Proofs₂.RationalInfinitePlace
