import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders

namespace GeneralLinearForms.Proofs₂.SolubleTowerSecondPart

theorem main : GeneralLinearForms.SolubleTowerLemmas.St_q2 := by
  intro F K _ _ _ _ _ h
  haveI : Algebra.IsQuadraticExtension F K := ⟨h⟩
  haveI : IsGalois F K := Algebra.IsQuadraticExtension.isGalois F K
  haveI := Algebra.IsQuadraticExtension.isMulCommutative_galoisGroup F K
  exact ⟨inferInstance, Group.isSolvable_of_comm fun a b => mul_comm' a b⟩

end GeneralLinearForms.Proofs₂.SolubleTowerSecondPart
