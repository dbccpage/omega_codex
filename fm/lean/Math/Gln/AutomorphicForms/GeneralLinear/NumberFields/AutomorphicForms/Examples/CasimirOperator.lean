import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.Steps
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg CongruenceSubgroup
open UpperHalfPlane hiding I
open FiniteCoverTheory.Rational
open GeneralLinearForms.ConverseTheoremPreliminaries (IsSmoothOnRealGroup wd)
open scoped MatrixGroups Classical ContDiff Topology

noncomputable section
namespace GeneralLinearForms.Examples₂
open GeneralLinearForms.Main.Top

theorem s_cap : St_cap := fun ψ s S z c => by
  refine ⟨by simp, S, fun u x => ?_⟩
  have sm (p) : IsSmoothOnRealGroup (wd [p] ψ) := ((s_converseTheoremPreliminaries_St_r1 2 ψ S).2.2.2.1 p).1
  have lin (p q) (t : ℂ) : elementaryLieDerivative (MonoidHom.id _) p.1 p.2 (fun x => wd [q] ψ x + t * ψ x) x = wd [p, q] ψ x + t * wd [p] ψ x := by
    have := congrFun (((s_converseTheoremPreliminaries_St_r1 2 ψ S).2.2.1 _ t (sm q)).2 [p]) x
    rw [add_comm (t • ψ), add_comm (t • _)] at this
    exact this
  have z' : (1 : ℂ) • wd [(0, 0)] ψ + wd [(1, 1)] ψ = 0 := by
    ext y; simpa [wd] using z y
  have zz (p : Fin 2 × Fin 2) : wd [p, (0, 0)] ψ x + wd [p, (1, 1)] ψ x = 0 := by
    have := congrFun (((s_converseTheoremPreliminaries_St_r1 2 _ (sm (0, 0))).2.2.1 _ 1 (sm (1, 1))).2 [p]) x
    rw [z', one_smul] at this
    refine Eq.trans this.symm ?_
    simp [wd, elementaryLieDerivative, lie]
  have z0 := congrFun z' x
  have l1 := s_GodementJacquet_St_lie 2 ψ S 0 0 1 1 x
  have l2 := s_GodementJacquet_St_lie 2 ψ S 0 1 1 0 x
  have c := c x
  simp only [LaplaceEigenvalues.om, Fin.sum_univ_two] at c
  simp only [one_smul, Pi.add_apply, Pi.zero_apply] at z0
  simp only [zero_ne_one, one_ne_zero, ite_false, ite_true] at l1 l2
  have key : capelli (MonoidHom.id _) u ψ x = wd [(0, 0), (1, 1)] ψ x + (u - 1 / 2) * wd [(0, 0)] ψ x
      + (u + 1 / 2) * (wd [(1, 1)] ψ x + (u - 1 / 2) * ψ x) - wd [(1, 0), (0, 1)] ψ x := by
    have U : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
    have R : List.finRange 2 = [0, 1] := by decide
    have h : u + (2 - 1) / 2 - 1 = u - 1 / 2 := by ring
    rw [capelli, U, Finset.sum_pair (by decide), R, ← lin (0, 0) (1, 1)]
    simp [wd, h]
    ring
  rw [key]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination u * z0 - (1 / 2) * c + (1 / 2) * zz (0, 0) + (1 / 2) * zz (1, 1) + (1 / 2) * l1 + (1 / 2) * l2

end GeneralLinearForms.Examples₂
