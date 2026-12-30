import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.PrescribedValues
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.WeightOneHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers.CP
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

theorem openSubgroup_cusps_statement_atEveryPrime (p : ℕ) [Fact p.Prime] : Cus_Cut_atEveryPrime p := by
  intro X A V hV
  haveI : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have hp := X.hyp.1.1
  have hP := X.hyp.1.2.2.1
  have hM := X.hyp.2.1
  refine ⟨fun c c' t t' d => cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups_atEveryPrime p hp hP hM c c' t t' d, ?_⟩
  let e := (Fintype.equivFin (subgroupCusps V X.x)).symm
  refine ⟨_, fun k => (e k).1, fun k => subgroupCuspConjugator V X.x (e k), fun c0 t0 => ?_, fun y hy => ?_⟩
  · obtain ⟨i, hi, hu⟩ := existsUnique_subgroupCusp_doubleCoset V X.x hV c0 t0
    refine ⟨e.symm i, by simpa using hi, fun k hk => ?_⟩
    rw [← hu (e k) hk, Equiv.symm_apply_apply]
  · have hy' : ∀ k, y k = subgroupCuspGenerator V X.x (e k) := hy
    refine ⟨fun k => by rw [hy']; exact cyc_y X.x V hV (e k), fun l hl => ?_, fun r hr => ?_⟩
    · simp only [hy']
      rw [e.sum_comp fun i => l (subgroupCuspGenerator V X.x i)]
      exact sum_isHom_subgroupCuspGenerator_eq_zero p V X.x hV hM hl
    · obtain ⟨l, hl, hlr⟩ := exists_isHom_subgroupCuspGenerator_eq_of_sum_zero_atEveryPrime p V hp hP X.hyp.1.2.2.2.1 hM hV (fun i => r (e.symm i))
        (by rw [e.symm.sum_comp r]; exact hr)
      have h1 : ∀ k, l (y k) = r k := fun k => by rw [hy', hlr, Equiv.symm_apply_apply]
      obtain ⟨w, hw, hw'⟩ := exists_weightOneHom_subgroupCuspGenerator_eq_atEveryPrime p X A V hV l hl
      exact ⟨⟨l, hl, h1⟩, w, hw, fun k => by rw [← h1, hy', hw']⟩

end AbsoluteGrothendieck.CrossedProductTowers.CP
