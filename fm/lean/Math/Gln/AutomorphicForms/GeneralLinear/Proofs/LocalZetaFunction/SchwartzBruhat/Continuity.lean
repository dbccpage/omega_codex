import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.TestFunctionTransforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.SchwartzBruhatContinuity
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

theorem main : AdelicAnalysis.St_bas → SchwartzBruhatProductContinuous := by
  intro hbas k _ _ n P Ψ b hΨ hb
  have B := hbas k
  set r : Ad k → Ad k := fun x => x - ∑ u ∈ P, ev u (pv u x) with hr
  have hrc : Continuous r := continuous_id.sub (continuous_finset_sum _ fun u _ => (B.cont.2.2 u).2.comp (B.cont.2.2 u).1)
  have hpv : ∀ (w : Pl k) (x : Ad k), pv w (r x) = if w ∈ P then 0 else pv w x := fun w x => by
    simp only [hr]
    rw [map_sub, map_sum]
    by_cases hw : w ∈ P
    · rw [if_pos hw, Finset.sum_eq_single w (fun u _ hu => (B.ev u _).2.2 w (Ne.symm hu)) (fun h => absurd hw h), (B.ev w _).2.1, sub_self]
    · rw [if_neg hw, Finset.sum_eq_zero (fun u hu => (B.ev u _).2.2 w (fun e => hw (e ▸ hu))), sub_zero]
  have hItg : ∀ x : Ad k, IsIntegralAdele₂ (r x) ↔ ∀ u ∉ P, ‖pv u x‖ ≤ 1 := fun x => by
    constructor
    · intro h u hu
      have := h u
      rwa [hpv, if_neg hu] at this
    · intro h u
      rw [hpv]
      split_ifs with hu
      · rw [norm_zero]; exact zero_le_one
      · exact h u hu
  have hset : {x : Fin (n * n) → Ad k | ∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1} = ⋂ i, (fun x : Fin (n * n) → Ad k => r (x i)) ⁻¹' {x | IsIntegralAdele₂ x} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage, hItg]
    exact ⟨fun h i u hu => h u hu i, fun h u hu i => h i u hu⟩
  have hclopen : IsClopen {x : Fin (n * n) → Ad k | ∀ u ∉ P, ∀ i, ‖pv u (x i)‖ ≤ 1} := by
    rw [hset]
    exact isClopen_iInter_of_finite fun i => B.opn.preimage (hrc.comp (continuous_apply i))
  have hf : Continuous fun x : Fin (n * n) → Ad k => b (pinf ∘ x) * ∏ u ∈ P, Ψ u (mv u x) := by
    refine (hb.comp (continuous_pi fun i => B.cont.1.comp (continuous_apply i))).mul (continuous_finset_prod _ fun u hu => ?_)
    exact (hΨ u hu).continuous.comp (continuous_pi fun a => continuous_pi fun c => (B.cont.2.2 u).1.comp (continuous_apply _))
  unfold AdelicProductTestFunction
  refine continuous_if (fun x hx => ?_) hf.continuousOn continuous_const.continuousOn
  rw [hclopen.frontier_eq] at hx
  exact absurd hx (Set.notMem_empty _)

end GeneralLinearForms.Proofs₂.SchwartzBruhatContinuity
