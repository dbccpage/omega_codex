import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.LevelDecomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.DecompositionUniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CocycleCoefficients

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_line_decomposition_at_level_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hPU : GroupRingSubstitutionRules p) {h n : ℕ} {x : Fin n → Fin h → ℤ_[p]}
    (hS : SpansSummandWithSumRelation p x) (hn : 3 ≤ n) (f : padicIntMvPowerSeries p h) (hf0 : constantCoeff f = 0) (m : ℕ)
    (hf : ∀ y, ¬ liesOnVectorLines m x y → levelCoeff₂ m f y = 0) :
    ∃ g : Fin n → padicIntMvPowerSeries p 1, (∀ c, constantCoeff (g c) = 0) ∧
      ∀ b, levelCoeff₂ m (f - ∑ c, push p ![x c] (g c)) b = 0 := by
  set β := levelCoeff₂ m f with hβ
  let S : Fin n → ℤ_[p] := fun c => ∑ a' : Fin 1 → ZMod (p ^ m),
    if a' 0 = 0 then 0 else β (a' 0 • vectorModPow m x c)
  let γ : Fin n → (Fin 1 → ZMod (p ^ m)) → ℤ_[p] := fun c a =>
    if a 0 = 0 then -S c else β (a 0 • vectorModPow m x c)
  let g : Fin n → padicIntMvPowerSeries p 1 := fun c => ∑ a, C (γ c a) * grp p (fun i => (((a i).val : ℕ) : ℤ_[p]))
  have hg : ∀ c, levelCoeff₂ m (g c) = γ c := fun c => levelCoeff_sum_C_mul_grp_atEveryPrime hEV (γ c)
  have hγs : ∀ c, ∑ a, γ c a = 0 := fun c => by
    have e : ∀ a : Fin 1 → ZMod (p ^ m), γ c a = (if a = 0 then -S c else 0) +
        (if a 0 = 0 then 0 else β (a 0 • vectorModPow m x c)) := fun a => by
      by_cases ha : a 0 = 0
      · simp only [γ, if_pos ha, if_pos ((fin_one_apply_zero_eq_zero_iff a).1 ha), add_zero]
      · have ha' : a ≠ 0 := fun h => ha ((fin_one_apply_zero_eq_zero_iff a).2 h)
        simp only [γ, if_neg ha, if_neg ha', zero_add]
    rw [Finset.sum_congr rfl fun a _ => e a, Finset.sum_add_distrib,
      Finset.sum_ite_eq' Finset.univ (0 : Fin 1 → ZMod (p ^ m)) (fun _ => -S c),
      if_pos (Finset.mem_univ _)]
    exact neg_add_cancel (S c)
  have hgcc : ∀ c, constantCoeff (g c) = 0 := fun c => by
    rw [← sum_levelCoeff_eq_constantCoeff_atEveryPrime hEV (g c) (m := m), hg c]
    exact hγs c
  set T := ∑ c, push p ![x c] (g c) with hT
  have hTco : levelCoeff₂ m T = fun b => ∑ c, ∑ a : Fin 1 → ZMod (p ^ m),
      if a 0 • vectorModPow m x c = b then γ c a else 0 := by
    rw [hT, levelCoeff_sum_push_atEveryPrime hEV]
    simp only [hg]
  have hne : ∀ b, b ≠ 0 → levelCoeff₂ m T b = β b := by
    intro b hb0
    rw [hTco]
    by_cases hb : liesOnVectorLines m x b
    · obtain ⟨c0, j0, rfl⟩ := hb
      have hj0 : j0 ≠ 0 := fun h => hb0 (by rw [h, zero_smul])
      refine (Finset.sum_eq_single_of_mem c0 (Finset.mem_univ c0) fun c' _ hc' =>
        Finset.sum_eq_zero fun a' _ =>
          if_neg fun heq => hj0 (line_disj hS hn (Ne.symm hc') heq.symm)).trans ?_
      refine (Finset.sum_eq_single_of_mem (fun _ => j0) (Finset.mem_univ _) fun a' _ ha' =>
        if_neg fun heq => ha' (fin1_ext (smul_cusp_left_injective hS hn heq))).trans ?_
      refine (if_pos rfl).trans ?_
      simp only [γ, if_neg hj0]
    · rw [hf b hb]
      exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
        if_neg fun heq => hb ⟨c, a 0, heq.symm⟩
  have h0 : levelCoeff₂ m T 0 = β 0 := by
    have e1 := sum_levelCoeff_eq_constantCoeff_atEveryPrime hEV T (m := m)
    have e2 := sum_levelCoeff_eq_constantCoeff_atEveryPrime hEV f (m := m)
    have hTcc : constantCoeff T = 0 := by
      rw [hT, map_sum]
      exact Finset.sum_eq_zero fun c _ => by rw [AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.constantCoeff_push_of_rules hPU, hgcc c]
    rw [hTcc, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at e1
    rw [hf0, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at e2
    rw [Finset.sum_congr rfl fun b hb => hne b (Finset.ne_of_mem_erase hb)] at e1
    linear_combination e1 - e2
  refine ⟨g, hgcc, fun b => ?_⟩
  rw [levelCoeff_sub_atEveryPrime hEV, Pi.sub_apply]
  by_cases hb : b = 0
  · rw [hb, h0, sub_self]
  · rw [hne b hb, sub_self]

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
