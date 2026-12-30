import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.TowerLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.BoundedAdditiveMaps
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.CocycleSymmetry

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

theorem rpow_sub_logb_norm_de_eq {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    (S : gaussFieldSetting p CC) (hde : S.de ≠ 0) (m0 : ℕ) :
    (p : ℝ) ^ ((m0 : ℝ) + 1 - Real.logb p ‖S.de‖) = (p : ℝ) ^ (m0 + 1) * ‖S.de‖⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (p : ℝ) ≠ 1 := by exact_mod_cast hp.ne_one
  rw [Real.rpow_sub hpos, Real.rpow_logb hpos hp1 (norm_pos_iff.2 hde), div_eq_mul_inv]
  congr 1
  rw [← Real.rpow_natCast]
  push_cast
  rfl

theorem cocycleSplittingOnSubgroupAt_log_natDegree {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC]
    [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC] [IsAlgClosed CC]
    (S : gaussFieldSetting p CC) :
    cocycleSplittingOnSubgroupAt S (Nat.log p S.F.natDegree)
      ((Nat.log p S.F.natDegree : ℝ) + 1 - Real.logb p ‖S.de‖) := by
  classical
  intro ε r κ h b t ht hbt _hcont hcoc hoo
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hde0 := de_ne_zero S
  have hde : 0 < ‖S.de‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hde0)
  set m0 := Nat.log p S.F.natDegree with hm0
  rw [rpow_sub_logb_norm_de_eq S hde0 m0]
  set P := (p : ℝ) ^ (m0 + 1) * ‖S.de‖⁻¹ with hP
  have hP0 : 0 ≤ P := by positivity
  obtain ⟨hI0, hIN⟩ := kummerImageIndexBoundAt_thm S ε r κ h
  obtain ⟨s, hs⟩ := (kummerDualGeneratorsOfIndexBoundAt_thm S).2 ε r κ h hI0 hIN
  have hs' : isKummerDualGenerators S κ m0 s := hs
  obtain ⟨hmem, hcomm⟩ := cocycle_mem_towerLimit_and_symm S h b hcoc hoo
  rcases ht.lt_or_eq with htpos | ht0
  swap
  ·
    subst ht0
    have hb0 : ∀ σ, b σ = 0 := fun σ => norm_le_zero_iff.1 (hbt σ)
    refine ⟨fun _ => 0, 0, fun j => ⟨fun σ _ => map_zero _, by simp⟩, by simp, fun σ _ => ?_⟩
    simp [hb0]
  set c : Fin S.g → CC := fun j => b (s j) with hc
  have hcoc' : ∀ j l, (s j).1 (c l) - c l = (s l).1 (c j) - c j := fun j l => hcomm (s l) (s j)
  obtain ⟨x, hx, hxn, β', hβ', hceq⟩ := exists_level_add_coboundary_of_cocycle_tuple S h hs' c (fun l => hmem _) t htpos
    (fun l => hbt _) hcoc'
  have hpm : ((p : CC) ^ m0) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
  have hpmn : ‖(p : CC) ^ m0‖ = ((p : ℝ) ^ m0)⁻¹ := by rw [norm_pow, S.norm_p, inv_pow]
  set β : Fin S.g → CC := fun j => β' j / (p : CC) ^ m0 with hβ
  have hβfix : ∀ j, ∀ σ ∈ kummerCongruenceSubgroup S κ m0, σ.1 (β j) = β j := by
    intro j σ hσ
    simp only [hβ, map_div₀, map_pow, map_natCast, kummerCongruenceSubgroup_fixes_rootTowerLevel S h m0 σ hσ _ (hβ' j).1]
  have hβn : ∀ j, ‖β j‖ ≤ P * t := by
    intro j
    simp only [hβ, norm_div, hpmn, div_inv_eq_mul, hP]
    have := (hβ' j).2
    have h1 : (p : ℝ) ^ m0 ≤ (p : ℝ) ^ (m0 + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (Nat.le_succ m0)
    have h2 : ‖β' j‖ * (p : ℝ) ^ m0 ≤ ‖S.de‖⁻¹ * t * (p : ℝ) ^ m0 :=
      mul_le_mul_of_nonneg_right this (by positivity)
    nlinarith [norm_nonneg (β' j)]
  have hxP : ‖x‖ ≤ P * t := by
    have h1 : (p : ℝ) ≤ (p : ℝ) ^ (m0 + 1) := by
      calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) (by omega)
    calc ‖x‖ ≤ p * ‖S.de‖⁻¹ * t := hxn
      _ ≤ P * t := by
        simp only [hP]
        apply mul_le_mul_of_nonneg_right _ htpos.le
        exact mul_le_mul_of_nonneg_right h1 hde.le
  refine ⟨β, x, fun j => ⟨hβfix j, hβn j⟩, hxP, ?_⟩
  set D : isometricAutFixing S.FF → CC := fun σ => b σ - (σ.1 x - x) with hD
  have hDm : ∀ σ ∈ kummerCongruenceSubgroup S κ m0, D σ ∈ rootTowerLevel S r m0 := by
    intro σ hσ
    apply mem_towerLevel_of_fixed_by_dualGenerators S h hs' ((rootTowerLimitSubfield S r).sub_mem (hmem σ)
      ((rootTowerLimitSubfield S r).sub_mem (isometricAut_mem_rootsAdjoinClosure S h σ x hx) hx))
    intro j
    have e1 := hcomm σ (s j)
    have e2 := isometricAut_comm_on_rootsAdjoinClosure S h (s j) σ x hx
    have e3 := hceq j
    have e4 : σ.1 (β' j) = β' j := kummerCongruenceSubgroup_fixes_rootTowerLevel S h m0 σ hσ _ (hβ' j).1
    simp only [hD, map_sub]
    have e5 : σ.1 (c j) = σ.1 (β' j) + (σ.1 ((s j).1 x) - σ.1 x) := by
      rw [e3, map_add, map_sub]
    simp only [hc] at e5 e1 e3
    linear_combination e1 + e5 - e2 + e4 - e3
  set ψ : isometricAutFixing S.FF → CC := fun σ => D σ - ∑ j, β j * S.zp (κ j σ) with hψ
  obtain ⟨Cz, hCz⟩ := (isCompact_univ (X := ℤ_[p])).exists_bound_of_continuousOn
    S.zp_cont.continuousOn
  have hψ0 := bounded_additive_eq_zero_on_kummerCongruence S h s hs' ψ (t + 2 * ‖x‖ + ∑ j, ‖β j‖ * Cz)
    (fun σ hσ τ hτ => by
      have hDτ : σ.1 (D τ) = D τ := kummerCongruenceSubgroup_fixes_rootTowerLevel S h m0 σ hσ _ (hDm τ hτ)
      simp only [hψ, hD, kummerMap_mul_eq_add S h, map_add, mul_add, Finset.sum_add_distrib] at hDτ ⊢
      rw [hcoc, isometricAutFixing_mul_apply]
      simp only [map_sub] at hDτ
      linear_combination hDτ)
    (fun j => by
      simp only [hψ, hD]
      rw [show b (s j) = c j from rfl, hceq j]
      simp only [hs' _ j, apply_ite S.zp, map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, map_pow, map_natCast, hβ]
      field_simp
      ring)
    (fun σ hσ => by
      simp only [hψ, hD, hoo σ hσ, Goo_fix S h σ hσ x hx, show ∀ j, κ j σ = 0 from hσ,
        map_zero, mul_zero, Finset.sum_const_zero]
      ring)
    (fun σ _ => by
      simp only [hψ, hD]
      calc ‖b σ - (σ.1 x - x) - ∑ j, β j * S.zp (κ j σ)‖
          ≤ ‖b σ‖ + (‖σ.1 x‖ + ‖x‖) + ∑ j, ‖β j‖ * Cz := by
            refine le_trans (norm_sub_le _ _) (add_le_add (le_trans (norm_sub_le _ _)
              (add_le_add le_rfl (norm_sub_le _ _))) ?_)
            refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j _ => ?_)
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hCz _ (Set.mem_univ _)) (norm_nonneg _)
        _ ≤ t + 2 * ‖x‖ + ∑ j, ‖β j‖ * Cz := by
            rw [isometricAutFixing_norm]
            linarith [hbt σ])
  intro σ hσ
  have := hψ0 σ hσ
  simp only [hψ, hD] at this
  linear_combination this

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
