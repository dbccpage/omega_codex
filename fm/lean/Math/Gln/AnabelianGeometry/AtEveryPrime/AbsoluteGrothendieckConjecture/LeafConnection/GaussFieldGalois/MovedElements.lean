import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.GaussFieldGalois.MovedElements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.TA AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.GaussFields.HyodoTheorem Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_fixed_moved_by_cyclotomicCharKer_atEveryPrime (hp3 : 2 ≤ p) (U : Subgroup (padicInertiaSubgroup p)) [hN : U.Normal] (hU : IsOpen (U : Set (padicInertiaSubgroup p)))
    (η : ℝ) (hη : 0 < η) (n : padicInertiaSubgroup p) (hn0 : n ∈ cyclotomicCharKer p) (hn : n ∉ U) :
    ∃ x : ℂ_[p], (∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) ∧ ‖x‖ ≤ (p : ℝ) ^ η ∧ 1 ≤ ‖n • x - x‖ := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨α, hα, hαn, Q, hQ, hQu, hQs⟩ := AbsoluteGrothendieck.SenDataFromTilt.Top.tateSenTraceCp_of_two_le_atEveryPrime p hp3 (min η (1 / 2))
    (lt_min hη one_half_pos) U (Subgroup.zpowers n ⊔ U) hU le_sup_right
    (fun g _ h hh => hN.conj_mem h hh g)
  have hsum : ∀ x : ℂ_[p], (∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • x = x) →
      ‖∑ q ∈ Q, q • x - (Q.card : ℂ_[p]) * x‖ ≤ ‖n • x - x‖ := by
    intro x hx
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _)
      fun q hq => gl_move U n hn0 x hx q (hQ q hq)
  by_cases hd : p ∣ Q.card
  · refine ⟨α, hα, hαn.trans (Real.rpow_le_rpow_of_exponent_le hp1.le (min_le_left _ _)), ?_⟩
    by_contra hlt
    have h1 := (hsum α hα).trans_lt (not_le.1 hlt)
    rw [hQs] at h1
    obtain ⟨k, hk⟩ := hd
    have h2 : ‖(Q.card : ℂ_[p]) * α‖ < 1 := by
      rw [hk, Nat.cast_mul, norm_mul, norm_mul, (AbsoluteGrothendieck.SenOperatorRankOne.Stmt.rankOneBaseCp p).norm_p]
      have h3 : ‖α‖ < p := hαn.trans_lt (by
        conv_rhs => rw [← Real.rpow_one (p : ℝ)]
        exact Real.rpow_lt_rpow_of_exponent_lt hp1 ((min_le_right _ _).trans_lt (by norm_num)))
      have h4 : ‖(k : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one _ _
      rw [mul_assoc, inv_mul_lt_iff₀ (by linarith), mul_one]
      exact (mul_le_of_le_one_left (norm_nonneg _) h4).trans_lt h3
    have h5 := IsUltrametricDist.norm_add_le_max (1 - (Q.card : ℂ_[p]) * α) ((Q.card : ℂ_[p]) * α)
    rw [sub_add_cancel, norm_one] at h5
    exact absurd (h5.trans_lt (max_lt h1 h2)) (lt_irrefl _)
  · obtain ⟨y, hy, hny⟩ := gl_moved U hU n hn
    have hz : ∀ σ ∈ U ⊓ cyclotomicCharKer p, σ • (n • y - y) = n • y - y := by
      intro σ hσ
      have e : σ * n = n * (n⁻¹ * σ * n⁻¹⁻¹) := by group
      rw [inertia_smul_sub₂, ← inertia_mul_smul₂, e, inertia_mul_smul₂, hy _ (hN.conj_mem σ hσ.1 n⁻¹), hy σ hσ.1]
    have hn2 : n ∈ (Subgroup.zpowers n ⊔ U) ⊓ cyclotomicCharKer p :=
      ⟨Subgroup.mem_sup_left (Subgroup.mem_zpowers n), hn0⟩
    choose f hf using fun q : Q => (hQu (q * n) (Subgroup.mul_mem _ (hQ q q.2) hn2)).exists
    have hinj : Function.Injective fun q : Q => (⟨f q, (hf q).1⟩ : Q) := by
      intro a b hab
      have e : f a = f b := congrArg Subtype.val hab
      have h1 := U.mul_mem (U.inv_mem (hf a).2) (hf b).2
      rw [e] at h1
      have h2 := hN.conj_mem _ h1 n
      have h3 : (a : padicInertiaSubgroup p)⁻¹ * b ∈ U := by
        convert h2 using 1
        group
      exact Subtype.ext ((hQu b (hQ b b.2)).unique ⟨a.2, h3⟩ ⟨b.2, by simp⟩)
    have h0 : ∑ q ∈ Q, q • (n • y - y) = 0 := by
      simp_rw [inertia_smul_sub₂]
      rw [Finset.sum_sub_distrib, sub_eq_zero, ← Finset.sum_coe_sort, ← Finset.sum_coe_sort Q,
        ← (Finite.injective_iff_bijective.1 hinj).sum_comp fun q : Q => (q : padicInertiaSubgroup p) • y]
      refine Finset.sum_congr rfl fun q _ => ?_
      have e : (q : padicInertiaSubgroup p) * n = f q * ((f q)⁻¹ * (q * n)) := by group
      have e2 := hy _ (hf q).2
      show (q : padicInertiaSubgroup p) • n • y = f q • y
      rw [← e2, ← inertia_mul_smul₂ (f q), ← e, e2, inertia_mul_smul₂]
    have hm1 : ‖(Q.card : ℂ_[p])‖ = 1 := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_natCast_eq_one_iff]
      exact (Nat.Prime.coprime_iff_not_dvd Fact.out).2 hd
    have h1 := hsum _ hz
    rw [h0, zero_sub, norm_neg, norm_mul, hm1, one_mul] at h1
    set z := n • y - y
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (sub_ne_zero.2 hny)
    obtain ⟨l, hl, hl0, hl1, hl2⟩ := gl_lam (p := p) η hη
    obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_zpow hz0 ((one_lt_inv₀ hl0).2 hl1)
    have hlj : ∀ σ ∈ cyclotomicCharKer p, σ • l ^ j = l ^ j := fun σ hσ =>
      (map_zpow₀ (galoisExtendCompletion (σ : padicAbsGaloisGroup p)) l j).trans (congrArg (· ^ j) (hl σ hσ))
    have hj0 : 0 < ‖l‖ ^ j := zpow_pos hl0 j
    rw [inv_zpow, inv_le_iff_one_le_mul₀ hj0] at hj1
    rw [zpow_add_one₀ (inv_pos.2 hl0).ne', inv_zpow, lt_inv_mul_iff₀ hj0] at hj2
    refine ⟨z * l ^ j, fun σ hσ => by rw [inertia_smul_mul₂, hz σ hσ, hlj σ hσ.2], ?_, ?_⟩
    · rw [norm_mul, norm_zpow, mul_comm]
      exact hj2.le.trans hl2
    · rw [inertia_smul_mul₂, hlj n hn0, ← sub_mul, norm_mul, norm_zpow]
      exact hj1.trans (mul_le_mul_of_nonneg_right h1 hj0.le)

end

end AbsoluteGrothendieck.LeafAlmostInvariantDescent.GaussFieldGalois
