import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.KummerCocycle.DenseSolutions

noncomputable section

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt Filter Topology

namespace AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData

variable {p : ℕ} [hp : Fact (Nat.Prime p)]

theorem continuous_inertia_smul (σ : padicInertiaSubgroup p) : Continuous fun y : ℂ_[p] => σ • y :=
  galoisExtendCompletion_continuous (σ : padicAbsGaloisGroup p)

theorem exists_fixed_chi_mul_smul_sub_eq (γ : padicInertiaSubgroup p) (C : ℝ) (hC : 0 < C)
    (hb : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      ‖o‖ ≤ C * ‖(rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o - o‖)
    (e : ℂ_[p]) (he : isFixedBySubgroup p (cyclotomicCharKer p) e) :
    ∃ y : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) y ∧ (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • y - y = e := by
  have hinj : ∀ o : ℂ_[p], isFixedBySubgroup p (cyclotomicCharKer p) o →
      (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • o = o → o = 0 := by
    intro o ho h
    have h1 := hb o ho
    rw [h, sub_self, norm_zero, mul_zero] at h1
    exact norm_le_zero_iff.1 h1
  choose E Y hE hYX hYT using fun k : ℕ =>
    bd_dense γ hinj e he ((1 / 2 : ℝ) ^ k) (by positivity)
  have hfixsub : ∀ n m, isFixedBySubgroup p (cyclotomicCharKer p) (Y n - Y m) := by
    intro n m σ hσ
    have h := bd_smul_sub σ (Y n) (Y m)
    have h1 : σ • Y n = Y n := hYX n σ hσ
    have h2 : σ • Y m = Y m := hYX m σ hσ
    rw [h1, h2] at h
    exact h
  have hstep : ∀ n, dist (Y n) (Y (n + 1)) ≤ C * (1 / 2 : ℝ) ^ n := by
    intro n
    rw [dist_eq_norm]
    have h1 := hb _ (hfixsub n (n + 1))
    have h2 : (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • (Y n - Y (n + 1)) - (Y n - Y (n + 1)) =
        E n - E (n + 1) := by
      rw [← hYT n, ← hYT (n + 1), bd_smul_sub]
      ring
    rw [h2] at h1
    have h3 : ‖E n - E (n + 1)‖ ≤ (1 / 2 : ℝ) ^ n := by
      have e1 : E n - E (n + 1) = -(e - E n) + (e - E (n + 1)) := by ring
      rw [e1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_neg]; exact (hE n).le
      · refine (hE (n + 1)).le.trans ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    exact h1.trans (mul_le_mul_of_nonneg_left h3 hC.le)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2 : ℝ) C (by norm_num) hstep)
  refine ⟨y, fun σ hσ => ?_, ?_⟩
  · have h1 : Tendsto (fun n => σ • Y n) atTop (𝓝 (σ • y)) :=
      ((continuous_inertia_smul σ).tendsto y).comp hy
    have h2 : (fun n => σ • Y n) = Y := funext fun n => (hYX n σ hσ : σ • Y n = Y n)
    rw [h2] at h1
    exact (tendsto_nhds_unique hy h1).symm
  · have hTc : Continuous fun z : ℂ_[p] => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • z - z :=
      (continuous_const.mul (continuous_inertia_smul γ)).sub continuous_id
    have h1 := (hTc.tendsto y).comp hy
    have h2 : ((fun z : ℂ_[p] => (rankOneBaseCp p).ι (inertiaCyclotomicCharVal p γ) * γ • z - z) ∘ Y) = E :=
      funext fun n => hYT n
    rw [h2] at h1
    have h3 : Tendsto E atTop (𝓝 e) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      rw [norm_sub_rev]
      exact (hE n).le
    exact tendsto_nhds_unique h1 h3

end AbsoluteGrothendieck.SenDataFromTilt.KummerCocycleData
