import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Statement.Defs

namespace AbsoluteGrothendieck.MultivariableSenOperator.Base

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem continuous_addHom_map_padic_smul {h : ℕ} (ιq : ℚ_[p] →+* ℂ_[p]) (hι : Continuous ιq)
    (f : padicRationalSpace p h →+ ℂ_[p]) (hf : Continuous f) (q : ℚ_[p]) (a : padicRationalSpace p h) :
    f (q • a) = ιq q * f a := by
  have h1 : ∀ r : ℚ, f ((r : ℚ_[p]) • a) = ιq (r : ℚ_[p]) * f a := by
    intro r
    rw [map_ratCast_smul f ℚ_[p] ℂ_[p] r a, map_ratCast, smul_eq_mul]
  have hc1 : Continuous fun q : ℚ_[p] => f (q • a) := hf.comp (continuous_id.smul continuous_const)
  have hc2 : Continuous fun q : ℚ_[p] => ιq q * f a := hι.mul continuous_const
  exact congrFun ((Padic.denseRange_ratCast p).equalizer hc1 hc2 (funext h1)) q

theorem exists_smul_norm_one_eq {h : ℕ} (a : padicRationalSpace p h) (ha : a ≠ 0) :
    ∃ (x : ℚ_[p]) (b : padicRationalSpace p h), ‖b‖ = 1 ∧ ‖x‖ = ‖a‖ ∧ a = x • b := by
  have hne : Nonempty (Fin h) := by
    by_contra hn
    apply ha
    funext i
    exact (hn ⟨i⟩).elim
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => ‖a i‖
  have hn : ‖a‖ = ‖a i0‖ :=
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi0) (norm_le_pi_norm a i0)
  have hx : a i0 ≠ 0 := by
    intro h0
    apply ha
    rw [← norm_eq_zero, hn, h0, norm_zero]
  refine ⟨a i0, (a i0)⁻¹ • a, ?_, hn.symm, (smul_inv_smul₀ hx a).symm⟩
  rw [norm_smul, norm_inv, ← hn]
  exact inv_mul_cancel₀ (by rw [hn]; exact norm_ne_zero_iff.mpr hx)

theorem exists_norm_bounds_linear_forms {h e : ℕ} (ιq : ℚ_[p] →+* ℂ_[p]) (hι : Continuous ιq)
    (hιn : ∀ q, ‖ιq q‖ = ‖q‖) (c0 : padicRationalSpace p h →+ ℂ_[p]) (up : Fin e → (padicRationalSpace p h →+ ℂ_[p]))
    (hc : Continuous c0) (hu : ∀ l, Continuous (up l)) (hinj : ∀ a, c0 a = 0 → a = 0) :
    ∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ a : padicRationalSpace p h, m * ‖a‖ ≤ ‖c0 a‖ ∧ ∀ l, ‖up l a‖ ≤ M * ‖a‖ := by
  have hK : IsCompact (Metric.sphere (0 : padicRationalSpace p h) 1) := isCompact_sphere 0 1
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ b ∈ Metric.sphere (0 : padicRationalSpace p h) 1, m ≤ ‖c0 b‖ := by
    by_cases hs : (Metric.sphere (0 : padicRationalSpace p h) 1).Nonempty
    · obtain ⟨b, hb, hmin⟩ :=
        hK.exists_isMinOn hs (continuous_norm.comp hc).continuousOn
      refine ⟨‖c0 b‖, ?_, fun x hx => hmin hx⟩
      apply norm_pos_iff.mpr
      intro h0
      have hb0 := hinj b h0
      rw [mem_sphere_zero_iff_norm, hb0, norm_zero] at hb
      exact zero_ne_one hb
    · refine ⟨1, one_pos, fun b hb => (hs ⟨b, hb⟩).elim⟩
  have hfc : Continuous fun a : padicRationalSpace p h => fun l => up l a := continuous_pi fun l => hu l
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨m, hm0, max C 0, le_max_right _ _, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    simp
  obtain ⟨x, b, hb, hx, rfl⟩ := exists_smul_norm_one_eq a ha
  have hbS : b ∈ Metric.sphere (0 : padicRationalSpace p h) 1 := mem_sphere_zero_iff_norm.mpr hb
  have hxb : ‖x • b‖ = ‖x‖ := by rw [norm_smul, hb, mul_one]
  rw [hxb]
  refine ⟨?_, fun l => ?_⟩
  · rw [continuous_addHom_map_padic_smul ιq hι c0 hc x b, norm_mul, hιn, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hm b hbS) (norm_nonneg _)
  · rw [continuous_addHom_map_padic_smul ιq hι (up l) (hu l) x b, norm_mul, hιn, mul_comm (max C 0)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((norm_le_pi_norm (fun l => up l b) l).trans (hC b hbS)).trans (le_max_left _ _)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Base
