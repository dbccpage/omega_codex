import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.HodgeTateLatticeBase.Bound

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem exists_norm_bounds_of_jointly_injective {h d e : ℕ} (c : Fin (d + 1) → (padicRationalSpace p h →+ ℂ_[p]))
    (up : Fin e → (padicRationalSpace p h →+ ℂ_[p])) (hc : ∀ j, Continuous (c j)) (hu : ∀ l, Continuous (up l))
    (hinj : ∀ a, (∀ j, c j a = 0) → a = 0) :
    ∃ m : ℝ, 0 < m ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ a : padicRationalSpace p h, m * ‖a‖ ≤ (⨆ j, ‖c j a‖) ∧ ∀ l, ‖up l a‖ ≤ M * ‖a‖ := by
  have hιn : ∀ q : ℚ_[p], ‖algebraMap ℚ_[p] ℂ_[p] q‖ = ‖q‖ := padicComplex_norm_algebraMap
  have hι : Continuous (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.continuous_of_bound (algebraMap ℚ_[p] ℂ_[p]) 1
      (fun q => by rw [hιn, one_mul])
  let F : padicRationalSpace p h → (Fin (d + 1) → ℂ_[p]) := fun a j => c j a
  have hFc : Continuous F := continuous_pi fun j => hc j
  have hK : IsCompact (Metric.sphere (0 : padicRationalSpace p h) 1) := isCompact_sphere 0 1
  obtain ⟨m, hm0, hm⟩ : ∃ m : ℝ, 0 < m ∧ ∀ b ∈ Metric.sphere (0 : padicRationalSpace p h) 1, m ≤ ‖F b‖ := by
    by_cases hs : (Metric.sphere (0 : padicRationalSpace p h) 1).Nonempty
    · obtain ⟨b, hb, hmin⟩ :=
        hK.exists_isMinOn hs (continuous_norm.comp hFc).continuousOn
      refine ⟨‖F b‖, ?_, fun x hx => hmin hx⟩
      apply norm_pos_iff.mpr
      intro h0
      have hb0 := hinj b (fun j => congrFun h0 j)
      rw [mem_sphere_zero_iff_norm, hb0, norm_zero] at hb
      exact zero_ne_one hb
    · exact ⟨1, one_pos, fun b hb => (hs ⟨b, hb⟩).elim⟩
  have hsup : ∀ a, ‖F a‖ ≤ ⨆ j, ‖c j a‖ := fun a =>
    (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun j => norm_nonneg _)).2 fun j =>
      le_ciSup (Finite.bddAbove_range fun j => ‖c j a‖) j
  have hsmul : ∀ (x : ℚ_[p]) (b : padicRationalSpace p h), ‖F (x • b)‖ = ‖x‖ * ‖F b‖ := by
    intro x b
    have hF : F (x • b) = algebraMap ℚ_[p] ℂ_[p] x • F b := by
      funext j
      simp only [F, Pi.smul_apply, smul_eq_mul]
      exact AbsoluteGrothendieck.MultivariableSenOperator.Base.continuous_addHom_map_padic_smul _ hι (c j) (hc j) x b
    rw [hF, norm_smul, hιn]
  have hfc : Continuous fun a : padicRationalSpace p h => fun l => up l a := continuous_pi fun l => hu l
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hfc.continuousOn
  refine ⟨m, hm0, max C 0, le_max_right _ _, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    refine ⟨?_, fun l => ?_⟩
    · rw [norm_zero, mul_zero]
      exact (norm_nonneg _).trans (hsup 0)
    · rw [map_zero, norm_zero, norm_zero, mul_zero]
  obtain ⟨x, b, hb, hx, rfl⟩ := AbsoluteGrothendieck.MultivariableSenOperator.Base.exists_smul_norm_one_eq a ha
  have hbS : b ∈ Metric.sphere (0 : padicRationalSpace p h) 1 := mem_sphere_zero_iff_norm.mpr hb
  have hxb : ‖x • b‖ = ‖x‖ := by rw [norm_smul, hb, mul_one]
  refine ⟨?_, fun l => ?_⟩
  · refine le_trans ?_ (hsup _)
    rw [hsmul, hxb, mul_comm m]
    exact mul_le_mul_of_nonneg_left (hm b hbS) (norm_nonneg _)
  · rw [hxb, AbsoluteGrothendieck.MultivariableSenOperator.Base.continuous_addHom_map_padic_smul _ hι (up l) (hu l) x b, norm_mul, hιn, mul_comm (max C 0)]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((norm_le_pi_norm (fun l => up l b) l).trans (hC b hbS)).trans (le_max_left _ _)

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
