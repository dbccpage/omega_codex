import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.AsaiPoles.TwistPole

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.AsaiPolesTheorem
open GeneralLinearForms.SatakeSystemBackground

theorem orders {Hp Hm H₃ : ℂ → ℂ} {u u' : ℝ} {m' : ℕ} (hHp : DifferentiableOn ℂ Hp {s | 0 < s.re})
    (hHm : DifferentiableOn ℂ Hm {s | 0 < s.re}) (hH₃ : DifferentiableOn ℂ H₃ {s | 0 < s.re})
    (hH₃0 : ∀ s : ℂ, 1 ≤ s.re → H₃ s ≠ 0)
    (heq : ∀ s : ℂ, 0 < s.re → Hp s * Hm s * (s - 1 - u' * I) ^ m' = H₃ s * (s - 1 - u * I) ^ 2)
    (hpole : (Hp (1 + u * I) ≠ 0 ∨ Hm (1 + u * I) ≠ 0) → m' = 1 ∧ u' = u) :
    ∃ (m : ℕ) (K : ℂ → ℂ), AnalyticOnNhd ℂ K {s | 1 ≤ s.re} ∧ (∀ s : ℂ, 1 ≤ s.re → K s ≠ 0) ∧
      ∀ s : ℂ, 2 < s.re → Hp s / (s - 1 - u * I) = K s / (s - 1 - u * I) ^ m := by
  have hsub : ∀ s : ℂ, s - 1 - u * I = s - (1 + u * I) := fun s => by ring
  have hre : (1 + u * I).re = 1 := by simp
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hs₀m : (1 + u * I) ∈ {s : ℂ | 0 < s.re} := by show 0 < (1 + u * I).re; rw [hre]; norm_num
  have hN := hopen.mem_nhds hs₀m
  have hoff : ∀ s : ℂ, 1 ≤ s.re → s ≠ 1 + u * I → Hp s ≠ 0 := by
    intro s hs hne h0
    have := heq s (by linarith)
    rw [h0, zero_mul, zero_mul, hsub] at this
    exact mul_ne_zero (hH₃0 s hs) (pow_ne_zero _ (sub_ne_zero.2 hne)) this.symm
  by_cases hp0 : Hp (1 + u * I) = 0
  · have hKd := (differentiableOn_dslope hN).2 hHp
    have hK0 : dslope Hp (1 + u * I) (1 + u * I) ≠ 0 := by
      intro hK
      have hK₂d := (differentiableOn_dslope hN).2 hKd
      have hHpK : ∀ s, Hp s = (s - (1 + u * I)) ^ 2 * dslope (dslope Hp (1 + u * I)) (1 + u * I) s := by
        intro s
        have e1 := sub_smul_dslope Hp (1 + u * I) s
        have e2 := sub_smul_dslope (dslope Hp (1 + u * I)) (1 + u * I) s
        rw [hp0, sub_zero, smul_eq_mul] at e1
        rw [hK, sub_zero, smul_eq_mul] at e2
        rw [← e1, ← e2]; ring
      have hev : ∀ᶠ s in 𝓝[≠] (1 + u * I),
          dslope (dslope Hp (1 + u * I)) (1 + u * I) s * Hm s * (s - 1 - u' * I) ^ m' = H₃ s := by
        filter_upwards [nhdsWithin_le_nhds hN, self_mem_nhdsWithin] with s hs hne
        have := heq s hs
        rw [hHpK, hsub] at this
        have hn : (s - (1 + u * I)) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hne)
        apply mul_left_cancel₀ hn; linear_combination this
      have hc1 : ContinuousAt (fun s => dslope (dslope Hp (1 + u * I)) (1 + u * I) s * Hm s * (s - 1 - u' * I) ^ m')
          (1 + u * I) :=
        (((hK₂d.differentiableAt hN).continuousAt).mul ((hHm.differentiableAt hN).continuousAt)).mul (by fun_prop)
      have hc2 : ContinuousAt H₃ (1 + u * I) := (hH₃.differentiableAt hN).continuousAt
      have hlim := tendsto_nhds_unique (Filter.Tendsto.congr' hev (hc1.tendsto.mono_left nhdsWithin_le_nhds))
        (hc2.tendsto.mono_left nhdsWithin_le_nhds)
      have hH₃s₀ := hH₃0 (1 + u * I) (by rw [hre])
      have hHm0 : Hm (1 + u * I) ≠ 0 := fun h => hH₃s₀ (by rw [← hlim, h]; ring)
      obtain ⟨hm1, hu⟩ := hpole (Or.inr hHm0)
      rw [hm1, hu, hsub, sub_self, pow_one, mul_zero] at hlim
      exact hH₃s₀ hlim.symm
    refine ⟨0, dslope Hp (1 + u * I), fun s hs => analyticAt_of_differentiableOn_re_pos₂ hKd s (by simp at hs ⊢; linarith), fun s hs => ?_,
      fun s hs => ?_⟩
    · by_cases hne : s = 1 + u * I
      · rw [hne]; exact hK0
      · rw [dslope_of_ne _ hne, slope_def_field, hp0, sub_zero]
        exact div_ne_zero (hoff s hs hne) (sub_ne_zero.2 hne)
    · have hne : s ≠ 1 + u * I := fun h => by rw [h] at hs; linarith [hre]
      rw [dslope_of_ne _ hne, slope_def_field, hp0, sub_zero, pow_zero, div_one, hsub]
  · refine ⟨1, Hp, fun s hs => analyticAt_of_differentiableOn_re_pos₂ hHp s (by simp at hs ⊢; linarith), fun s hs => ?_, fun s _ => by rw [pow_one]⟩
    by_cases hne : s = 1 + u * I
    · rw [hne]; exact hp0
    · exact hoff s hs hne

end GeneralLinearForms.Proofs₂.AsaiPolesTheorem
