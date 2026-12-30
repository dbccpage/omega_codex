import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.DirichletSeriesPoles

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.EulerProductPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

theorem main : NumberFieldPlaces.St_q1 → EulerProductPoleOrder₂ → St_ps → St_pair := by
  intro hq1 hofL hps Θ hok k _ _ S a b ha hb
  obtain ⟨H, u, m, hHd, hH0, hE, hcase⟩ := hok.g3 k S a b ha hb
  have api := hok.api k
  obtain ⟨na, hna0, hna⟩ := api.card S a ha
  obtain ⟨nb, _, hnb⟩ := api.card S b hb
  let γ : Sys k := fun v => ten (a v) (SatakeSystemBackground.cj b v)
  have hsmall : Small S (na * nb) γ := by
    intro v hv
    refine ⟨by simp only [γ]; rw [hps.tensor_card, SatakeSystemBackground.cj, Multiset.card_map, hna v hv, hnb v hv], ?_⟩
    intro z hz
    simp only [γ, ten, SatakeSystemBackground.cj, Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, y', ⟨y, hy, rfl⟩, rfl⟩ := hz
    have h1 := ((api.uni S a ha v hv).2 x hx)
    have h2 := ((api.uni S b hb v hv).2 y hy)
    have hq : 0 ≤ q v := by linarith [(hq1 k).1 v]
    rw [norm_mul, Complex.norm_conj]
    have h3 : (‖x‖ * ‖y‖) ^ 2 < q v ^ 2 := by
      rw [mul_pow]
      calc ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 * q v := by gcongr
        _ < q v * q v := by
          apply mul_lt_mul_of_pos_right h1
          linarith [(hq1 k).1 v]
        _ = q v ^ 2 := by ring
    exact (abs_lt_of_sq_lt_sq' h3 hq).2.le
  have hJ : ∀ x ∈ Ici (1 : ℝ), AnalyticAt ℂ H (x : ℂ) ∧ H x ≠ 0 := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx
    refine ⟨hHd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds ?_), hH0 x (by simpa using hx1)⟩
    show (0 : ℝ) < (x : ℂ).re
    simp only [Complex.ofReal_re]; linarith
  have hPo := hofL k S (na * nb) m γ H u (Ici 1) hsmall hE hJ
  have hps1 : ps 1 γ = fun p => ps 1 a p * conj (ps 1 b p) := by
    funext p
    simp only [ps, γ]
    rw [hps.powerSumTensor, SatakeSystemBackground.cj, Multiset.map_map, map_multiset_sum, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun z _ => ?_
    simp [map_pow]
  rw [hps1] at hPo
  have hres : (if u = 0 then (m : ℂ) else 0) = if EqOff S a b then 1 else 0 := by
    rcases hcase with ⟨hm1, hbtw⟩ | ⟨hm0, hne⟩
    · by_cases hu : u = 0
      · have hab : EqOff S a b := by
          intro v hv
          rw [hbtw v hv, hu]
          simp [SatakeSystemBackground.tw, qs]
        rw [if_pos hu, if_pos hab, hm1]; simp
      · have hab : ¬ EqOff S a b := by
          intro hab
          apply hu
          have hall : ∀ v ∉ S, qs v (((u * na : ℝ)) * I) = 1 := by
            intro v hv
            have e := hbtw v hv
            rw [← hab v hv] at e
            have key : ∀ c : ℂ, ((a v).map (· * c)).prod = (a v).prod * c ^ (a v).card := by
              intro c
              rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, Multiset.map_id']
            have hp := congrArg Multiset.prod e
            simp only [SatakeSystemBackground.tw] at hp
            rw [key] at hp
            have hpr : (a v).prod ≠ 0 := by
              intro h0; have := (api.nrm S a ha v hv).1; rw [h0, norm_zero] at this; exact zero_ne_one this
            have hc : qs v (u * I) ^ (a v).card = 1 := (mul_eq_left₀ hpr).mp hp.symm
            rw [hna v hv] at hc
            rw [← hc]
            unfold qs
            rw [← Complex.cpow_nat_mul]
            congr 1
            push_cast; ring
          have h0 := (hq1 k).2.2 S (u * na) hall
          rcases mul_eq_zero.mp h0 with h | h
          · exact h
          · exact absurd h (by exact_mod_cast hna0.ne')
        rw [if_neg hu, if_neg hab]
    · rw [if_neg hne, hm0]; simp
  rw [← hres]
  exact hPo

end GeneralLinearForms.Proofs₂.EulerProductPairing
