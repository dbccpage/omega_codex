import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.SchwartzBruhatInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.RecurrencesAndSeparation.LocalGroups.CongruenceNormality

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

namespace GeneralLinearForms.Proofs₂.RecurrencePartialFourierTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.RecurrencesAndSeparation GeneralLinearForms.LocalZetaFunction GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_loc GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance GeneralLinearForms.GodementJacquet.FinitePlaceTestFunctionBounds

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_psi → GodementJacquet.AdicCompletionProperMeasure → GodementJacquet.St_lcF2 → GodementJacquet.St_lin → LocalZetaFunction.St_chr → PartialFourierSchwartzBruhat := by
  intro hb _ _ lcF _ _ chr k _ _ v μ hμ ι κ _ _ Θ h1 h2
  have Bs := hb k
  have pr : ProperSpace (v.adicCompletion k) := (lcF k v).1
  obtain ⟨ρ, hχ⟩ := chr k v
  obtain ⟨⟨δ, δ0, hδ⟩, R, R0, hR⟩ := uniformlyLocallyConstant_of_aux h1 h2
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  obtain ⟨n1, n0⟩ := norm_unif Bs hϖ
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one δ0 n1
  have s0 : 0 < ‖ϖ.val ^ N‖ := norm_pos_iff.2 (pow_ne_zero _ ϖ.ne_zero)
  have sδ : ‖ϖ.val ^ N‖ < δ := by rw [norm_pow]; exact hN
  suffices U : IsUniformlyLocallyConstantBounded (fun p : (ι → v.adicCompletion k) × (κ → v.adicCompletion k) => ∫ o, Θ (p.1, o) * psi (ev v (∑ j, o j * p.2 j)) ∂Measure.pi fun _ => μ) from isLocallyConstant_and_hasCompactSupport_of_ul U
  refine ⟨⟨min δ (ρ / (R + 1)), lt_min δ0 (div_pos hχ.pos (by linarith)), fun p p' hd => ?_⟩, max R (ρ / ‖ϖ.val ^ N‖), le_max_of_le_left R0, fun p hp => ?_⟩
  · refine integral_congr_ae (.of_forall fun o => ?_)
    beta_reduce
    rw [Prod.dist_eq] at hd
    have d1 : dist p.1 p'.1 < δ := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hd (min_le_left _ _))
    have d2 : dist p.2 p'.2 < ρ / (R + 1) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hd (min_le_right _ _))
    have hΘ : Θ (p.1, o) = Θ (p'.1, o) := hδ _ _ (by rw [Prod.dist_eq, dist_self]; exact max_lt d1 δ0)
    rw [hΘ]
    by_cases z : Θ (p'.1, o) = 0
    · rw [z, zero_mul, zero_mul]
    · congr 1
      have no : ‖o‖ ≤ R := by
        have := hR _ z
        rw [Prod.norm_def] at this
        exact (le_max_right _ _).trans this
      have e : ∑ j, o j * p.2 j = ∑ j, o j * p'.2 j + ∑ j, o j * (p.2 j - p'.2 j) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, hχ.add, hχ.one (∑ j, o j * (p.2 j - p'.2 j)) ?_, mul_one]
      refine norm_sum_le_ultrametric Bs _ _ hχ.pos.le fun j _ => ?_
      rw [norm_mul]
      have a1 : ‖o j‖ ≤ R := (norm_le_pi_norm o j).trans no
      have a2 : ‖p.2 j - p'.2 j‖ ≤ ρ / (R + 1) := by
        have : ‖(p.2 - p'.2) j‖ ≤ ‖p.2 - p'.2‖ := norm_le_pi_norm _ j
        rw [dist_eq_norm] at d2
        exact this.trans d2.le
      calc ‖o j‖ * ‖p.2 j - p'.2 j‖ ≤ R * (ρ / (R + 1)) := mul_le_mul a1 a2 (norm_nonneg _) R0
        _ ≤ ρ := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith [hχ.pos]
  · by_contra hlt
    rw [not_le] at hlt
    refine hp ?_
    beta_reduce
    rw [Prod.norm_def] at hlt
    rcases lt_max_iff.1 hlt with h | h
    · have : ∀ o, Θ (p.1, o) = 0 := fun o => by
        by_contra z
        have h3 := hR (p.1, o) z
        rw [Prod.norm_def] at h3
        have h4 : ‖p.1‖ ≤ R := (le_max_left _ _).trans h3
        linarith [le_max_left R (ρ / ‖ϖ.val ^ N‖)]
      simp only [this, zero_mul, integral_zero]
    · have h' : ρ / ‖ϖ.val ^ N‖ < ‖p.2‖ := lt_of_le_of_lt (le_max_right _ _) h
      obtain ⟨j, hj⟩ : ∃ j, ρ / ‖ϖ.val ^ N‖ < ‖p.2 j‖ := by
        by_contra hn
        push Not at hn
        exact absurd ((pi_norm_le_iff_of_nonneg (div_nonneg hχ.pos.le s0.le)).2 hn) (not_le.2 h')
      obtain ⟨y, hy, hne⟩ := hχ.non (ϖ.val ^ N * p.2 j) (by
        rw [norm_mul]
        rwa [div_lt_iff₀' s0] at hj)
      have tr := integral_add_right_eq_self (μ := Measure.pi fun _ : κ => μ) (fun o => Θ (p.1, o) * psi (ev v (∑ j, o j * p.2 j))) (Pi.single j (ϖ.val ^ N * y))
      have pt : ∀ o : κ → v.adicCompletion k, Θ (p.1, o + Pi.single j (ϖ.val ^ N * y)) * psi (ev v (∑ i, (o + Pi.single j (ϖ.val ^ N * y) : κ → v.adicCompletion k) i * p.2 i)) =
          psi (ev v (ϖ.val ^ N * p.2 j * y)) * (Θ (p.1, o) * psi (ev v (∑ i, o i * p.2 i))) := fun o => by
        have hΘ : Θ (p.1, o + Pi.single j (ϖ.val ^ N * y)) = Θ (p.1, o) := hδ _ _ (by
          rw [Prod.dist_eq, dist_self, dist_eq_norm, add_sub_cancel_left]
          refine max_lt δ0 ?_
          refine lt_of_le_of_lt ?_ sδ
          refine (pi_norm_le_iff_of_nonneg s0.le).2 fun i => ?_
          by_cases hi : i = j
          · subst hi
            rw [Pi.single_eq_same, norm_mul]
            exact mul_le_of_le_one_right s0.le hy
          · rw [Pi.single_eq_of_ne hi, norm_zero]; exact s0.le)
        have e : ∑ i, (o + Pi.single j (ϖ.val ^ N * y) : κ → v.adicCompletion k) i * p.2 i = ∑ i, o i * p.2 i + ϖ.val ^ N * p.2 j * y := by
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single j]
          · rw [Pi.single_eq_same]; ring
          · intro i _ hi
            rw [Pi.single_eq_of_ne hi, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hΘ, e, hχ.add]; ring
      simp only [pt] at tr
      rw [integral_const_mul] at tr
      have : (psi (ev v (ϖ.val ^ N * p.2 j * y)) - 1) * ∫ o, Θ (p.1, o) * psi (ev v (∑ j, o j * p.2 j)) ∂(Measure.pi fun _ : κ => μ) = 0 := by rw [sub_mul, tr, one_mul, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)

end GeneralLinearForms.Proofs₂.RecurrencePartialFourierTransform
