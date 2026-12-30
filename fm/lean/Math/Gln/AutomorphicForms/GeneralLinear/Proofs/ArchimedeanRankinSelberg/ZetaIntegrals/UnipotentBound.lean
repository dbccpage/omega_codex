import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.EntryBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaUnipotentBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃

theorem main : ArchimedeanWhittakerIntegrals.St_sc → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂ → ArchimedeanRankinSelberg.UnipotentSchwartzIntegralBound := by
  intro hsc _ hiw 𝕜 _ _ _ μ hμ n Ψ N
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Module.finrank ℝ ({p : Fin n × Fin n // p.1 < p.2} → 𝕜) + 1 := ⟨_, rfl⟩
  have iI : Integrable (fun v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => (1 + ‖v‖) ^ (-(m : ℝ))) (Measure.pi fun _ => μ) :=
    integrable_one_add_norm (by rw [hm]; push_cast; linarith)
  obtain ⟨J, hJ0, hJ⟩ : ∃ J : ℝ, 0 ≤ J ∧ ∫⁻ v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜, ENNReal.ofReal ((1 + ‖v‖) ^ (-(m : ℝ))) ∂(Measure.pi fun _ => μ) = ENNReal.ofReal J :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal iI.lintegral_lt_top.ne).symm⟩
  obtain ⟨Cψ, hC0, hC⟩ := schwartz_norm_le_inv_pow Ψ (m + n * N)
  refine ⟨Cψ * ((n : ℝ) + 1) ^ (m + n * N) * J, fun t o ho ht => ?_⟩
  have hX : ∀ (u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) (a b : Fin n), ((nN u).val * diagonal t) a b = (nN u).val a b * t b := fun u a b => by rw [mul_diagonal]
  have hPN : 0 ≤ ∏ j, ((1 + ‖t j‖) ^ N)⁻¹ := Finset.prod_nonneg fun j _ => by positivity
  have pt : ∀ u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜, ‖Ψ (of.symm ((nN u).val * diagonal t * o.val))‖ₑ ≤
      ENNReal.ofReal (Cψ * ((n : ℝ) + 1) ^ (m + n * N) * ∏ j, ((1 + ‖t j‖) ^ N)⁻¹) * ENNReal.ofReal ((1 + ‖fun p : {p : Fin n × Fin n // p.1 < p.2} => t p.1.2 * u p‖) ^ (-(m : ℝ))) := by
    intro u
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hC _).trans ?_)
    have h1 := rl n (m + n * N) m N rfl ‖(of.symm ((nN u).val * diagonal t * o.val) : Mx n 𝕜)‖ ‖fun p : {p : Fin n × Fin n // p.1 < p.2} => t p.1.2 * u p‖ (fun j => ‖t j‖)
      (norm_nonneg _) (norm_nonneg _) (fun _ => norm_nonneg _)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => by
        have h2 := ent hiw ((nN u).val * diagonal t) o ho p.1.1 p.1.2
        rw [hX, GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val] at h2
        unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂ at h2
        rw [if_neg (ne_of_lt p.2), dif_pos p.2, mul_comm] at h2
        exact h2)
      (fun j => by
        have h2 := ent hiw ((nN u).val * diagonal t) o ho j j
        rw [hX, GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_val] at h2
        unfold GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.UpperUnitriangularMatrix₂ at h2
        rw [if_pos rfl, one_mul] at h2
        exact h2)
    calc _ ≤ Cψ * (((n : ℝ) + 1) ^ (m + n * N) * ((1 + ‖fun p : {p : Fin n × Fin n // p.1 < p.2} => t p.1.2 * u p‖) ^ (-(m : ℝ)) * ∏ j, ((1 + ‖t j‖) ^ N)⁻¹)) :=
          mul_le_mul_of_nonneg_left h1 hC0
      _ = _ := by ring
  have hg : Measurable fun v : {p : Fin n × Fin n // p.1 < p.2} → 𝕜 => ENNReal.ofReal ((1 + ‖v‖) ^ (-(m : ℝ))) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.add measurable_norm).pow_const _)
  have hmm : Measurable (fun (z : {p : Fin n × Fin n // p.1 < p.2} → 𝕜) p => t p.1.2 * z p) := measurable_pi_lambda fun p => (measurable_pi_apply p).const_mul _
  have hs := GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.scal hsc μ hμ (fun p : {p : Fin n × Fin n // p.1 < p.2} => t p.1.2) (fun p => ht _)
  have e1 : ∫⁻ u : {p : Fin n × Fin n // p.1 < p.2} → 𝕜, ENNReal.ofReal ((1 + ‖fun p : {p : Fin n × Fin n // p.1 < p.2} => t p.1.2 * u p‖) ^ (-(m : ℝ))) ∂(Measure.pi fun _ => μ) =
      (∏ p : {p : Fin n × Fin n // p.1 < p.2}, ENNReal.ofReal (md (t p.1.2))⁻¹) * ENNReal.ofReal J := by
    rw [← hJ, ← smul_eq_mul, ← lintegral_smul_measure, ← hs, lintegral_map hg hmm]
  refine (lintegral_mono pt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e1, ← ENNReal.ofReal_prod_of_nonneg (fun p _ => inv_nonneg.mpr (modulus_pos_of_nonzero (ht _)).le),
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun p _ => inv_nonneg.mpr (modulus_pos_of_nonzero (ht _)).le), ← ENNReal.ofReal_mul (by positivity), cnt' n fun j => md (t j), Finset.prod_mul_distrib]
  congr 1; ring

end GeneralLinearForms.Proofs₂.ZetaUnipotentBound
