import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.UnipotentIntegrals.IteratedIntegral

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : ModulusCharacterKernelRules → St_sc → St_dec → St_c3 → GaussianApproximateIdentity → St_s1 → St_s2 := by
  intro _ hsc _ hc3 hai hs1 𝕜 _ _ _ μ hμ n W kL kR hW hL hR j hn hyp a g
  have := hμ.1
  have hq : n - 2 - j = (n - 2 - (j + 1)) + 1 := by omega
  have cL := hc3 𝕜 μ hμ.1 n 1 W kL hW hL (j + 1) (by omega) a
  have cR0 := hc3 𝕜 μ hμ.1 n 1 W kR hW hR j (by omega) a
  have cR := hc3 𝕜 μ hμ.1 n 1 W kR hW hR (j + 1) (by omega) a
  obtain ⟨ai1, ai2⟩ := hai 𝕜 μ hμ
  have Hc : Continuous fun s : 𝕜 => ∫ p, R3 W kR a (tv 0 (j + 2) s * g) (j + 1) p ∂μ.prod (Measure.pi fun _ => μ) :=
    cR.2.2.1.comp ((continuous_transvectionUnit₂ 0 (j + 2) (by omega) (by omega) (by omega)).mul continuous_const)
  obtain ⟨C, M, hCM⟩ := cR.2.2.2
  have hR0 : HasEntriesBoundedBy (GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.rho g) g := GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.entryBound_of_rho_le g le_rfl
  have hR1 : 1 ≤ GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.rho g := by
    unfold GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.rho
    linarith [norm_nonneg (fun a b => g.val a b : Mx n 𝕜), norm_nonneg (fun a b => g.inv a b : Mx n 𝕜)]
  have Hb : ∀ s : 𝕜, ‖∫ p, R3 W kR a (tv 0 (j + 2) s * g) (j + 1) p ∂μ.prod (Measure.pi fun _ => μ)‖ ≤
      (C * GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.rho g ^ M) * (1 + ‖s‖) ^ M := fun s => by
    have := (hCM (tv 0 (j + 2) s * g) ((1 + ‖s‖) * GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth.rho g) (by nlinarith [norm_nonneg s])
      (transvection_factorisation_aux 0 (j + 2) (by omega) (by omega) (by omega) s g _ hR0)).2
    calc _ ≤ _ := this
      _ = _ := by rw [mul_pow]; ring
  have limR := (ai2 _ _ M Hc Hb).1
  rw [transvectionUnit_zero₂ 0 (j + 2) (by omega) (by omega) (by omega), one_mul] at limR
  have limL := lb μ _ (L3 W kL a g (j + 1)) (cL.1 g).1 (fun p => p.2 (Fin.last j)) ((measurable_pi_apply _).comp measurable_snd)
  refine tendsto_nhds_unique limL (limR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  have hφc : Continuous fun r : 𝕜 => (gau 0 ((ε : 𝕜) * r) : ℂ) := gaussian_zero_continuous.comp (continuous_const.mul continuous_id)
  have hφi : Integrable (fun r : 𝕜 => (gau 0 ((ε : 𝕜) * r) : ℂ)) μ := by
    by_contra hni
    have h1 := ai1 ε 0 hε
    have h2 : (fun r : 𝕜 => (gau 0 ((ε : 𝕜) * r) : ℂ) * ek (r * 0)) = fun r : 𝕜 => (gau 0 ((ε : 𝕜) * r) : ℂ) := by
      funext r; simp [ek]
    rw [h2, integral_undef hni, mul_zero, gau_apply_zero, mul_one] at h1
    have : (ε ^ dd 𝕜)⁻¹ ≠ 0 := by positivity
    exact this (by exact_mod_cast h1.symm)
  have hu : Measurable fun p : 𝕜 × (Fin (n - 2 - j) → 𝕜) => -(p.2 ⟨0, by omega⟩ / p.1) :=
    Measurable.neg (Measurable.div (f := fun p : 𝕜 × (Fin (n - 2 - j) → 𝕜) => p.2 ⟨0, by omega⟩) (g := fun p => p.1)
      ((measurable_pi_apply _).comp measurable_snd) measurable_fst)
  have hψ : ∀ x : 𝕜, (((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ) * gau 0 ((ε : 𝕜)⁻¹ * -x) = (((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ) * gau 0 ((ε : 𝕜)⁻¹ * x) := by
    intro x; rw [mul_neg, gau_apply_neg]
  have hF : Integrable (fun p : 𝕜 × (Fin (n - 2 - j) → 𝕜) => R3 W kR a g j p *
      ((((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ) * gau 0 ((ε : 𝕜)⁻¹ * -(p.2 ⟨0, by omega⟩ / p.1)))) (μ.prod (Measure.pi fun _ => μ)) := by
    refine (cR0.1 g).2.mul_bdd (c := ‖(((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ)‖) ?_ (Eventually.of_forall fun p => ?_)
    · exact (measurable_const.mul (gaussian_zero_continuous.measurable.comp (measurable_const.mul hu))).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_gau_le_one _)
  symm
  rw [← la μ j _ (cL.1 g).1 _ hφc fun x => norm_gau_le_one _]
  simp only [st2 μ hs1 j hn W hW.2.1 kL kR a g (hyp a)]
  rw [fubini_integral_mul_character_integral_swap μ _ _ hφi _ (cR0.1 g).2 _ hu]
  simp only [ai1 ε _ hε]
  exact st5 μ (hsc 𝕜 μ hμ.1) j hn W kR a g (fun x => (((ε ^ dd 𝕜)⁻¹ : ℝ) : ℂ) * gau 0 ((ε : 𝕜)⁻¹ * x)) hψ hF

end GeneralLinearForms.Proofs₂.UnipotentIntegralInductiveStep
