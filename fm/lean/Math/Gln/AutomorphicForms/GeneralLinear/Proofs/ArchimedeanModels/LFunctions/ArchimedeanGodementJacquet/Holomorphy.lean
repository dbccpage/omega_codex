import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.SchwartzTranslate

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.GodementJacquetConvergence₂ → ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → WhittakerZetaHolomorphyHalfPlane := by
  intro hch hzc higi 𝕜 _ _ _ μ n ν W hSD hν hW hU
  obtain ⟨ε, hε, hz⟩ := hzc 𝕜 μ hSD n ν hν W hW hU
  obtain ⟨hmul, hpos, hcont, -⟩ := hch 𝕜
  refine ⟨ε, hε, fun Ψ g => ?_⟩
  obtain ⟨Ψ', hΨ'⟩ := tr Ψ g
  have hd : ∀ y : GL (Fin n) 𝕜, 0 < md y.val.det := fun y => hpos _ ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero
  have e1 : ∀ (s : ℂ) (y : GL (Fin n) 𝕜), Ψ y.val * W (g * (MonoidHom.id _) y) * ch (0, s) (dt y) * (md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ)
      = exp (-(s + ((n : ℂ) - 1) / 2) * Real.log (md g.val.det)) * (Ψ' (g * y).val * W (g * y) * mp (g * y).val.det (s + ((n : ℂ) - 1) / 2)) := by
    intro s y
    have h1 : (dt y).val = y.val.det := rfl
    rw [hΨ', h1, MonoidHom.id_apply, Units.val_mul, Matrix.det_mul, Real.rpow_def_of_pos (hd y)]
    unfold ArchimedeanWhittaker.ch mp
    rw [h1, hmul, Real.log_mul (hd g).ne' (hd y).ne']
    simp only [zpow_zero, one_mul]
    rw [Complex.ofReal_exp]
    generalize Ψ y.val = p
    generalize W (g * y) = q
    have hE : exp (s * (Real.log (md y.val.det) : ℝ)) * exp ((Real.log (md y.val.det) * (((n : ℝ) - 1) / 2) : ℝ))
        = exp (-(s + ((n : ℂ) - 1) / 2) * (Real.log (md g.val.det) : ℝ)) * exp ((s + ((n : ℂ) - 1) / 2) * ((Real.log (md g.val.det) + Real.log (md y.val.det) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (p * q) * hE
  have e2 : ∀ s : ℂ, GodementJacquetIntegralLeft μ (MonoidHom.id _) W Ψ (0, s) g = exp (-(s + ((n : ℂ) - 1) / 2) * Real.log (md g.val.det)) *
      ∫ x : Mx n 𝕜, (ex0 (fun x => Ψ' x.val * W x * mp x.val.det (((n : ℂ) - 1) / 2)) x / md (of x).det ^ n) * exp (s * (Real.log (md (of x).det) : ℝ)) ∂muM μ n n := by
    intro s
    unfold GodementJacquetIntegralLeft
    simp only [e1]
    rw [groupIntegral_const_mul₂, (higi 𝕜 μ hSD.1 n (fun x => Ψ' x.val * W x * mp x.val.det (s + ((n : ℂ) - 1) / 2)) g).1]
    unfold GeneralLinearIntegral
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [ex0]
    split_ifs with h
    · have h2 : h.unit.val.det = (of x).det := rfl
      unfold mp
      rw [h2, add_mul, add_comm (s * _), Complex.exp_add]
      ring
    · simp
  have hl : Measurable fun x : Mx n 𝕜 => Real.log (md (of x).det) :=
    Real.measurable_log.comp (hcont.comp (Continuous.matrix_det (by exact continuous_id))).measurable
  have h3 := differentiableOn_laplace_integral_halfPlane (muM μ n n) (fun x : Mx n 𝕜 => ex0 (fun x => Ψ' x.val * W x * mp x.val.det (((n : ℂ) - 1) / 2)) x / md (of x).det ^ n)
    (fun x => Real.log (md (of x).det)) hl (1 / 2 - ε / 2) fun σ hσ => by
      have := hz Ψ' σ (by simpa using hσ)
      unfold IGc at this
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [ex0]
      split_ifs with h
      · have h2 : h.unit.val.det = (of x).det := rfl
        unfold mp
        rw [h2, add_mul, add_comm ((σ : ℂ) * _), Complex.exp_add]
        ring
      · simp
  have h4 : Differentiable ℂ fun s : ℂ => exp (-(s + ((n : ℂ) - 1) / 2) * Real.log (md g.val.det)) :=
    (((differentiable_id.add_const _).neg).mul_const _).cexp
  exact (h4.differentiableOn.mul h3).congr fun s _ => e2 s

end GeneralLinearForms.Proofs₂.GodementJacquetHolomorphy
