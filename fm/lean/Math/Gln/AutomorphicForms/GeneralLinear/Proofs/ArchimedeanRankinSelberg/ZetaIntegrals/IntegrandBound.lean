import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.ZetaIntegrals.DiagonalCoordinates

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem unipotent_one₃ : Uni (1 : GL (Fin n) 𝕜) := by
  intro a b _; rw [Units.val_one, Matrix.one_apply]

theorem modulus_det_iwasawa_mk0 (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (y : GL (Fin n) 𝕜) (hy : Uni y) {t : Fin n → 𝕜} (ht : ∀ i, t i ≠ 0) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) :
    md (y * (dg (fun i => Units.mk0 _ (ht i)) * o)).val.det = ∏ i, md (t i) := modulus_det_iwasawa hiw y hy _ o ho

theorem prod_modulus_pos {t : Fin n → 𝕜} (ht : ∀ i, t i ≠ 0) : 0 < ∏ i, md (t i) := Finset.prod_pos fun i _ => modulus_pos_of_nonzero (ht i)

theorem nU (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (W : GL (Fin n) 𝕜 → ℂ) (ε : ℝ) (A : ℕ) (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) {t : Fin n → 𝕜} (ht : ∀ i, t i ≠ 0) :
    ‖inI (fun x => (‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) o t‖ =
      ‖W (dg (fun i => Units.mk0 _ (ht i)) * o)‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ (dg (fun i => Units.mk0 _ (ht i)) * o)‖) ^ A * (∏ j, md (t j)) ^ (1 - ε) *
        ∏ j : Fin n, md (t j) ^ (2 * (j.val : ℝ) - n) := by
  have hd := modulus_det_iwasawa_mk0 hiw 1 unipotent_one₃ ht o ho
  rw [one_mul] at hd
  unfold inI
  rw [dif_pos ht, norm_mul, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_modulusPow_of_pos _ (by rw [hd]; exact prod_modulus_pos ht), hd]
  have h1 : (1 - (ε : ℂ)).re = 1 - ε := by simp
  have h2 : ∀ j : Fin n, ‖mp (t j) (2 * (j.val : ℂ) - n)‖ = md (t j) ^ (2 * (j.val : ℝ) - n) := fun j => by
    rw [norm_modulusPow_of_pos _ (modulus_pos_of_nonzero (ht j))]; congr 1; simp
  rw [h1, Finset.prod_congr rfl fun j _ => h2 j]

theorem key [MeasurableSpace 𝕜] (μ : Measure 𝕜) (hiw : ArchimedeanRankinSelberg.IwasawaDecompositionBounds₂) (W : GL (Fin n) 𝕜 → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (s : ℂ) (ε : ℝ) (A Nt : ℕ) (C : ℝ)
    (o : GL (Fin n) 𝕜) (ho : IsUnitaryGL o) {t : Fin n → 𝕜} (ht : ∀ i, t i ≠ 0)
    (hC : ∫⁻ u, ‖Ψ (of.symm ((nN u).val * diagonal t * o.val))‖ₑ ∂(Measure.pi fun _ => μ) ≤
      ENNReal.ofReal (C * ∏ j : Fin n, (md (t j))⁻¹ ^ j.val * ((1 + ‖t j‖) ^ (Nt + A))⁻¹)) :
    ∫⁻ u, ‖Ψ (nN u * gm (of.symm (diagonal t)) * o).val * W (nN u * gm (of.symm (diagonal t)) * o) * mp (nN u * gm (of.symm (diagonal t)) * o).val.det (s + ((n : ℂ) - 1) / 2)‖ₑ *
        ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)) ∂(Measure.pi fun _ => μ) ≤
      ENNReal.ofReal (|C| * ((‖inI (fun x => (‖W x‖ ^ 2 / (1 + ‖ArchimedeanWhittaker.lastRow₃ x‖) ^ A : ℝ) * mp x.val.det (1 - ε)) o t‖ +
        ∏ i, md (t i) ^ (2 * s.re + ε - 1 - 1) * ((1 + ‖t i‖) ^ Nt)⁻¹) / 2)) := by
  rw [gD ht]
  have hρ : 0 ≤ ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n) := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (modulus_pos_of_nonzero (ht i)).le _
  have hP : ∀ p : ℝ, 0 ≤ (∏ j, md (t j)) ^ p := fun p => Real.rpow_nonneg (prod_modulus_pos ht).le _
  have e : ∀ u, ‖Ψ (nN u * dg (fun i => Units.mk0 _ (ht i)) * o).val * W (nN u * dg (fun i => Units.mk0 _ (ht i)) * o) *
        mp (nN u * dg (fun i => Units.mk0 _ (ht i)) * o).val.det (s + ((n : ℂ) - 1) / 2)‖ₑ * ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)) =
      ‖Ψ (of.symm ((nN u).val * diagonal t * o.val))‖ₑ * ENNReal.ofReal (‖W (dg (fun i => Units.mk0 _ (ht i)) * o)‖ * (∏ j, md (t j)) ^ (s.re + ((n : ℝ) - 1) / 2) *
        ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)) := by
    intro u
    have hd := modulus_det_iwasawa_mk0 hiw (nN u) (GeneralLinearForms.Proofs₂.UnipotentGroupHaarMeasure.nN_uni u) ht o ho
    have e1 : ‖Ψ (nN u * dg (fun i => Units.mk0 _ (ht i)) * o).val‖ₑ = ‖Ψ (of.symm ((nN u).val * diagonal t * o.val))‖ₑ := rfl
    have e2 : (s + ((n : ℂ) - 1) / 2).re = s.re + ((n : ℝ) - 1) / 2 := by simp
    rw [enorm_mul, enorm_mul, e1, mul_assoc, mul_assoc, ← ofReal_norm (W _), ← ofReal_norm (mp _ _), mul_assoc (nN u), norm_whittaker_unipotent_mul₃ W hW,
      norm_modulusPow_of_pos _ (by rw [hd]; exact prod_modulus_pos ht), hd, e2, ← ENNReal.ofReal_mul (hP _), ← ENNReal.ofReal_mul (norm_nonneg _)]
    congr 2; ring
  rw [lintegral_congr e, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  have hQ : 0 ≤ ∏ j : Fin n, (md (t j))⁻¹ ^ j.val * ((1 + ‖t j‖) ^ (Nt + A))⁻¹ :=
    Finset.prod_nonneg fun j _ => by have := modulus_pos_of_nonzero (ht j); positivity
  refine (mul_le_mul_left (hC.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) hQ))) _).trans ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg (abs_nonneg C) hQ), mul_assoc]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (abs_nonneg C))
  rw [nU hiw W ε A o ho ht, mul_comm]
  exact pw n (fun j => md (t j)) (fun j => 1 + ‖t j‖) (fun j => modulus_pos_of_nonzero (ht j)) (fun j => by linarith [norm_nonneg (t j)]) _ _ s.re ε A Nt (norm_nonneg _)
    (by linarith [norm_nonneg (ArchimedeanWhittaker.lastRow₃ (dg (fun i => Units.mk0 _ (ht i)) * o))]) (one_add_norm_lastRow_le_prod hiw _ o ho)

end GeneralLinearForms.Proofs₂.ZetaIntegralConvergence₃
