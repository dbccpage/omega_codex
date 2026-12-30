import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.DeterminantDensity

open Matrix MeasureTheory Topology Set
open scoped ENNReal
noncomputable section
namespace GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
open GeneralLinearForms.SymmetricFunctions

variable {K : Type} [NormedField K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

theorem measurable_matrix_mul_left (p : Matrix (Fin n) (Fin n) K) : Measurable fun x : Mx n K => of.symm (p * of x) :=
  (show Continuous fun x : Mx n K => (of.symm (p * of x) : Mx n K) from
    Continuous.matrix_mul continuous_const continuous_id).measurable
theorem measurable_matrix_mul_right (p : Matrix (Fin n) (Fin n) K) : Measurable fun x : Mx n K => of.symm (of x * p) :=
  (show Continuous fun x : Mx n K => (of.symm (of x * p) : Mx n K) from
    Continuous.matrix_mul continuous_id continuous_const).measurable

theorem left (L : Measure (Mx n K)) (hU : ∀ᵐ x ∂L, IsUnit (of x)) (p : GL (Fin n) K)
    (h : L.map (fun x => of.symm (p.val * of x)) = ENNReal.ofReal (‖p.val.det‖⁻¹ ^ n) • L) :
    (G L).map (p * ·) = G L := by
  have := trans L hU (p * ·) (fun x => of.symm (p.val * of x)) (measurable_const_mul p) (measurable_matrix_mul_left _) (fun g => rfl)
    (δ (e p)) (dn p) h (fun x => by
      rw [show δ (of.symm (p.val * of x)) = δ (e p) * δ x from δ_mul (e p) x, ← mul_assoc, dn_δ, one_mul])
  rw [this, dn_δ, one_smul]

theorem right (L : Measure (Mx n K)) (hU : ∀ᵐ x ∂L, IsUnit (of x)) (p : GL (Fin n) K) (a : ℝ≥0∞)
    (h : L.map (fun x => of.symm (of x * p.val)) = a • L) : (G L).map (· * p) = (dn p * a) • G L :=
  trans L hU (· * p) (fun x => of.symm (of x * p.val)) (measurable_mul_const p) (measurable_matrix_mul_right _) (fun g => rfl)
    a (dn p) h (fun x => by
      rw [show δ (of.symm (of x * p.val)) = δ x * δ (e p) from δ_mul x (e p), mul_left_comm, dn_δ, mul_one])

theorem dn_mul (g h : GL (Fin n) K) : dn (g * h) = dn g * dn h := by
  rw [dn, dn, dn, Units.val_mul, Matrix.det_mul, norm_mul, mul_pow, ENNReal.ofReal_mul (by positivity)]
theorem meas_dn : Measurable (dn : GL (Fin n) K → ℝ≥0∞) :=
  ENNReal.measurable_ofReal.comp (((cont_det.comp emb.continuous).measurable.norm).pow_const n)

theorem back (L M : Measure (Mx n K)) [SFinite L] [SFinite (G L)] (ν : Measure (GL (Fin n) K)) [SFinite ν]
    (hL : ∀ᵐ x ∂L, IsUnit (of x)) (hM : ∀ᵐ x ∂M, IsUnit (of x)) (hν : ∀ᵐ κ ∂ν, ‖κ.val.det‖ = 1) (c : ℝ≥0∞)
    (H : ((G L).prod ν).map (fun x => x.1 * x.2) = c • G M) :
    (L.prod ν).map (fun x => of.symm (of x.1 * x.2.val)) = c • M := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have hf : Measurable fun g : GL (Fin n) K => dn g * F (e g) := meas_dn.mul (hF.comp me.measurable)
  have hΦ : Measurable fun x : Mx n K × GL (Fin n) K => of.symm (of x.1 * x.2.val) :=
    (show Continuous fun x : Mx n K × GL (Fin n) K => (of.symm (of x.1 * x.2.val) : Mx n K) from
      Continuous.matrix_mul continuous_fst (Units.continuous_val.comp continuous_snd)).measurable
  have h1 := congrArg (fun μ => ∫⁻ g, dn g * F (e g) ∂μ) H
  beta_reduce at h1
  have hmul : Measurable fun x : GL (Fin n) K × GL (Fin n) K => x.1 * x.2 := by fun_prop
  rw [lintegral_map hf hmul, lintegral_smul_measure, lint M hM _ hf, lintegral_prod (fun z : GL (Fin n) K × GL (Fin n) K => dn (z.1 * z.2) * F (e (z.1 * z.2))) (hf.comp hmul).aemeasurable,
    lint L hL (fun g => ∫⁻ κ, dn (g * κ) * F (e (g * κ)) ∂ν) (hf.comp hmul).lintegral_prod_right'] at h1
  rw [lintegral_map hF hΦ, lintegral_smul_measure, lintegral_prod (fun z : Mx n K × GL (Fin n) K => F (of.symm (of z.1 * z.2.val))) (hF.comp hΦ).aemeasurable]
  have hR : ∫⁻ x, δ x * (dn (r x) * F (e (r x))) ∂M = ∫⁻ x, F x ∂M := by
    refine lintegral_congr_ae (hM.mono fun x hx => ?_)
    beta_reduce
    rw [e_r hx, ← mul_assoc, mul_comm (δ x)]
    conv_lhs => rw [← e_r hx]
    rw [r_e, dn_δ, one_mul, e_r hx]
  rw [hR] at h1
  rw [← h1]
  refine lintegral_congr_ae (hL.mono fun x hx => ?_)
  beta_reduce
  rw [← lintegral_const_mul _ (by exact hf.comp (measurable_const_mul (r x)))]
  refine lintegral_congr_ae (hν.mono fun κ hκ => ?_)
  beta_reduce
  have h2 : e (r x * κ) = of.symm (of x * κ.val) := by
    conv_rhs => rw [← e_r hx]
    rfl
  have h3 : dn κ = 1 := by rw [dn, hκ, one_pow, ENNReal.ofReal_one]
  have h4 : δ x * dn (r x) = 1 := by
    conv_lhs => rw [← e_r hx]
    rw [r_e, mul_comm, dn_δ]
  rw [h2, dn_mul, h3, mul_one, ← mul_assoc, h4, one_mul]

theorem main : St_lin → IntegrationFormulaCompactFactor → MatrixIwasawaMeasureFormula := by
  intro hlin hpk K _ _ _ _ μ Kp Ts hLc n ν P lam _ hNu hlam hUP hae hP
  obtain ⟨hunit, -, hleft, hright⟩ := (hlin K μ Kp Ts hLc).2 n n
  have := hLc.haar
  have s1 : SigmaFinite μ := inferInstance
  have s2 : Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin n => μ) := inferInstance
  have hH : (muM μ n n).IsAddHaarMeasure :=
    inferInstanceAs (Measure.IsAddHaarMeasure (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin n => μ))
  have hlU : ∀ᵐ x ∂lam, IsUnit (of x) := hae.mono fun x ⟨p, _, hp⟩ => hp ▸ p.isUnit
  have := fin lam
  have := fin (muM μ n n)
  have := hNu.prob
  have hPJ : ∀ g : GL (Fin n) K, ∃ p ∈ P, ∃ κ ∈ Kp n, g = p * κ := by
    intro g
    have h : ∀ a b, ‖g.val a b‖ + ‖g.inv a b‖ ≤ ∑ a, ∑ b, (‖g.val a b‖ + ‖g.inv a b‖) := fun a b =>
      (Finset.single_le_sum (f := fun b => ‖g.val a b‖ + ‖g.inv a b‖) (fun _ _ => by positivity)
        (Finset.mem_univ b)).trans (Finset.single_le_sum (f := fun a => ∑ b, (‖g.val a b‖ + ‖g.inv a b‖))
          (fun _ _ => by positivity) (Finset.mem_univ a))
    obtain ⟨y, t, κ, hy, hκ, hg, -⟩ := hLc.iw n g _ (fun a b =>
      ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (h a b), (le_add_of_nonneg_left (norm_nonneg _)).trans (h a b)⟩)
    exact ⟨y * dg t, hUP y t hy, κ, hκ, hg⟩
  have hm0 : muM μ n n ≠ 0 := NeZero.ne _
  obtain ⟨c, hc, H⟩ := hpk (GL (Fin n) K) (G (muM μ n n)) (G lam) ν P (Kp n) (hLc.cpt n).1 (ne0 _ hunit hm0)
    (ne0 _ hlU hlam) hPJ (aeP _ P hae) hNu.ae
    (fun κ hκ => ⟨(hNu.inv κ hκ).1, (hNu.inv κ hκ).2, by
      rw [right _ hunit κ _ (hright κ)]
      exact (congrArg (· • G (muM μ n n)) (dn_δ κ)).trans (one_smul _ _)⟩)
    (fun p hp => ⟨left _ hunit p (hleft p), left _ hlU p (hP p hp).1, by
      obtain ⟨c, c0, ct, hc⟩ := (hP p hp).2
      exact ⟨dn p * c, mul_ne_zero (dn_ne p).1 c0, ENNReal.mul_ne_top (dn_ne p).2 ct, right _ hlU p c hc⟩⟩)
  exact ⟨c, hc, back lam (muM μ n n) ν hlU hunit (hNu.ae.mono fun κ hκ => ((hLc.cpt n).2 κ hκ).2.1) _ H⟩

end GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration
