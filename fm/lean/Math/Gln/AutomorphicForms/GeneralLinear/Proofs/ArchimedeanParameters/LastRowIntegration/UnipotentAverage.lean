import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.HaarMeasure

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology NNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem det_uni (g : GL (Fin n) 𝕜) (h : Uni g) : g.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun i _ => by rw [h i i le_rfl, if_pos rfl]
  · intro a b hab
    have hab' : b < a := hab
    rw [h a b hab'.le, if_neg hab'.ne']

def D (t : Fin n → 𝕜) : GL (Fin n) 𝕜 := gm (of.symm (diagonal t))
def wn (n : ℕ) (t : Fin n → 𝕜) : ℝ := ∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)
theorem wn_nonneg (t : Fin n → 𝕜) : 0 ≤ wn n t := Finset.prod_nonneg fun i _ => Real.rpow_nonneg (zero_le_modulus _) _

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) [μ.IsAddHaarMeasure]

def UnipotentLIntegral (H : GL (Fin n) 𝕜 → ℝ≥0∞) (g : GL (Fin n) 𝕜) : ℝ≥0∞ := ∫⁻ u, H (nN u * g) ∂(Measure.pi fun _ => μ)
def AA (ν : Measure (GL (Fin n) 𝕜)) (f : GL (Fin n) 𝕜 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ o, ∫⁻ t, f (D t * o) * ENNReal.ofReal (wn n t) ∂(Measure.pi fun _ => μ) ∂ν
def BB (ν : Measure (GL (Fin m) 𝕜)) (f : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, ∫⁻ o, ∫⁻ t, f (up m.le_succ (D t * o) * eta y) * ENNReal.ofReal ((md (D t * o).val.det)⁻¹ * wn m t * (md (y (Fin.last m)))⁻¹)
    ∂(Measure.pi fun _ => μ) ∂ν ∂(Measure.pi fun _ => μ)

theorem T0 (ν : Measure (GL (Fin n) 𝕜)) (c : ℝ) (H : GL (Fin n) 𝕜 → ℝ≥0∞)
    (hinf : ENNReal.ofReal c * ∫⁻ x, H x ∂mG μ n = ∫⁻ o, ∫⁻ t, ∫⁻ u,
      H (nN u * gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin n, md (t i) ^ (2 * (i.val : ℝ) - n)) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) ∂ν) :
    AA μ ν (UnipotentLIntegral μ H) = ENNReal.ofReal c * ∫⁻ x, H x ∂mG μ n := by
  rw [hinf, AA]
  refine lintegral_congr fun o => lintegral_congr fun t => ?_
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, UnipotentLIntegral]
  simp only [mul_assoc, D, wn]

theorem T2 (hpos : ∀ x : 𝕜, x ≠ 0 → 0 < md x)
    (h1 : ∀ u : StrictUpperIndexPair₂ m → 𝕜, Uni (nN u) ∧ cN (nN u) = u) (h2 : ∀ u : StrictUpperIndexPair₂ (m + 1) → 𝕜, Uni (nN u) ∧ cN (nN u) = u)
    (hNc : Continuous (nN : _ → GL (Fin (m + 1)) 𝕜)) (ν : Measure (GL (Fin m) 𝕜)) (c : ℝ)
    (hinf : ∀ F : GL (Fin m) 𝕜 → ℝ≥0∞, Measurable F → ENNReal.ofReal c * ∫⁻ x, F x ∂mG μ m = ∫⁻ o, ∫⁻ t, ∫⁻ u,
      F (nN u * gm (of.symm (diagonal t)) * o) * ENNReal.ofReal (∏ i : Fin m, md (t i) ^ (2 * (i.val : ℝ) - m)) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) ∂ν)
    (hg : ∀ F : GL (Fin m) 𝕜 → ℝ≥0∞, Measurable F → ∫⁻ x, F x ∂mG μ m = ∫⁻ x, F (gm x) * ENNReal.ofReal ((md (of x).det)⁻¹ ^ m) ∂muM μ m m)
    (hc : Continuous (md : 𝕜 → ℝ)) (hU : ∀ᵐ x ∂muM μ m m, IsUnit (of x))
    (H : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞) (hH : Measurable H) : BB μ ν (UnipotentLIntegral μ H) = ENNReal.ofReal c * LastRowIteratedIntegral μ H := by
  rw [BB, LastRowIteratedIntegral, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.ae_eval_ne (fun _ => μ) (Fin.last m) 0] with y hy
  set K : GL (Fin m) 𝕜 → ℝ≥0∞ := fun a => ∫⁻ b, H (gm (Q y (AppendLastColumn₂ (of.symm a.val) b))) ∂(Measure.pi fun _ => μ) with hKd
  have hK : Measurable K := by
    have : Measurable fun p : GL (Fin m) 𝕜 × (Fin m → 𝕜) => H (gm (Q y (AppendLastColumn₂ (of.symm p.1.val) p.2))) :=
      hH.comp (gm_meas.comp ((meas_Q y).comp (measurable_appendLastColumn.comp ((GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.me.measurable.comp measurable_fst).prodMk measurable_snd))))
    exact this.lintegral_prod_right'
  have hS : ∀ a : GL (Fin m) 𝕜, UnipotentLIntegral μ H (up m.le_succ a * eta y) = ∫⁻ u, K (nN u * a) ∂(Measure.pi fun _ => μ) := by
    intro a
    rw [UnipotentLIntegral, lint_N μ (fun v => H (nN v * (up m.le_succ a * eta y))) (hH.comp (hNc.measurable.mul_const _))]
    refine lintegral_congr fun u => lintegral_congr fun b => ?_
    congr 1
    refine (gm_eq _ ?_).symm
    rw [Q_eq, Units.val_mul (nN u) a, ← nN_glue h1 h2 u b a]
    simp only [Units.val_mul, eta_val hy, mul_assoc]
  set F : GL (Fin m) 𝕜 → ℝ≥0∞ := fun a => K a * ENNReal.ofReal ((md a.val.det)⁻¹) with hFd
  have hF : Measurable F := hK.mul (ENNReal.measurable_ofReal.comp
    ((hc.comp (GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.cont_det.comp GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.emb.continuous)).measurable.inv))
  have e1 : ∫⁻ o, ∫⁻ t, UnipotentLIntegral μ H (up m.le_succ (D t * o) * eta y) * ENNReal.ofReal ((md (D t * o).val.det)⁻¹ * wn m t * (md (y (Fin.last m)))⁻¹)
      ∂(Measure.pi fun _ => μ) ∂ν = ENNReal.ofReal (md (y (Fin.last m)))⁻¹ * (ENNReal.ofReal c * ∫⁻ x, F x ∂mG μ m) := by
    rw [hinf F hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun o => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun t => ?_
    have hd : ∀ u : StrictUpperIndexPair₂ m → 𝕜, F (nN u * gm (of.symm (diagonal t)) * o) = K (nN u * (D t * o)) * ENNReal.ofReal ((md (D t * o).val.det)⁻¹) := by
      intro u
      rw [hFd]; beta_reduce
      rw [mul_assoc, Units.val_mul (nN u), Matrix.det_mul, det_uni _ (h1 u).1, one_mul]; rfl
    simp only [hd]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hS,
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 (zero_le_modulus _)) (wn_nonneg _)), ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_modulus _))]
    simp only [wn]
    ring
  rw [e1, hg F hF, mul_left_comm]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae ?_
  filter_upwards [hU] with x hx
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, hFd, hKd]; beta_reduce
  rw [gm_val hx, ENNReal.ofReal_mul (inv_nonneg.2 (zero_le_modulus _)), pow_succ, ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 (zero_le_modulus _)) _)]
  simp only [Equiv.symm_apply_apply]
  ring
end GeneralLinearForms.Proofs₂.LastRowIntegrationFormula
