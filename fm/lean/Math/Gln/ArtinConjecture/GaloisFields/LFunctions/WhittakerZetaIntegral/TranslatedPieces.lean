import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.UnipotentEquivariance
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

theorem piece_trans (hSw : Swap) (hUnf : HaarMeasureIwasawaFormula) (hn : 2 ≤ n) (D : Ms x) (Q : x.G n → ℂ) (hQc : Continuous Q)
    (hQN : ∀ v g, Q (unipotentGL₂ v * g) = Q g) (hfin : iwasawaLintegral D (fun M => ‖ev Q M‖ₑ) ≠ ∞) (κ : ℂ) (h : x.G n) :
    iwasawaIntegral₂ D (fun g => κ * Q (g * h⁻¹)) = κ * iwasawaIntegral₂ D Q ∧
      iwasawaLintegral D (fun M => ‖ev (fun g => κ * Q (g * h⁻¹)) M‖ₑ) ≠ ∞ ∧ Continuous (fun g => κ * Q (g * h⁻¹)) := by
  obtain ⟨e1, e2⟩ := quotientIntegral_mul_right₂ hSw hUnf hn D Q hQc hQN hfin h⁻¹
  refine ⟨by rw [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.intN_const_mul₅, e1], ?_, continuous_const.mul (hQc.comp (continuous_id.mul continuous_const))⟩
  rw [lowerIntegral_const_mul]
  exact ENNReal.mul_ne_top enorm_ne_top e2

theorem q1_N {D : Ms x} {σ : Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n}
    (hEl : IsElementaryFunction D f m Φ) (s : ℂ) (v : UnipotentIndex n → x.K) (g : x.G n) :
    W (unipotentGL₂ v * g) * (‖(unipotentGL₂ v * g).val.det‖ : ℂ) ^ s * Φ (unipotentGL₂ v * g).val =
      W g * (‖g.val.det‖ : ℂ) ^ s * Φ g.val := by
  rw [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.whittaker_unipG_mul hW, ArtinGaloisProofs.WhittakerGodementJacquetUnfold.det_unipG_mul, eln hEl]
  field_simp [ArtinGaloisProofs.ElementaryZetaIntegral.psiN_ne_zero D v]

theorem q2_N (D : Ms x) (hn : 2 ≤ n) {σ : Irr x n} {W : x.G n → ℂ} (hW : W ∈ σ.Wh D.ψ) {f : x.K → ℂ} {m : ℕ}
    {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) (s : ℂ) (v : UnipotentIndex n → x.K) (g : x.G n) :
    W (unipotentGL₂ v * g) * (‖((unipotentGL₂ v * g)⁻¹).val.det‖ : ℂ) ^ s *
        ((‖(unipotentGL₂ v * g).val.det‖ : ℂ) ^ (n : ℂ) * CharacterTwistedIntegral₂ D Φ (unipotentGL₂ v * g)) =
      W g * (‖(g⁻¹).val.det‖ : ℂ) ^ s * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * CharacterTwistedIntegral₂ D Φ g) := by
  rw [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.whittaker_unipG_mul hW, ArtinGaloisProofs.WhittakerGodementJacquetUnfold.det_unipG_mul, ArtinGaloisProofs.WhittakerGodementJacquetUnfold.det_unipG_mul_inv, Hc_unip D hn hEl]
  field_simp [ArtinGaloisProofs.ElementaryZetaIntegral.psiN_ne_zero D v]

theorem q1_cont {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) {D : Ms x}
    {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) (s : ℂ) :
    Continuous (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ s * Φ g.val) :=
  ((ArtinGaloisProofs.WhittakerGodementJacquetUnfold.continuous_of_mem_whittaker₂ hW).mul (ArtinGaloisProofs.WhittakerGodementJacquetUnfold.continuous_norm_det_cpow s)).mul (phi_cont hEl)

theorem q2_cont (hn : 1 ≤ n) {σ : Irr x n} {ψ : AddChar x.K Circle} {W : x.G n → ℂ} (hW : W ∈ σ.Wh ψ) {D : Ms x}
    {f : x.K → ℂ} {m : ℕ} {Φ : Fn x n} (hEl : IsElementaryFunction D f m Φ) (s : ℂ) :
    Continuous (fun g : x.G n => W g * (‖(g⁻¹).val.det‖ : ℂ) ^ s * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * CharacterTwistedIntegral₂ D Φ g)) :=
  ((ArtinGaloisProofs.WhittakerGodementJacquetUnfold.continuous_of_mem_whittaker₂ hW).mul ((ArtinGaloisProofs.WhittakerGodementJacquetUnfold.continuous_norm_det_cpow s).comp continuous_inv)).mul
    ((ArtinGaloisProofs.WhittakerGodementJacquetUnfold.continuous_norm_det_cpow (n : ℂ)).mul (Hc_cont D hn hEl))

theorem lowerIntegral_mono (D : Ms x) {F G : Matrix (Fin n) (Fin n) x.K → ℝ≥0∞} (h : ∀ M, F M ≤ G M) :
    iwasawaLintegral D F ≤ iwasawaLintegral D G :=
  ENNReal.tsum_le_tsum fun a => by gcongr with k; exact h _

theorem q2_fin (D : Ms x) (W : x.G n → ℂ) (Φ : Fn x n) (s : ℂ)
    (hfin : iwasawaLintegral D (fun M : Matrix (Fin n) (Fin n) x.K => ‖ev W M‖ₑ *
      ENNReal.ofReal (‖M.det‖ ^ ((n : ℝ) - (s + ((n : ℂ) - 1) / 2).re)) *
        ‖∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx‖ₑ) ≠ ∞) :
    iwasawaLintegral D (fun M => ‖ev (fun g => W g * (‖(g⁻¹).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
      ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * CharacterTwistedIntegral₂ D Φ g)) M‖ₑ) ≠ ∞ := by
  refine ne_top_of_le_ne_top hfin (lowerIntegral_mono D fun M => ?_)
  by_cases hM : M.det ≠ 0
  · set γ : x.G n := mkG M hM
    have hv : γ.val = M := rfl
    have e1 : ∀ F : x.G n → ℂ, ev F M = F γ := fun F => by rw [← hv]; exact ev_val_eq_apply F γ
    rw [e1, e1]
    have hdpos : 0 < ‖M.det‖ := norm_pos_iff.2 hM
    have hdi : ‖(γ⁻¹).val.det‖ = ‖M.det‖⁻¹ := by
      rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, hv, Ring.inverse_eq_inv', norm_inv]
    have hH : CharacterTwistedIntegral₂ D Φ γ = ∫ c, psiL D c * Φ (cm c * M) ∂Measure.pi fun _ => D.dx := rfl
    rw [hH, hv]
    simp only [enorm_mul]
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      Complex.norm_cpow_eq_rpow_re_of_pos (by rw [hdi]; positivity),
      Complex.norm_cpow_eq_rpow_re_of_pos hdpos, hdi]
    have e2 : (‖M.det‖⁻¹) ^ (s + ((n : ℂ) - 1) / 2).re * ‖M.det‖ ^ ((n : ℂ)).re =
        ‖M.det‖ ^ ((n : ℝ) - (s + ((n : ℂ) - 1) / 2).re) := by
      rw [Real.inv_rpow hdpos.le, ← Real.rpow_neg hdpos.le, Complex.natCast_re, ← Real.rpow_add hdpos]
      ring_nf
    rw [← e2, ENNReal.ofReal_mul (Real.rpow_nonneg (inv_nonneg.2 hdpos.le) _)]
    apply le_of_eq
    ring
  · have h0 : ∀ F : x.G n → ℂ, ev F M = 0 := fun F => by unfold ev; rw [dif_neg hM]
    rw [h0, h0]; simp

theorem cexp_form {d : ℝ} (hd : 0 < d) (z : ℂ) : (d : ℂ) ^ z = Complex.exp (Real.log d * z) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hd.ne'), Complex.ofReal_log hd.le]

theorem norm_t_inv (D : Ms x) (e : ℤ) : ‖((D.ϖ ^ e : x.Kˣ) : x.K)‖⁻¹ = (x.q : ℝ) ^ e := by
  rw [norm_uniformizer_zpow, _root_.zpow_neg, inv_inv]

theorem t_inv (D : Ms x) (e : ℤ) : (((D.ϖ ^ e : x.Kˣ) : x.K))⁻¹ = ((D.ϖ ^ (-e) : x.Kˣ) : x.K) := by
  rw [_root_.zpow_neg, Units.val_inv_eq_inv_val]

theorem zetaIntegral_zero_const_mul_translate (D : Ms x) (Vf : x.G n → ℂ) (C : ℂ) (e : ℤ) (s : ℂ) :
    RankinSelbergIntegralLowerRank D 0 (fun g => C * ev Vf (g.val * dg (n := n) ((D.ϖ ^ e : x.Kˣ) : x.K))) (fun _ : x.G 1 => 1) s =
      C * (((x.q : ℝ) ^ e : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) * RankinSelbergIntegralLowerRank D 0 Vf (fun _ : x.G 1 => 1) s := by
  rw [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.psiJ_const_mul, zetaIntegral_mul_diagonal, norm_t_inv]
  simp only [Fintype.card_prod, Fintype.card_fin, zero_mul, pow_zero, Complex.ofReal_one, one_mul, Nat.cast_one]
  ring

theorem zetaIntegral_dual_const_mul_translate (D : Ms x) (Vf : x.G n → ℂ) (C : ℂ) (e : ℤ) (s : ℂ) :
    RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde (fun g => C * ev Vf (g.val * dg (n := n) ((D.ϖ ^ e : x.Kˣ) : x.K)))))
        (fun _ : x.G 1 => 1) s =
      C * ((((x.q : ℝ) ^ (-e)) ^ ((n - 2) * 1) : ℝ) : ℂ) * (((x.q : ℝ) ^ (-e) : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) *
        RankinSelbergIntegralLowerRank D (n - 2) (partialLongWeylTranslate 1 (tilde Vf)) (fun _ : x.G 1 => 1) s := by
  rw [ArtinGaloisProofs.WhittakerGodementJacquetUnfold.wnm_tilde_const_mul, tilde_translate_diagonal Vf (Units.ne_zero _), wnm_one_mul_dg, t_inv, ArtinGaloisProofs.WhittakerGodementJacquetUnfold.psiJ_const_mul, zetaIntegral_mul_diagonal,
    norm_t_inv]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_one]
  ring

end ArtinGaloisProofs.WhittakerZetaUnfolding
