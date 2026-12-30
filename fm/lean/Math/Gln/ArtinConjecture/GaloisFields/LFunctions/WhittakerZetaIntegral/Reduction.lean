import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerZetaIntegral.TranslatedPieces
import Gln.ArtinConjecture.GaloisFields.LFunctions.Rationality.FactorInverse
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal NNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerZetaUnfolding
variable {x : LF} {n : ℕ}

theorem det_ne (g : x.G n) : g.val.det ≠ 0 := by
  rw [← GeneralLinearGroup.val_det_apply]; exact (GeneralLinearGroup.det g).ne_zero

theorem norm_det_inv₄ (g : x.G n) : ‖(g⁻¹).val.det‖ = ‖g.val.det‖⁻¹ := by
  rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', norm_inv]

theorem norm_det_mul_inv (g h : x.G n) : ‖(g * h⁻¹).val.det‖ = ‖g.val.det‖ * ‖h.val.det‖⁻¹ := by
  rw [Units.val_mul, det_mul, norm_mul, norm_det_inv₄]

theorem normDet_cpow_mul_normDet_cpow (g h : x.G n) (s : ℂ) :
    (‖h.val.det‖ : ℂ) ^ s * (‖(g * h⁻¹).val.det‖ : ℂ) ^ s = (‖g.val.det‖ : ℂ) ^ s := by
  rw [← Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), norm_det_mul_inv]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have : ‖h.val.det‖ ≠ 0 := norm_ne_zero_iff.2 (det_ne h)
  field_simp

theorem normDet_cpow_rearrange (g h : x.G n) (s : ℂ) (X Y : ℂ) :
    X * (‖(g⁻¹).val.det‖ : ℂ) ^ s * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * Y) =
      (((‖h.val.det‖ : ℂ) ^ s)⁻¹ * (‖h.val.det‖ : ℂ) ^ (n : ℂ)) *
        (X * (‖((g * h⁻¹)⁻¹).val.det‖ : ℂ) ^ s * ((‖(g * h⁻¹).val.det‖ : ℂ) ^ (n : ℂ) * Y)) := by
  have hd : 0 < ‖h.val.det‖ := norm_pos_iff.2 (det_ne h)
  have hg : 0 < ‖g.val.det‖ := norm_pos_iff.2 (det_ne g)
  have e1 : ‖((g * h⁻¹)⁻¹).val.det‖ = ‖(g⁻¹).val.det‖ * ‖h.val.det‖ := by
    rw [norm_det_inv₄, norm_det_mul_inv, norm_det_inv₄, mul_inv, inv_inv]
  rw [e1, norm_det_mul_inv, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) hd.le,
    Complex.mul_cpow_ofReal_nonneg hg.le (inv_nonneg.2 hd.le), Complex.cpow_natCast, Complex.cpow_natCast,
    Complex.cpow_natCast, Complex.ofReal_inv, inv_pow]
  have h1 : ((‖h.val.det‖ : ℂ) ^ s) ≠ 0 := by rw [cexp_form hd]; exact Complex.exp_ne_zero _
  have h2 : ((‖h.val.det‖ : ℂ) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd.ne')
  field_simp

theorem cpow_add_half_mul_eq {d : ℝ} (hd : 0 < d) (cst P s : ℂ) :
    (d : ℂ) ^ (s + ((n : ℂ) - 1) / 2) * (cst * P) =
      cst * (d : ℂ) ^ ((n : ℂ) - 1) * ((d : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) * P := by
  rw [cexp_form hd, cexp_form hd, cexp_form hd]
  have : Complex.exp (Real.log d * (s + ((n : ℂ) - 1) / 2)) =
      Complex.exp (Real.log d * ((n : ℂ) - 1)) * Complex.exp (Real.log d * (s - ((n : ℂ) - 1) / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [this]; ring

theorem inv_cpow_mul_eq (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (cst P s : ℂ) :
    (((d : ℂ) ^ (s + ((n : ℂ) - 1) / 2))⁻¹ * (d : ℂ) ^ (n : ℂ)) * (cst * P) =
      cst * (d : ℂ) ^ ((n : ℂ) - 1) * (((d⁻¹) ^ ((n - 2) * 1) : ℝ) : ℂ) *
        ((d⁻¹ : ℝ) : ℂ) ^ (s - ((n : ℂ) - 1) / 2) * P := by
  have hdi : 0 < d⁻¹ := inv_pos.2 hd
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, cexp_form hd, cexp_form hd, cexp_form hd, cexp_form hdi,
    cexp_form hdi, Real.log_inv, ← Complex.exp_neg]
  have : Complex.exp (-(Real.log d * (s + ((n : ℂ) - 1) / 2))) * Complex.exp (Real.log d * (n : ℂ)) =
      Complex.exp (Real.log d * ((n : ℂ) - 1)) * Complex.exp (((-Real.log d : ℝ) : ℂ) * (((n - 2) * 1 : ℕ) : ℂ)) *
        Complex.exp (((-Real.log d : ℝ) : ℂ) * (s - ((n : ℂ) - 1) / 2)) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [Nat.mul_one, Nat.cast_sub hn]
    push_cast
    ring
  rw [this]; ring

theorem core_of (hI2 : CompanionIntegrable) (hE1 : ElementaryZetaIdentity) (hCv2 : DualZetaAbsoluteConvergence) (hUnf : HaarMeasureIwasawaFormula) (hHsF : HsF) (hDec : Dec) (hSw : Swap)
    (hE2 : ElementaryDualZetaIdentity) : Core := by
  intro hG hC x n σ D W φ hn hgen hW hφ
  have hn1 : 1 ≤ n := by omega
  obtain ⟨A, m₀, hdec⟩ := hDec x n D φ hn hφ
  obtain ⟨m₁, -, hlev⟩ := level hW A
  obtain ⟨r, a, k, f, Φ, hEl, hsum⟩ := hdec (max m₀ m₁) (le_max_left _ _)
  set m := max m₀ m₁ with hm
  set h : Fin r → x.G n := fun i => a i * (k i).1 with hh
  set Wi : Fin r → x.G n → ℂ := fun i g => W (g * h i) with hWi_def
  have hWi : ∀ i, Wi i ∈ σ.Wh D.ψ := fun i => whittaker_right_translate_mem hW (h i)
  have hWlev : ∀ i, ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → Wi i (g * j) = Wi i g := fun i g j hj =>
    hlev m (le_max_right _ _) (a i) (hEl i).1 (k i).1 (k i).2 g j hj
  have hEli : ∀ i, IsElementaryFunction D (f i) m (Φ i) := fun i => (hEl i).2
  have E1 := fun i => hE1 hG x n σ D (Wi i) (f i) m (Φ i) hn hgen (hWi i) (hEli i) (hWlev i)
  have E2 := fun i => hE2 hG hC hUnf hSw x n σ D (Wi i) (f i) m (Φ i) hn hgen (hWi i) (hEli i) (hWlev i)
  choose e he using fun i => ArtinGaloisProofs.a5_x3.norm_zpow x (h i).val.det (det_ne (h i))
  set d : Fin r → ℝ := fun i => ‖(h i).val.det‖ with hd_def
  have hd : ∀ i, 0 < d i := fun i => norm_pos_iff.2 (det_ne (h i))
  have hsum' : ∀ g : x.G n, PsiUnipotentIntegral D φ g.val = ∑ i, Φ i (g * (h i)⁻¹).val := hsum
  set V : Fin r → x.G n → ℂ := fun i g => (cst D n m * ((d i : ℂ) ^ ((n : ℂ) - 1))) *
    ev (ArtinGalois.LocalZetaUnfolding.FourierSmoothedWhittaker D (f i) (Wi i)) (g.val * dg (n := n) ((D.ϖ ^ e i : x.Kˣ) : x.K)) with hV
  refine ⟨r, V, fun i => ?_, ?_, ?_⟩
  · have e1 : (fun g : x.G n => ev (ArtinGalois.LocalZetaUnfolding.FourierSmoothedWhittaker D (f i) (Wi i)) (g.val * dg (n := n) ((D.ϖ ^ e i : x.Kˣ) : x.K))) =
        fun g => ArtinGalois.LocalZetaUnfolding.FourierSmoothedWhittaker D (f i) (Wi i) (g * ArtinGaloisProofs.GodementJacquetBox.dgG n (D.ϖ ^ e i)) := by
      funext g; rw [← ev_val_eq_apply (ArtinGalois.LocalZetaUnfolding.FourierSmoothedWhittaker D (f i) (Wi i)), Units.val_mul, ArtinGaloisProofs.ElementaryZetaIntegral.firstDiagonalGL_val_eq]
    have := ArtinGaloisProofs.WhittakerGodementJacquetUnfold.const_mul_mem_whittaker₂ (cst D n m * ((d i : ℂ) ^ ((n : ℂ) - 1)))
      (whittaker_right_translate_mem (E1 i).1 (ArtinGaloisProofs.GodementJacquetBox.dgG n (D.ϖ ^ e i)))
    have e2 : V i = fun g => (cst D n m * ((d i : ℂ) ^ ((n : ℂ) - 1))) *
        ArtinGalois.LocalZetaUnfolding.FourierSmoothedWhittaker D (f i) (Wi i) (g * ArtinGaloisProofs.GodementJacquetBox.dgG n (D.ϖ ^ e i)) := funext fun g => by
      simp only [hV]; rw [congrFun e1 g]
    rw [e2]; exact this
  · choose c1 hc1 using fun i => (E1 i).2
    choose c2 hc2 using fun i => exists_lintegral_zetaIntegrand_ne_top hG hn (hWi i) (hEli i)
    refine ⟨∑ i, (|c1 i| + |c2 i|), fun s hs => ?_⟩
    have hbound : ∀ i, |c1 i| + |c2 i| ≤ ∑ i, (|c1 i| + |c2 i|) := fun i =>
      Finset.single_le_sum (f := fun i => |c1 i| + |c2 i|) (fun j _ => by positivity) (Finset.mem_univ i)
    have hs1 : ∀ i, c1 i < s.re := fun i => by
      have := hbound i; have := abs_nonneg (c2 i); have := le_abs_self (c1 i); linarith
    have hs2 : ∀ i, c2 i < s.re := fun i => by
      have := hbound i; have := abs_nonneg (c1 i); have := le_abs_self (c2 i); linarith
    set s' : ℂ := s + ((n : ℂ) - 1) / 2 with hs'
    set Q : Fin r → x.G n → ℂ := fun i g => Wi i g * (‖g.val.det‖ : ℂ) ^ s' * Φ i g.val with hQ
    have hQc : ∀ i, Continuous (Q i) := fun i => q1_cont (hWi i) (hEli i) s'
    have hQN : ∀ i v g, Q i (unipotentGL₂ v * g) = Q i g := fun i v g => q1_N (hWi i) (hEli i) s' v g
    have hQf : ∀ i, iwasawaLintegral D (fun M => ‖ev (Q i) M‖ₑ) ≠ ∞ := fun i => hc2 i s (hs2 i)
    have PT := fun i => piece_trans hSw hUnf hn D (Q i) (hQc i) (hQN i) (hQf i) ((d i : ℂ) ^ s') (h i)
    have e1 : (fun g : x.G n => W g * (‖g.val.det‖ : ℂ) ^ s' * PsiUnipotentIntegral D φ g.val) =
        fun g => ∑ i, (d i : ℂ) ^ s' * Q i (g * (h i)⁻¹) := by
      funext g
      rw [hsum', Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hQ, hWi_def, inv_mul_cancel_right]
      rw [← normDet_cpow_mul_normDet_cpow g (h i) s']
      ring
    show iwasawaIntegral₂ D (fun g => W g * (‖g.val.det‖ : ℂ) ^ s' * PsiUnipotentIntegral D φ g.val) = _
    rw [e1, quotientIntegral_sum D Finset.univ _ (fun i => (PT i).2.2) (fun i => (PT i).2.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(PT i).1]
    have hS : iwasawaIntegral₂ D (Q i) = WhittakerZetaIntegral D (Wi i) (Φ i) s := rfl
    have hde : ((x.q : ℝ) ^ e i) = d i := (he i).symm
    rw [hS, hc1 i s (hs1 i), hV, zetaIntegral_zero_const_mul_translate, hde]
    beta_reduce
    exact cpow_add_half_mul_eq (hd i) _ _ s
  · choose c3 hc3 using fun i => E2 i
    choose c4 hc4 using fun i => hCv2 x n σ D (Wi i) (f i) m (Φ i) hn hgen (hWi i) (hEli i) (hWlev i)
    refine ⟨∑ i, (|c3 i| + |c4 i|), fun s hs => ?_⟩
    have hbound : ∀ i, |c3 i| + |c4 i| ≤ ∑ i, (|c3 i| + |c4 i|) := fun i =>
      Finset.single_le_sum (f := fun i => |c3 i| + |c4 i|) (fun j _ => by positivity) (Finset.mem_univ i)
    have hs3 : ∀ i, c3 i < s.re := fun i => by
      have := hbound i; have := abs_nonneg (c4 i); have := le_abs_self (c3 i); linarith
    set s' : ℂ := s + ((n : ℂ) - 1) / 2 with hs'
    have hre : s'.re = s.re + ((n : ℝ) - 1) / 2 := by simp [hs']
    have hs4 : ∀ i, c4 i < s'.re := fun i => by
      have := hbound i; have := abs_nonneg (c3 i); have := le_abs_self (c4 i)
      have : (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      rw [hre]; linarith
    set Q : Fin r → x.G n → ℂ := fun i g => Wi i g * (‖(g⁻¹).val.det‖ : ℂ) ^ s' *
      ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * CharacterTwistedIntegral₂ D (Φ i) g) with hQ
    have hQc : ∀ i, Continuous (Q i) := fun i => q2_cont hn1 (hWi i) (hEli i) s'
    have hQN : ∀ i v g, Q i (unipotentGL₂ v * g) = Q i g := fun i v g => q2_N D hn (hWi i) (hEli i) s' v g
    have hQf : ∀ i, iwasawaLintegral D (fun M => ‖ev (Q i) M‖ₑ) ≠ ∞ := fun i => q2_fin D (Wi i) (Φ i) s (hc4 i _ (hs4 i))
    have PT := fun i => piece_trans hSw hUnf hn D (Q i) (hQc i) (hQN i) (hQf i)
      (((d i : ℂ) ^ s')⁻¹ * (d i : ℂ) ^ (n : ℂ)) (h i)
    have e1 : (fun g : x.G n => W g * (‖(g⁻¹).val.det‖ : ℂ) ^ s' * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * HessenbergTraceIntegral D φ g.val)) =
        fun g => ∑ i, (((d i : ℂ) ^ s')⁻¹ * (d i : ℂ) ^ (n : ℂ)) * Q i (g * (h i)⁻¹) := by
      funext g
      rw [hs_dec D hn hHsF hI2 hφ f Φ h hEli hsum' g, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hQ, hWi_def, inv_mul_cancel_right]
      exact normDet_cpow_rearrange g (h i) s' (W g) (CharacterTwistedIntegral₂ D (Φ i) (g * (h i)⁻¹))
    show iwasawaIntegral₂ D (fun g => W g * (‖(g⁻¹).val.det‖ : ℂ) ^ s' * ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * HessenbergTraceIntegral D φ g.val)) = _
    rw [e1, quotientIntegral_sum D Finset.univ _ (fun i => (PT i).2.2) (fun i => (PT i).2.1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(PT i).1]
    have hS : iwasawaIntegral₂ D (Q i) = DualWhittakerZetaIntegral D (Wi i) (Φ i) s := rfl
    have hde : ((x.q : ℝ) ^ (-e i)) = (d i)⁻¹ := by rw [_root_.zpow_neg, ← he i]
    rw [hS, hc3 i s (hs3 i), hV, zetaIntegral_dual_const_mul_translate, hde]
    beta_reduce
    exact inv_cpow_mul_eq hn (hd i) _ _ s

end ArtinGaloisProofs.WhittakerZetaUnfolding
