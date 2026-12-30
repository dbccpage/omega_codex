import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.TorusIntegralFormula
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerShellIntegral.LeftInvariance
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShellUnfolding.ShellIntegral
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.WhittakerShellTorusReduction
variable {x : LF} {m : ℕ}
open ArtinGaloisProofs.UnipotentIntegralSwap (pt comb iter_comb tsum_comb comb_smul shell_weight_pos wt_eq pt_meas pt_zero pt_le)

theorem good_gam (D : Ms x) (W : x.G (m + 1) → ℂ) (f : x.K → ℂ) (mm : ℕ) (Φ : Fn x (m + 1)) (s : ℂ)
    (a : Fin (m + 1) → ℤ) (hC : Ctx D W f mm Φ) {t : x.K} (ht : t ≠ 0) {φ : ℂ → ℝ≥0∞} (hφ : Measurable φ)
    (hφ0 : φ 0 = 0) : Good mm (Gam D W Φ s a t φ) where
  meas := gam_meas D hC.2.1 hC.2.2.2 s a ht hφ
  left := gam_left D hC.2.1 hC.2.2.1 hC.2.2.2 s a ht hφ
  right := gam_right D hC.2.1 hC.2.2.2 s a ht φ
  supp := gam_supp D hC.2.1 s a ht hφ0
  sing := gam_sing D W Φ s a t hφ0

theorem pt_smul (j : Fin 4) {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : pt j ((c : ℂ) * z) = ENNReal.ofReal c * pt j z := by
  fin_cases j
  · show ENNReal.ofReal ((c : ℂ) * z).re = ENNReal.ofReal c * ENNReal.ofReal z.re
    rw [Complex.re_ofReal_mul, ENNReal.ofReal_mul hc]
  · show ENNReal.ofReal (-((c : ℂ) * z).re) = ENNReal.ofReal c * ENNReal.ofReal (-z.re)
    rw [Complex.re_ofReal_mul, ← mul_neg, ENNReal.ofReal_mul hc]
  · show ENNReal.ofReal ((c : ℂ) * z).im = ENNReal.ofReal c * ENNReal.ofReal z.im
    rw [Complex.im_ofReal_mul, ENNReal.ofReal_mul hc]
  · show ENNReal.ofReal (-((c : ℂ) * z).im) = ENNReal.ofReal c * ENNReal.ofReal (-z.im)
    rw [Complex.im_ofReal_mul, ← mul_neg, ENNReal.ofReal_mul hc]

theorem enorm_smul' {c : ℝ} (hc : 0 ≤ c) (z : ℂ) : ‖(c : ℂ) * z‖ₑ = ENNReal.ofReal c * ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc, ENNReal.ofReal_mul hc]

theorem one_mem_ballSupported_Sset (mm : ℕ) : (1 : RamanujanSelberg.KO x.v (m + 1)) ∈ ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet (n := m + 1) mm := by
  have h1 : unip (0 : UnipotentIndex (m + 1) → x.K) = 1 := by
    ext i j; simp [unip, Matrix.one_apply]
  have h2 : dg (n := m + 1) (1 : x.K) = 1 := by simp [dg]
  refine ⟨0, 1, 1, fun a b => ?_, ?_⟩
  · simp only [sub_self, Matrix.zero_apply, norm_zero]; exact (zpow_pos (SymplecticTransfer.residueCard_pos₃ x.v) _).le
  · rw [h1, h2]; simp

theorem main (D : Ms x) (W : x.G (m + 1) → ℂ) (f : x.K → ℂ) (mm : ℕ)
    (Φ : Fn x (m + 1)) (s : ℂ) (a : Fin (m + 1) → ℤ) (hC : Ctx D W f mm Φ) (t : x.K) (ht : t ≠ 0) :
    RtE D W Φ s a t = ‖cc D (m + 1) mm‖ₑ * QtE D W Φ s a t ∧
    (RtE D W Φ s a t ≠ ∞ → ShellUnipotentIntegral D W Φ s a t = cc D (m + 1) mm * ShellQuotientIntegral D W Φ s a t) := by
  obtain ⟨hn, hΦ, hW, hK⟩ := hC
  have hm : 0 < mm := hΦ.1
  have hn1 : 1 ≤ m + 1 := by omega
  have := D.haarK (m + 1)
  have := D.haarK 1
  have := D.haar
  have hfin1 : IsFiniteMeasure (D.dk (m + 1)) := ⟨isCompact_univ.measure_lt_top⟩
  set Cc : ℝ≥0∞ := ENNReal.ofReal ((D.dk (m + 1) (ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet mm)).toReal / vU D) with hCc
  have hS0 : D.dk (m + 1) (ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet mm) ≠ 0 :=
    (ArtinGaloisProofs.ElementaryZetaIntegral.isOpen_Sset mm).measure_ne_zero (D.dk (m + 1)) ⟨1, one_mem_ballSupported_Sset mm⟩
  have hSfin : D.dk (m + 1) (ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet mm) ≠ ∞ := measure_ne_top _ _
  have hvU : 0 < vU D := ENNReal.toReal_pos (dx_unit_sphere_ne_zero D) (dx_unit_sphere_ne_top D)
  have hCr : 0 < (D.dk (m + 1) (ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet mm)).toReal / vU D := div_pos (ENNReal.toReal_pos hS0 hSfin) hvU
  have hCc0 : Cc ≠ 0 := (ENNReal.ofReal_pos.2 hCr).ne'
  have hb : (D.dk 1 Set.univ).toReal ≠ 0 := by
    have hfin : D.dk 1 Set.univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne
    have hpos : D.dk 1 Set.univ ≠ 0 := (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'
    exact ENNReal.toReal_ne_zero.2 ⟨hpos, hfin⟩
  have hcc : cc D (m + 1) mm = (((D.dk (m + 1) (ArtinGaloisProofs.ElementaryZetaIntegral.UnipotentDiagonalCongruenceSet mm)).toReal / vU D : ℝ) : ℂ) := by
    unfold cc; rw [ArtinGaloisProofs.ElementaryZetaIntegral.cst_eq, ← Complex.ofReal_mul]
    congr 1; field_simp
  have hccE : ‖cc D (m + 1) mm‖ₑ = Cc := by
    rw [hcc, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hCr.le]
  have hccC : cc D (m + 1) mm = ((Cc.toReal : ℝ) : ℂ) := by
    rw [hcc, hCc, ENNReal.toReal_ofReal hCr.le]
  have hcm : ∀ φ : ℂ → ℝ≥0∞, Measurable φ → φ 0 = 0 →
      iwasawaLintegral D (Gam D W Φ s a t φ) = Cc * ∫⁻ τ, ENNReal.ofReal (‖τ‖ ^ (-((m + 1 : ℕ) : ℤ))) *
        Gam D W Φ s a t φ (dg τ) ∂D.dx :=
    fun φ hφ hφ0 => intL_eq_of_good D hm hn1 (good_gam D W f mm Φ s a ⟨hn, hΦ, hW, hK⟩ ht hφ hφ0)
  have hE : RtE D W Φ s a t = ‖cc D (m + 1) mm‖ₑ * QtE D W Φ s a t := by
    rw [hccE]; exact hcm (fun z => ‖z‖ₑ) measurable_enorm enorm_zero
  refine ⟨hE, fun hfinE => ?_⟩
  have hQfin : QtE D W Φ s a t ≠ ∞ := by
    intro h; apply hfinE; rw [hE, h, hccE, ENNReal.mul_top hCc0]
  have hcK : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) => (p.1.1.val : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
    (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp (continuous_subtype_val.comp continuous_fst)
  have hmeas := ArtinGaloisProofs.UnipotentIntegralSwap.measurable_Ft D hΦ hK s a ht
  have hmR : ∀ b : Fin (m + 1) → ℤ, Measurable (Function.uncurry fun (k : RamanujanSelberg.KO x.v (m + 1)) (r : Fin (m + 1 - 1) → x.K) =>
      ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))) := by
    intro b
    have h1 : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) => (uR (n := m + 1) p.2 : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) := by
      have := (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)).comp
        ((ArtinGaloisProofs.z6swap.uRg_cont (x := x) (m := m)).comp (continuous_snd (X := RamanujanSelberg.KO x.v (m + 1)) (Y := Fin m → x.K)))
      exact this.congr (fun p => ArtinGaloisProofs.z6swap.uRg_val p.2)
    have hc : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        ((C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * (pw D b * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) :=
      (continuous_const.matrix_mul h1).matrix_mul (continuous_const.matrix_mul hcK)
    have hg : Continuous (fun p : RamanujanSelberg.KO x.v (m + 1) × (Fin (m + 1 - 1) → x.K) =>
        fun i j => ((C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * (pw D b * p.1.1.val) : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K) i j) :=
      continuous_pi fun i => continuous_pi fun j => hc.matrix_elem i j
    exact hmeas.comp hg.measurable
  set IB : Fin 4 → (Fin (m + 1) → ℤ) → ℝ≥0∞ := fun j b => ∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K,
    pt j (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))) ∂Measure.pi (fun _ => D.dx)
      ∂D.dk (m + 1) with hIB
  set QA : Fin 4 → ℝ≥0∞ := fun j => ∫⁻ τ, ENNReal.ofReal (‖τ‖ ^ (-((m + 1 : ℕ) : ℤ))) *
    ∫⁻ r : Fin (m + 1 - 1) → x.K, pt j (ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * dg τ))
      ∂Measure.pi (fun _ => D.dx) ∂D.dx with hQA
  have hfinB : ∀ b : Fin (m + 1) → ℤ, (∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K,
      ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * (pw D b * k.1.val))‖ₑ ∂Measure.pi (fun _ => D.dx)
        ∂D.dk (m + 1)) ≠ ∞ := by
    intro b h
    have h1 := ENNReal.ne_top_of_tsum_ne_top hfinE b
    apply h1
    show ENNReal.ofReal (wtR x b) * (∫⁻ k, ∫⁻ r : Fin (m + 1 - 1) → x.K, ‖ShellFunction D W Φ s a t ((C0 t)⁻¹ *
        uR (n := m + 1) r * (pw D b * k.1.val))‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dk (m + 1)) = ∞
    rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (shell_weight_pos b)).ne']
  have hj : ∀ j, ∑' b, ENNReal.ofReal (wtR x b) * IB j b = Cc * QA j := fun j =>
    hcm (pt j) (pt_meas j) (pt_zero j)
  have hQAfin : ∀ j, QA j ≠ ∞ := fun j => ne_top_of_le_ne_top hQfin
    (lintegral_mono fun τ => mul_le_mul' le_rfl (lintegral_mono fun r => pt_le j _))
  have hTfin : ∀ j, ∑' b, ENNReal.ofReal (wtR x b) * IB j b ≠ ∞ := fun j => by
    rw [hj j]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hQAfin j)
  have e1 : ∀ j b, wtR x b * (IB j b).toReal = (ENNReal.ofReal (wtR x b) * IB j b).toReal := fun j b => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (shell_weight_pos b).le]
  have hsum : ∀ j, Summable (fun b => wtR x b * (IB j b).toReal) := fun j => by
    simp_rw [e1 j]; exact ENNReal.summable_toReal (hTfin j)
  have hRt : ShellUnipotentIntegral D W Φ s a t = ∑' b, wt x b * comb (fun j => (IB j b).toReal) := by
    unfold ShellUnipotentIntegral; congr 1; funext b; rw [iter_comb _ (hmR b) (hfinB b)]
  have hcn : ∀ τ : x.K, 0 ≤ ‖τ‖ ^ (-((m + 1 : ℕ) : ℤ)) := fun τ => zpow_nonneg (norm_nonneg τ) _
  have hmQ : Measurable (Function.uncurry fun (τ : x.K) (r : Fin (m + 1 - 1) → x.K) =>
      (((‖τ‖ ^ (-((m + 1 : ℕ) : ℤ)) : ℝ) : ℂ) * ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * dg τ))) := by
    have hn' : Measurable (fun τ : x.K => ‖τ‖ ^ (-((m + 1 : ℕ) : ℤ))) := by
      have e : (fun τ : x.K => ‖τ‖ ^ (-((m + 1 : ℕ) : ℤ))) = fun τ => (‖τ‖ ^ (m + 1))⁻¹ := by
        funext τ; rw [_root_.zpow_neg, zpow_natCast]
      rw [e]; exact (measurable_norm.pow_const _).inv
    have hdgc : Continuous (fun τ : x.K => (dg τ : Matrix (Fin (m + 1)) (Fin (m + 1)) x.K)) := by
      refine continuous_pi fun i => continuous_pi fun j => ?_
      simp only [dg, diagonal_apply]
      by_cases h1 : i = j
      · by_cases h2 : i.val = 0
        · simp only [if_pos h1, if_pos h2]; exact continuous_id
        · simp only [if_pos h1, if_neg h2]; exact continuous_const
      · simp only [if_neg h1]; exact continuous_const
    have hF := measurable_ft_of_continuous D hΦ hK s a ht
      (fun p : x.K × (Fin m → x.K) => (C0 (n := m + 1) t)⁻¹ * uR (n := m + 1) p.2 * dg p.1)
      ((continuous_const.matrix_mul (continuous_uR.comp continuous_snd)).matrix_mul (hdgc.comp continuous_fst))
    exact (Complex.measurable_ofReal.comp (hn'.comp measurable_fst)).mul hF
  have hfQ' : (∫⁻ τ, ∫⁻ r : Fin (m + 1 - 1) → x.K, ‖(((‖τ‖ ^ (-((m + 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
      ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * dg τ))‖ₑ ∂Measure.pi (fun _ => D.dx) ∂D.dx) =
      QtE D W Φ s a t := by
    simp only [enorm_smul' (hcn _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  have hQA' : ∀ j, (∫⁻ τ, ∫⁻ r : Fin (m + 1 - 1) → x.K, pt j ((((‖τ‖ ^ (-((m + 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
      ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * dg τ))) ∂Measure.pi (fun _ => D.dx) ∂D.dx) = QA j := by
    intro j
    simp only [pt_smul j (hcn _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rfl
  have hQt : ShellQuotientIntegral D W Φ s a t = comb (fun j => (QA j).toReal) := by
    have e0 : ShellQuotientIntegral D W Φ s a t = ∫ τ, ∫ r : Fin (m + 1 - 1) → x.K, (((‖τ‖ ^ (-((m + 1 : ℕ) : ℤ)) : ℝ) : ℂ) *
        ShellFunction D W Φ s a t ((C0 t)⁻¹ * uR (n := m + 1) r * dg τ)) ∂Measure.pi (fun _ => D.dx) ∂D.dx := by
      unfold ShellQuotientIntegral; congr 1; funext τ; exact (integral_const_mul _ _).symm
    rw [e0, iter_comb _ hmQ (hfQ' ▸ hQfin)]
    congr 1; funext j; rw [hQA' j]
  rw [hRt, hQt, hccC]
  simp_rw [wt_eq, comb_smul]
  rw [tsum_comb _ hsum]
  congr 1; funext j
  simp_rw [e1 j]
  rw [← ENNReal.tsum_toReal_eq (fun b => ENNReal.ne_top_of_tsum_ne_top (hTfin j) b), hj j, ENNReal.toReal_mul]

end ArtinGaloisProofs.WhittakerShellTorusReduction

theorem ArtinGalois.ShellFunctionIntegrals.swappedFunctionIntegral_holds : ArtinGalois.ShellFunctionIntegrals.SwappedFunctionIntegral := by
  unfold ArtinGalois.ShellFunctionIntegrals.SwappedFunctionIntegral
  intro _ _ x n D W f mm Φ s a hC t ht
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hC.1; omega⟩
  exact ArtinGaloisProofs.WhittakerShellTorusReduction.main D W f mm Φ s a hC t ht
