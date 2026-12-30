import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.RightEquivariance
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.AveragingOverUnits
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.UnipotentIntegralEq
variable {x : LF} {n : ℕ}

def PhaseAdjustedWhittaker (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  (‖W g‖ : ℂ) * (starRingEnd ℂ (CompanionCharacterIntegral D Φ g.val)) / (‖CompanionCharacterIntegral D Φ g.val‖ : ℂ)

theorem Wp_mul (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (g : x.G n) :
    PhaseAdjustedWhittaker D Φ W g * CompanionCharacterIntegral D Φ g.val = ((‖W g‖ * ‖CompanionCharacterIntegral D Φ g.val‖ : ℝ) : ℂ) := by
  unfold PhaseAdjustedWhittaker
  by_cases h : CompanionCharacterIntegral D Φ g.val = 0
  · simp [h]
  · have hn : (‖CompanionCharacterIntegral D Φ g.val‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h
    rw [div_mul_eq_mul_div, mul_assoc, Complex.conj_mul', div_eq_iff hn]
    push_cast; ring

theorem norm_Wp_le (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (g : x.G n) : ‖PhaseAdjustedWhittaker D Φ W g‖ ≤ ‖W g‖ := by
  unfold PhaseAdjustedWhittaker
  by_cases h : CompanionCharacterIntegral D Φ g.val = 0
  · simp [h]
  · rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm,
      mul_div_assoc, div_self (norm_ne_zero_iff.2 h), mul_one]

theorem psi_conj (u : Circle) : starRingEnd ℂ ((u : ℂ))⁻¹ = (u : ℂ) := by
  rw [map_inv₀, ← Circle.coe_inv_eq_conj, ← Circle.coe_inv, inv_inv]

theorem Wp_equiv {D : Ms x} {Φ : Fn x n} {W : x.G n → ℂ}
    (hI : ∀ v (M : Matrix (Fin n) (Fin n) x.K), M.det ≠ 0 → CompanionCharacterIntegral D Φ (unip v * M) = (psiN D v)⁻¹ * CompanionCharacterIntegral D Φ M)
    (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) (v : UnipotentIndex n → x.K) (g : x.G n) :
    PhaseAdjustedWhittaker D Φ W (unipotentGL₂ v * g) = psiN D v * PhaseAdjustedWhittaker D Φ W g := by
  unfold PhaseAdjustedWhittaker
  have e1 : (unipotentGL₂ v * g).val = unip v * g.val := by rw [Units.val_mul, val_unipotentGL]
  have hpn : ‖psiN D v‖ = 1 := by unfold psiN; exact Circle.norm_coe _
  have hpn' : ‖(psiN D v)⁻¹‖ = 1 := by rw [norm_inv, hpn, inv_one]
  have hc : starRingEnd ℂ (psiN D v)⁻¹ = psiN D v := by unfold psiN; exact psi_conj _
  rw [e1, hI v g.val (ArtinGaloisProofs.z6int2.det_ne g), hW, norm_mul, norm_mul, map_mul, hpn, hpn', one_mul, one_mul, hc]
  ring

theorem Wp_right {D : Ms x} {Φ : Fn x n} {W : x.G n → ℂ} {m : ℕ}
    (hI : ∀ (M : Matrix (Fin n) (Fin n) x.K) (j : x.G n), M.det ≠ 0 → InPrincipalCongruenceSubgroup m j.val → CompanionCharacterIntegral D Φ (M * j.val) = CompanionCharacterIntegral D Φ M)
    (hWr : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (g j : x.G n) (hj : InPrincipalCongruenceSubgroup m j.val) :
    PhaseAdjustedWhittaker D Φ W (g * j) = PhaseAdjustedWhittaker D Φ W g := by
  unfold PhaseAdjustedWhittaker
  rw [Units.val_mul, hI g.val j (ArtinGaloisProofs.z6int2.det_ne g) hj, hWr g j hj]

theorem ev_Wp_le (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (M : Matrix (Fin n) (Fin n) x.K) :
    ‖ev (PhaseAdjustedWhittaker D Φ W) M‖ ≤ ‖ev W M‖ := by
  unfold ev
  split_ifs
  · exact norm_Wp_le D Φ W _
  · simp

def TorusPowerMulCompact (D : Ms x) (a : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) : Matrix (Fin n) (Fin n) x.K :=
  diagonal (fun i => (D.ϖ ^ a i).val) * k.1.val

theorem Mk_det (D : Ms x) (a : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) : (TorusPowerMulCompact D a k).det ≠ 0 := by
  unfold TorusPowerMulCompact
  rw [det_mul, det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _) (ArtinGaloisProofs.z6int2.det_ne k.1)

def PositiveShellIntegrand (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (t : ℝ) (a : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) : ℝ :=
  ‖ev W (TorusPowerMulCompact D a k)‖ * ‖(TorusPowerMulCompact D a k).det‖ ^ ((n : ℝ) - t) * ‖CompanionCharacterIntegral D Φ (TorusPowerMulCompact D a k)‖

theorem whittakerIntegrand_Gk_nonneg (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (t : ℝ) (a : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    0 ≤ PositiveShellIntegrand D Φ W t a k := by
  unfold PositiveShellIntegrand; positivity

theorem integrand_eq_positiveShellIntegrand (D : Ms x) (Φ : Fn x n) (W : x.G n → ℂ) (t : ℝ) (s : ℂ) (hs : s + ((n : ℂ) - 1) / 2 = (t : ℂ))
    (a : Fin n → ℤ) (k : RamanujanSelberg.KO x.v n) :
    ev (fun g : x.G n => PhaseAdjustedWhittaker D Φ W g * (‖(g⁻¹).val.det‖ : ℂ) ^ (s + ((n : ℂ) - 1) / 2) *
      ((‖g.val.det‖ : ℂ) ^ (n : ℂ) * CompanionCharacterIntegral D Φ g.val)) (TorusPowerMulCompact D a k) = ((PositiveShellIntegrand D Φ W t a k : ℝ) : ℂ) := by
  unfold ev
  rw [dif_pos (Mk_det D a k)]
  beta_reduce
  set g := GeneralLinearGroup.mkOfDetNeZero (TorusPowerMulCompact D a k) (Mk_det D a k) with hgdef
  have hg : g.val = TorusPowerMulCompact D a k := rfl
  have hd : 0 < ‖g.val.det‖ := norm_pos_iff.2 (ArtinGaloisProofs.z6int2.det_ne g)
  have hinv : ‖(g⁻¹).val.det‖ = ‖g.val.det‖⁻¹ := by
    have h1 : (g⁻¹).val.det * g.val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    exact eq_inv_of_mul_eq_one_left h2
  have e : ∀ (w A B i : ℂ), w * A * (B * i) = (w * i) * (A * B) := by intros; ring
  rw [hs, hinv, e, Wp_mul, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (inv_nonneg.2 (norm_nonneg _)), ← Complex.ofReal_cpow (norm_nonneg _),
    ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  unfold PositiveShellIntegrand
  rw [← hg, ArtinGaloisProofs.GodementJacquetCases.ev_val, Real.inv_rpow (norm_nonneg _), Real.rpow_sub hd]
  field_simp

end ArtinGaloisProofs.UnipotentIntegralEq
