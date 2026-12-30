import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.SupportBound
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

variable {k : ℕ}

def ShellIntegrandInCoordinates₂ (D : Ms x) (W : x.G (k + 2) → ℂ) (Φ : Fn x (k + 2)) (s : ℂ) (a : Fin (k + 2) → ℤ)
    (kk : RamanujanSelberg.KO x.v (k + 2)) (t : x.K) (v : Fin (k + 1) → x.K) : ℂ :=
  W (UniformizerPowerGL D a * kk.1) * ((‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ : ℂ) ^ (((k + 2 : ℕ) : ℂ) - (s + (((k + 2 : ℕ) : ℂ) - 1) / 2)) *
    (D.ψ (v (Fin.last k)) : ℂ)) * Φ (cm (Fin.cons t v : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * kk.1).val)

theorem Ft_uL_eq_of_left_equivariant {D : Ms x} {W : x.G (k + 2) → ℂ} {Φ : Fn x (k + 2)} (s : ℂ) (a : Fin (k + 2) → ℤ)
    (hW : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g) (kk : RamanujanSelberg.KO x.v (k + 2)) (t : x.K) (v : Fin (k + 1) → x.K) :
    ArtinGalois.ShellFunctionIntegrals.ShellFunction D W Φ s a t (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val)) = ShellIntegrandInCoordinates₂ D W Φ s a kk t v := by
  have hM : uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val) = (unipotentGL₂ (vL v) * (UniformizerPowerGL D a * kk.1)).val := by
    rw [uL_eq_shellCoordinates, Units.val_mul, val_unipotentGL, Units.val_mul, val_Pg_eq_pw]
  have hS : InSh D a (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val)) :=
    ⟨vL v, kk.1, kk.2, by rw [uL_eq_shellCoordinates, ← mul_assoc]; rfl⟩
  have hd : ‖(uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val)).det‖ = ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ := by
    rw [uL_eq_shellCoordinates, det_mul, det_unip, one_mul, det_mul, norm_mul, norm_det_integralGL, mul_one]
  have hP : ArtinGalois.ShellFunctionIntegrals.C0 (n := k + 2) t * (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val)) =
      cm (Fin.cons t v : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * kk.1).val := by
    rw [← mul_assoc, companionMatrix_unipotentCoordinates, Units.val_mul, val_Pg_eq_pw]
  have hev : ev W (uL (n := k + 2) v * (ArtinGalois.ShellFunctionIntegrals.pw D a * kk.1.val)) = (D.ψ (v (Fin.last k)) : ℂ) * W (UniformizerPowerGL D a * kk.1) := by
    rw [hM, ArtinGaloisProofs.GodementJacquetCases.ev_val, hW, unipotentCharacter_vL]
  unfold ArtinGalois.ShellFunctionIntegrals.ShellFunction ShellIntegrandInCoordinates₂
  rw [if_pos hS, hev, hd, hP]
  ring

theorem exists_integrand_bound_and_support {D : Ms x} {W : x.G (k + 2) → ℂ} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 2)} (s : ℂ)
    (a : Fin (k + 2) → ℤ) (hE : IsElementaryFunction D f m Φ) (hK : ∀ g j : x.G (k + 2), InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) :
    ∃ K₀ R : ℝ, 0 ≤ K₀ ∧ ∀ kk t v, t ≠ 0 → ‖ShellIntegrandInCoordinates₂ D W Φ s a kk t v‖ ≤ K₀ ∧
      (ShellIntegrandInCoordinates₂ D W Φ s a kk t v ≠ 0 → ‖t‖ ≤ R ∧ ∀ i, ‖v i‖ ≤ R) := by
  have hWc : Continuous fun kk : RamanujanSelberg.KO x.v (k + 2) => W (UniformizerPowerGL D a * kk.1) :=
    (W_cont W hK).comp (continuous_const.mul continuous_subtype_val)
  obtain ⟨BW, hBW⟩ := (isCompact_univ (X := RamanujanSelberg.KO x.v (k + 2))).exists_bound_of_continuousOn hWc.continuousOn
  obtain ⟨C, hC⟩ := hE.2.1.continuous.bounded_above_of_compact_support hE.2.2.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hBW0 : 0 ≤ BW := (norm_nonneg _).trans (hBW 1 trivial)
  set E : ℂ := (‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ : ℂ) ^ (((k + 2 : ℕ) : ℂ) - (s + (((k + 2 : ℕ) : ℂ) - 1) / 2)) with hEdef
  obtain ⟨R, hR⟩ := c_bound_u (k := k + 1) hE (∑ i, ‖(D.ϖ ^ a i).val‖) ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖
    (norm_pos_iff.2 (det_pw_ne_zero D a))
  refine ⟨BW * ‖E‖ * C, R, by positivity, fun kk t v ht => ?_⟩
  have hent : ∀ i l, ‖(UniformizerPowerGL D a * kk.1).val i l‖ ≤ ∑ i, ‖(D.ϖ ^ a i).val‖ := by
    intro i l
    rw [Units.val_mul, val_Pg_eq_pw, ArtinGalois.ShellFunctionIntegrals.pw, Matrix.diagonal_mul, norm_mul]
    calc ‖(D.ϖ ^ a i).val‖ * ‖kk.1.val i l‖ ≤ ‖(D.ϖ ^ a i).val‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_entry_integralGL_le_one kk i l) (norm_nonneg _)
      _ = ‖(D.ϖ ^ a i).val‖ := mul_one _
      _ ≤ _ := Finset.single_le_sum (f := fun i => ‖(D.ϖ ^ a i).val‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hdet : ‖(UniformizerPowerGL D a * kk.1).val.det‖ = ‖(ArtinGalois.ShellFunctionIntegrals.pw D a).det‖ := by
    rw [Units.val_mul, det_mul, norm_mul, norm_det_integralGL, mul_one, val_Pg_eq_pw]
  have hc0 : (Fin.cons t v : Fin (k + 2) → x.K) 0 ≠ 0 := by simpa using ht
  have hdc : (cm (Fin.cons t v : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * kk.1).val).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [ArtinGaloisProofs.z6int2.cm_det]; exact norm_ne_zero_iff.2 hc0))
      (ArtinGaloisProofs.z6int2.det_ne _)
  refine ⟨?_, fun h0 => ?_⟩
  · unfold ShellIntegrandInCoordinates₂
    rw [← hEdef, norm_mul, norm_mul, norm_mul, Circle.norm_coe, mul_one]
    have h1 := hBW kk trivial
    have h2 := ArtinGaloisProofs.z6int2.phi_bound hE hC hC0 (GeneralLinearGroup.mkOfDetNeZero _ hdc)
    exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) h2 (norm_nonneg _)
      (mul_nonneg hBW0 (norm_nonneg _))
  · have hΦ : Φ (cm (Fin.cons t v : Fin (k + 2) → x.K) * (UniformizerPowerGL D a * kk.1).val) ≠ 0 := by
      unfold ShellIntegrandInCoordinates₂ at h0; exact right_ne_zero_of_mul h0
    have := hR (UniformizerPowerGL D a * kk.1) hent hdet _ hc0 hΦ
    exact ⟨by simpa using this 0, fun i => by simpa using this i.succ⟩

end ArtinGaloisProofs.ShellIntegralContinuity
