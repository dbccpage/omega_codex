import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.Determinants

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.JacquetIntegralConvergence

variable {i l : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)

abbrev NormalisedBigCellSection (Φ₁ : Mx i ℝ → ℂ) (Φ₂ : Mx l ℝ → ℂ) (ρ : (Fin l → Fin i → ℝ) → ℂ) (M : Mx (i + l) ℝ) : ℂ :=
  BigCellFunction Φ₁ Φ₂ (fun x => mp x ((l : ℂ) / 2)) (fun x => mp x (-(i : ℂ) / 2)) ρ M

lemma smooth (Φ₁ : Mx i ℝ → ℂ) (Φ₂ : Mx l ℝ → ℂ) (ρ : (Fin l → Fin i → ℝ) → ℂ) (hΦ₁ : ContDiffOn ℝ ω' Φ₁ {x | (of x).det ≠ 0})
    (hΦ₂ : ContDiffOn ℝ ω' Φ₂ {x | (of x).det ≠ 0}) (hρ : ContDiff ℝ ω' ρ) (hc : HasCompactSupport ρ) (w : GL (Fin (i + l)) ℝ) :
    SmoothAt (MonoidHom.id _) (fun g : GL (Fin (i + l)) ℝ => NormalisedBigCellSection Φ₁ Φ₂ ρ (g * w).val) := by
  intro g
  refine ⟨fun x => NormalisedBigCellSection Φ₁ Φ₂ ρ (g.val * of x * w.val), ?_, fun h => rfl⟩
  refine ContDiffOn.comp (g := NormalisedBigCellSection Φ₁ Φ₂ ρ) (f := fun x : Mx (i + l) ℝ => ((fun a b => (g.val * of x * w.val) a b) : Mx (i + l) ℝ))
    (theta Φ₁ Φ₂ _ _ ρ hΦ₁ hΦ₂ (contDiffOn_mp_ne_zero _) (contDiffOn_mp_ne_zero _) hρ hc) ?_ ?_
  · refine ContDiff.contDiffOn (contDiff_iff_contDiffAt.mpr fun p => ?_)
    refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
    exact contDiffAt_matrix_mul_apply (fun x : Mx (i + l) ℝ => g.val * of x) (fun _ => w.val) p (contDiffAt_matrix_mul_apply (fun _ : Mx (i + l) ℝ => g.val) (fun x => of x) p (fun _ _ => contDiffAt_const) (fun r s => (ent (i + l) r s).contDiffAt)) (fun _ _ => contDiffAt_const) a b
  · intro x hx
    have hx' : (of x).det ≠ 0 := hx
    show (g.val * of x * w.val).det ≠ 0
    rw [det_mul, det_mul]
    exact mul_ne_zero (mul_ne_zero (real_gl_det_ne_zero g) hx') (real_gl_det_ne_zero w)

lemma eqv (L₁ L₂ : List CharacterEntry) (h1 : L₁.length = i) (φ₁ : GL (Fin i) ℝ → ℂ) (φ₂ : GL (Fin l) ℝ → ℂ) (hφ₁ : φ₁ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := i) L₁) (hφ₂ : φ₂ ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := l) L₂)
    (Φ₁ : Mx i ℝ → ℂ) (Φ₂ : Mx l ℝ → ℂ) (e₁ : ∀ h, φ₁ h = Φ₁ h.val) (e₂ : ∀ h, φ₂ h = Φ₂ h.val) (ρ : (Fin l → Fin i → ℝ) → ℂ) (w : GL (Fin (i + l)) ℝ)
    (y : GL (Fin (i + l)) ℝ) (t : Fin (i + l) → ℝˣ) (g : GL (Fin (i + l)) ℝ) (hy : Uni y) :
    NormalisedBigCellSection Φ₁ Φ₂ ρ (y * dg t * g * w).val = (∏ k : Fin (i + l), ch ((L₁ ++ L₂).getD k 0) (t k) * mp (t k).val ((((i + l : ℕ) : ℂ) - 1) / 2 - k.val)) * NormalisedBigCellSection Φ₁ Φ₂ ρ (g * w).val := by
  obtain ⟨u, y₁, y₂, hy₁, hy₂, rfl⟩ := uni_dec y hy
  have ht : dg t = bl (dg fun a => t (Fin.castAdd l a)) (dg fun b => t (Fin.natAdd i b)) := by
    rw [blockDiag_torusDiag_addCases]; congr 1; funext k; refine Fin.addCases (fun a => ?_) (fun b => ?_) k <;> simp
  set t₁ := fun a => t (Fin.castAdd l a) with ht₁
  set t₂ := fun b => t (Fin.natAdd i b) with ht₂
  set P := (hi u * bl (y₁ * dg t₁) (y₂ * dg t₂)).val with hP
  set M := (g * w).val with hM
  have hPM : (hi u * bl y₁ y₂ * dg t * g * w).val = P * M := by
    rw [ht, mul_assoc (hi u), blockDiag_mul₃, hP, hM, ← Units.val_mul, mul_assoc]
  have hC : bC P = 0 := by rw [hP, Units.val_mul, bC_matrix_mul, hi_C, hi_D, bC_bl_eq_zero]; simp
  have hD : bD P = (y₂ * dg t₂).val := by rw [hP, Units.val_mul, bottomRightBlock_mul, hi_C, hi_D, bD_bl]; simp
  have hA : bA P = (y₁ * dg t₁).val := by rw [hP, Units.val_mul, bA_matrix_mul, hi_A, bA_bl, bC_bl_eq_zero]; simp
  rw [hPM]
  by_cases h0 : (bD M).det = 0
  · have : (bD (P * M)).det = 0 := by rw [bottomRightBlock_mul, hC, Matrix.zero_mul, zero_add, det_mul, h0, mul_zero]
    unfold NormalisedBigCellSection BigCellFunction
    rw [if_pos this, if_pos h0, mul_zero]
  · have hd : (bD P).det ≠ 0 := by rw [hD]; exact real_gl_det_ne_zero _
    obtain ⟨q1, q2, q3⟩ := tr P M hC hd h0
    have hs : (sk M).det ≠ 0 := sk_det M (real_gl_det_ne_zero (g * w)) h0
    have h0' : (bD (P * M)).det ≠ 0 := by rw [q1, det_mul]; exact mul_ne_zero hd h0
    obtain ⟨m₁, hm₁⟩ := lift _ hs
    obtain ⟨m₂, hm₂⟩ := lift _ h0
    unfold NormalisedBigCellSection BigCellFunction
    rw [if_neg h0', if_neg h0, q1, q2, q3, hA, hD, ← hm₁, ← hm₂, ← Units.val_mul, ← Units.val_mul, ← e₁, ← e₂, ← e₁, ← e₂, hφ₁.2 y₁ t₁ m₁ hy₁, hφ₂.2 y₂ t₂ m₂ hy₂,
      Units.val_mul _ m₁, Units.val_mul _ m₂, det_mul, det_mul]
    dsimp only
    rw [mp_mul _ _ (real_gl_det_ne_zero _) (real_gl_det_ne_zero _), mp_mul _ _ (real_gl_det_ne_zero _) (real_gl_det_ne_zero _), det_unipotent_mul_torusDiag y₁ hy₁, det_unipotent_mul_torusDiag y₂ hy₂, prod_character_block_split L₁ L₂ h1 t]
    ring

theorem main : JacquetFunctionals.St_k1 → ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → OpenCellBlockIdentities → ExistsInducedFunctionOnOpenCell := by
  intro _ _ _ n₁ n₂ L₁ L₂ h1 _ φ₁ hφ₁ φ₂ hφ₂ ρ hρ hc
  obtain ⟨Φ₁, hΦ₁, e₁⟩ := hφ₁.1 1
  obtain ⟨Φ₂, hΦ₂, e₂⟩ := hφ₂.1 1
  have e₁' : ∀ h, φ₁ h = Φ₁ h.val := fun h => by simpa using e₁ h
  have e₂' : ∀ h, φ₂ h = Φ₂ h.val := fun h => by simpa using e₂ h
  refine ⟨fun g => NormalisedBigCellSection Φ₁ Φ₂ ρ (g * (blockSwap₃ n₁ n₂)⁻¹).val, ⟨smooth Φ₁ Φ₂ ρ hΦ₁ hΦ₂ hρ hc _, fun y t g hy => ?_⟩, fun m₁ m₂ v => ?_⟩
  · exact eqv L₁ L₂ h1 φ₁ φ₂ hφ₁ hφ₂ Φ₁ Φ₂ e₁' e₂' ρ _ y t g hy
  · obtain ⟨q1, q2, q3⟩ := val_cell m₁ m₂ v
    show NormalisedBigCellSection Φ₁ Φ₂ ρ (bl m₁ m₂ * lo v * blockSwap₃ n₁ n₂ * (blockSwap₃ n₁ n₂)⁻¹).val = _
    rw [mul_inv_cancel_right]
    unfold NormalisedBigCellSection BigCellFunction
    rw [q1, q2, q3, if_neg (real_gl_det_ne_zero m₂), ← e₁', ← e₂']
    rfl

end GeneralLinearForms.Proofs₂.OpenCellBlockCoordinates
