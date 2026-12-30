import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.SuperdiagonalLastRow

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

def CoefficientKernel₂ (x₁ : CharacterEntry) (ρ : (Fin m → 𝕜) → ℂ) (M : Mx (m + 1) 𝕜) : ℂ :=
  Kf x₁ (ak M) * md (ak M) * mp (ak M) ((m : ℂ) / 2) * mp (LowerLeftBlock₅ M).det (-1 / 2) * ρ (xk M)

def GG (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) : GL (Fin (m + 1)) 𝕜 := (sg (m + 1))⁻¹ * uc x * η

def cf (x₁ : CharacterEntry) (ρ : (Fin m → 𝕜) → ℂ) (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) : ℂ :=
  if (LowerLeftBlock₅ (GG x η).val).det ≠ 0 then CoefficientKernel₂ x₁ ρ (GG x η).val else 0

lemma det_generalLinearGroup_succ_ne_zero (g : GL (Fin (m + 1)) 𝕜) : (of (g.val : Mx (m + 1) 𝕜)).det ≠ 0 := det_val_ne_zero₂ g

lemma transform_eq_coefficientKernel_mul (x₁ : CharacterEntry) (φ : GL (Fin m) 𝕜 → ℂ) (ρ : (Fin m → 𝕜) → ℂ) (g : GL (Fin (m + 1)) 𝕜) :
    LastColumnCellFunction x₁ φ ρ g = if (LowerLeftBlock₅ g.val).det ≠ 0 then CoefficientKernel₂ x₁ ρ g.val * φ (lowerLeftBlock₆ g) else 0 := by
  unfold LastColumnCellFunction
  by_cases h : (LowerLeftBlock₅ g.val).det ≠ 0
  · have ha : ak g.val ≠ 0 := ak_ne_zero_of_det_ne_zero _ (det_generalLinearGroup_succ_ne_zero g) h
    have hc : InLastColumnCell g ∧ cap g ≠ 0 := ⟨(cel_iff_det_Bk_ne_zero g).2 h, by rw [cap_eq g h]; exact ha⟩
    rw [dif_pos hc, if_pos h]
    have hm : ((md (ak g.val) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (modulus_unit_pos ha).ne'
    have e := additiveKernel_eq_character_div_modulus x₁ (Units.mk0 _ hc.2)
    simp only [Units.val_mk0] at e
    have e' : ch x₁ (Units.mk0 _ hc.2) = Kf x₁ (ak g.val) * md (ak g.val) := by
      rw [← cap_eq g h, e]; rw [← cap_eq g h] at hm; field_simp
    unfold CoefficientKernel₂
    rw [e', cap_eq g h, cellLeviPart_val g h, cellUnipotentCoordinate_eq g h]
    ring
  · have hc : ¬ (InLastColumnCell g ∧ cap g ≠ 0) := fun hc => h ((cel_iff_det_Bk_ne_zero g).1 hc.1)
    rw [dif_neg hc, if_neg h]

lemma mp_mul {u v : 𝕜} (hu : u ≠ 0) (hv : v ≠ 0) (s : ℂ) : mp (u * v) s = mp u s * mp v s := by
  unfold mp
  rw [modulus_mul₁₀, Real.log_mul (modulus_unit_pos hu).ne' (modulus_unit_pos hv).ne', ← exp_add]
  congr 1; push_cast; ring

lemma mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by
  unfold mp; rw [add_mul, exp_add]

lemma mp_0 (t : 𝕜) : mp t 0 = 1 := by simp [mp]

lemma mp_1 {t : 𝕜} (h : t ≠ 0) : mp t 1 = ((md t : ℝ) : ℂ) := by
  unfold mp; rw [one_mul, ← Complex.ofReal_exp, Real.exp_log (modulus_unit_pos h)]

lemma cmu_dlo_mul (k : GL (Fin m) 𝕜) (g : GL (Fin (m + 1)) 𝕜) (h : (LowerLeftBlock₅ g.val).det ≠ 0) : lowerLeftBlock₆ (dlo k * g) = k * lowerLeftBlock₆ g := by
  apply Units.ext
  rw [cellLeviPart_val _ ((det_dlo k g).2 h), Bk_dlo_mul, Units.val_mul, cellLeviPart_val g h]

lemma eval (x₁ : CharacterEntry) (φ : GL (Fin m) 𝕜 → ℂ) (ρ : (Fin m → 𝕜) → ℂ) (k h : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (η : GL (Fin (m + 1)) 𝕜) :
    LastColumnCellFunction x₁ φ ρ (dlo (k * h) * GG x η) * mp k.val.det (1 / 2) = cf x₁ ρ x η * mp h.val.det (-1 / 2) * φ (k * (h * lowerLeftBlock₆ (GG x η))) := by
  rw [transform_eq_coefficientKernel_mul]
  unfold cf
  by_cases hd : (LowerLeftBlock₅ (GG x η).val).det ≠ 0
  · rw [if_pos hd, if_pos ((det_dlo _ _).2 hd), cmu_dlo_mul _ _ hd, mul_assoc k]
    unfold CoefficientKernel₂
    rw [ak_dlo_mul, xk_dlo_mul, Bk_dlo_mul, Matrix.det_mul, Units.val_mul, Matrix.det_mul, mp_mul (mul_ne_zero (det_val_ne_zero₂ k) (det_val_ne_zero₂ h)) hd,
      mp_mul (det_val_ne_zero₂ k) (det_val_ne_zero₂ h)]
    have e : mp k.val.det (-1 / 2) * mp k.val.det (1 / 2) = 1 := by
      rw [← mp_add, show (-1 / 2 + 1 / 2 : ℂ) = 0 by ring, mp_0]
    linear_combination (Kf x₁ (ak (GG x η).val) * md (ak (GG x η).val) * mp (ak (GG x η).val) ((m : ℂ) / 2) * mp h.val.det (-1 / 2) *
      mp (LowerLeftBlock₅ (GG x η).val).det (-1 / 2) * ρ (xk (GG x η).val) * φ (k * (h * lowerLeftBlock₆ (GG x η)))) * e
  · rw [if_neg hd, if_neg (fun h' => hd ((det_dlo _ _).1 h'))]
    simp

lemma mp_cont {t : 𝕜} (h : t ≠ 0) (s : ℂ) : ContinuousAt (fun t : 𝕜 => mp t s) t := by
  unfold mp
  have h1 : ContinuousAt (fun t : 𝕜 => Real.log (md t)) t := (continuous_modulus₇.continuousAt).log (modulus_unit_pos h).ne'
  exact (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h1)).cexp

lemma Th_cont (x₁ : CharacterEntry) (ρ : (Fin m → 𝕜) → ℂ) (hρ : Continuous ρ) (M : Mx (m + 1) 𝕜) (hM : (of M).det ≠ 0) (h : (LowerLeftBlock₅ M).det ≠ 0) :
    ContinuousAt (CoefficientKernel₂ x₁ ρ) M := by
  have ha := ak_ne_zero_of_det_ne_zero M hM h
  have c1 : ContinuousAt (fun q : Mx (m + 1) 𝕜 => ak q) M := (contDiffAt_ak_of_det_ne_zero M h).continuousAt
  have c2 : ContinuousAt (fun q : Mx (m + 1) 𝕜 => xk q) M := continuousAt_pi.2 fun b => (contDiffAt_xk_of_det_ne_zero M h b).continuousAt
  have c3 : ContinuousAt (fun q : Mx (m + 1) 𝕜 => (LowerLeftBlock₅ q).det) M := continuous_det_lowerLeftBlock.continuousAt
  unfold CoefficientKernel₂
  refine ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_) ?_) ?_
  · exact ContinuousAt.comp (f := fun q : Mx (m + 1) 𝕜 => ak q) (Kf_diff x₁ ha).continuousAt c1
  · exact Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.comp (f := fun q : Mx (m + 1) 𝕜 => ak q) continuous_modulus₇.continuousAt c1)
  · exact ContinuousAt.comp (f := fun q : Mx (m + 1) 𝕜 => ak q) (mp_cont ha _) c1
  · exact ContinuousAt.comp (f := fun q : Mx (m + 1) 𝕜 => (LowerLeftBlock₅ q).det) (mp_cont h _) c3
  · exact ContinuousAt.comp (f := fun q : Mx (m + 1) 𝕜 => xk q) hρ.continuousAt c2

lemma continuous_GG_val : Continuous (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((GG p.1 p.2).val : Mx (m + 1) 𝕜)) := by
  have h1 : Continuous (fun x : Fin m → 𝕜 => ((uc x).val : MM 𝕜 m)) := by
    simp only [columnUnipotent_val_eq_one_add_lastColumnMatrix]
    refine continuous_const.add (continuous_pi fun a => continuous_pi fun b => ?_)
    simp only [LastColumnMatrix₂, Matrix.of_apply]
    split_ifs
    · induction a using Fin.lastCases with
      | last => simpa using continuous_const
      | cast i => simpa using continuous_apply i
    · exact continuous_const
  have h2 : Continuous (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((sg (m + 1) : GL (Fin (m + 1)) 𝕜)⁻¹.val * (uc p.1).val * p.2.val : MM 𝕜 m)) :=
    (continuous_const.mul (h1.comp continuous_fst)).mul (Units.continuous_val.comp continuous_snd)
  exact h2

lemma continuousAt_cf_of_det_ne_zero (x₁ : CharacterEntry) (ρ : (Fin m → 𝕜) → ℂ) (hρ : Continuous ρ) (p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜) (h : (LowerLeftBlock₅ (GG p.1 p.2).val).det ≠ 0) :
    ContinuousAt (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => cf x₁ ρ p.1 p.2) p := by
  have c1 : ContinuousAt (fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => CoefficientKernel₂ x₁ ρ (GG p.1 p.2).val) p :=
    ContinuousAt.comp (f := fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((GG p.1 p.2).val : Mx (m + 1) 𝕜)) (Th_cont x₁ ρ hρ _ (det_generalLinearGroup_succ_ne_zero _) h) continuous_GG_val.continuousAt
  refine c1.congr ?_
  have : ∀ᶠ q in 𝓝 p, (LowerLeftBlock₅ (GG q.1 q.2).val).det ≠ 0 :=
    ((continuous_det_lowerLeftBlock.comp continuous_GG_val).continuousAt (x := p)).eventually (isOpen_ne.mem_nhds h)
  filter_upwards [this] with q hq
  unfold cf; rw [if_pos hq]

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
