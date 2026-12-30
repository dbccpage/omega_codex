import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetShalikaTransform.CoefficientContinuity

open Filter Complex Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaTransform
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.CellParametrisation GeneralLinearForms.Proofs₂.CellBlockDeterminant GeneralLinearForms.Proofs₂.CellBlockCoordinates GeneralLinearForms.Proofs₂.JacquetFunctionalTransitivity GeneralLinearForms.Proofs₂.TateConditionalConvergence

variable {𝕜 : Type} [RCLike 𝕜] {m : ℕ}

lemma dlo_one : dlo (1 : GL (Fin m) 𝕜) = 1 := by unfold dlo; rw [map_one]; group

lemma base (x : Fin m → 𝕜) : LowerLeftBlock₅ (GG x 1).val = 1 ∧ xk (GG x 1).val = x ∧ ak (GG x 1).val = 1 := by
  have := coords (1 : 𝕜ˣ) (1 : GL (Fin m) 𝕜) x (dlo 1) (lowerBlock_apply_succ_succ 1) (dlo_s0 1) (dlo_00 1)
  rw [dlo_one, one_mul] at this
  unfold GG; rw [mul_one]
  simpa using this

lemma coefficient_apply_one (x₁ : CharacterEntry) (ρ : (Fin m → 𝕜) → ℂ) (x : Fin m → 𝕜) : cf x₁ ρ x 1 = ρ x := by
  obtain ⟨b1, b2, b3⟩ := base x
  unfold cf CoefficientKernel₂
  rw [b1, b2, b3, Matrix.det_one, if_pos one_ne_zero]
  have e := additiveKernel_eq_character_div_modulus x₁ (1 : 𝕜ˣ)
  rw [Units.val_one, JacquetIntertwiningConstant.archimedeanChar_one] at e
  have m1 : md (1 : 𝕜) = 1 := by simp [md]
  rw [e, m1, JacquetIntertwiningConstant.mp_one, JacquetIntertwiningConstant.mp_one]
  simp

lemma mu_one (x : Fin m → 𝕜) : lowerLeftBlock₆ (GG x 1) = 1 := by
  obtain ⟨b1, -, -⟩ := base x
  apply Units.ext
  rw [cellLeviPart_val _ (by rw [b1, Matrix.det_one]; exact one_ne_zero), b1, Units.val_one]

lemma car (S₀ : Set (Fin m → 𝕜)) (f : GL (Fin (m + 1)) 𝕜 → ℂ) (hf : IsSupportedInCellOver S₀ f) (h : GL (Fin m) 𝕜) (η : GL (Fin (m + 1)) 𝕜)
    (hS : ∀ x ∈ S₀, (LowerLeftBlock₅ (GG x η⁻¹).val).det ≠ 0) :
    IsSupportedInCellOver ((fun x => h.val.mulVec (xk (GG x η⁻¹).val)) '' S₀) (fun g => f (g * (up (Nat.le_succ m) h * η))) := by
  intro g' hne
  obtain ⟨c1, c2⟩ := hf _ hne
  have d2 := (cel_iff_det_Bk_ne_zero _).1 c1
  rw [cellUnipotentCoordinate_eq _ d2] at c2
  set g2 := g' * (up (Nat.le_succ m) h * η) with hg2
  obtain ⟨b1, b2, -⟩ := base (xk g2.val)
  have e1 : GG (xk g2.val) 1 * (up (Nat.le_succ m) h * η)⁻¹ = GG (xk g2.val) η⁻¹ * up (Nat.le_succ m) h⁻¹ := by
    unfold GG; rw [map_inv]; group
  have e2 : g2 * (up (Nat.le_succ m) h * η)⁻¹ = g' := by rw [hg2]; group
  have t := T g2 (GG (xk g2.val) 1) (up (Nat.le_succ m) h * η)⁻¹ d2 (by rw [b1, Matrix.det_one]; exact one_ne_zero) b2.symm
    (by rw [e1]; exact det_up _ _ (hS _ c2))
  rw [e2, e1, cellCoordinate_mul_upperBlock, inv_inv] at t
  refine ⟨(cel_iff_det_Bk_ne_zero _).2 t.1, ?_⟩
  rw [cellUnipotentCoordinate_eq _ t.1, t.2]
  exact ⟨_, c2, rfl⟩

lemma continuousAt_cellCoordinate_of_det_ne_zero (η : GL (Fin (m + 1)) 𝕜) (x : Fin m → 𝕜) (h : (LowerLeftBlock₅ (GG x η).val).det ≠ 0) :
    ContinuousAt (fun x : Fin m → 𝕜 => xk (GG x η).val) x := by
  have c2 : ContinuousAt (fun q : Mx (m + 1) 𝕜 => xk q) (GG x η).val := continuousAt_pi.2 fun b => (contDiffAt_xk_of_det_ne_zero _ h b).continuousAt
  have c3 : Continuous (fun x : Fin m → 𝕜 => ((GG x η).val : Mx (m + 1) 𝕜)) :=
    Continuous.comp (g := fun p : (Fin m → 𝕜) × GL (Fin (m + 1)) 𝕜 => ((GG p.1 p.2).val : Mx (m + 1) 𝕜)) (f := fun x : Fin m → 𝕜 => (x, η))
      continuous_GG_val (continuous_id.prodMk continuous_const)
  exact ContinuousAt.comp (g := fun q : Mx (m + 1) 𝕜 => xk q) (f := fun x : Fin m → 𝕜 => ((GG x η).val : Mx (m + 1) 𝕜)) c2 c3.continuousAt

lemma isCompact_image_mulVec_xk_GG (S₀ : Set (Fin m → 𝕜)) (hS₀ : IsCompact S₀) (h : GL (Fin m) 𝕜) (η : GL (Fin (m + 1)) 𝕜)
    (hS : ∀ x ∈ S₀, (LowerLeftBlock₅ (GG x η).val).det ≠ 0) : IsCompact ((fun x => h.val.mulVec (xk (GG x η).val)) '' S₀) := by
  refine hS₀.image_of_continuousOn fun x hx => ContinuousAt.continuousWithinAt ?_
  have c : Continuous (fun v : Fin m → 𝕜 => h.val.mulVec v) := Continuous.matrix_mulVec continuous_const continuous_id
  exact ContinuousAt.comp (f := fun x : Fin m → 𝕜 => xk (GG x η).val) c.continuousAt (continuousAt_cellCoordinate_of_det_ne_zero η x (hS x hx))

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

lemma cov (μ : Measure 𝕜) (h : GL (Fin m) 𝕜)
    (lv : (Measure.pi fun _ : Fin m => μ).map h.val.mulVec = ENNReal.ofReal (md h.val.det)⁻¹ • Measure.pi fun _ : Fin m => μ)
    (Φ : (Fin m → 𝕜) → ℂ) :
    ∫ x, Φ x ∂(Measure.pi fun _ : Fin m => μ) = ((md h.val.det : ℝ) : ℂ) * ∫ x, Φ (h.val.mulVec x) ∂(Measure.pi fun _ : Fin m => μ) := by
  let e : (Fin m → 𝕜) ≃ₜ (Fin m → 𝕜) :=
    { toFun := h.val.mulVec
      invFun := h⁻¹.val.mulVec
      left_inv := fun v => by rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
      right_inv := fun v => by rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      continuous_toFun := Continuous.matrix_mulVec continuous_const continuous_id
      continuous_invFun := Continuous.matrix_mulVec continuous_const continuous_id }
  have h1 := e.measurableEmbedding.integral_map (μ := Measure.pi fun _ : Fin m => μ) Φ
  have h2 : (⇑e : (Fin m → 𝕜) → (Fin m → 𝕜)) = h.val.mulVec := rfl
  have hm : 0 < md h.val.det := modulus_unit_pos (det_val_ne_zero₂ h)
  rw [h2, lv, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.2 hm.le)] at h1
  rw [← h1, Complex.real_smul]
  have : ((md h.val.det : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast; field_simp

end GeneralLinearForms.Proofs₂.JacquetShalikaTransform
