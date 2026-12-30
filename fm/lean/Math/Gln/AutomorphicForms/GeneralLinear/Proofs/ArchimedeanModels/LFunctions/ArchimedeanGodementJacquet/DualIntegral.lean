import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.LFunctions.ArchimedeanGodementJacquet.SignTwist

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
open GeneralLinearForms.ArchimedeanWhittaker hiding sg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels GeneralLinearForms.Proofs₂.TransposeInverseDuality GeneralLinearForms.Proofs₂.LongWeylElement

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem one_div_character_mul_modulus_rpow (t : 𝕜ˣ) (s : ℂ) : 1 / ch (0, s) t * ((md t.val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) =
    ch (0, 1 - s) t * ((md t.val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) := by
  have hm : 0 < md t.val := pow_pos (norm_pos_iff.2 t.ne_zero) _
  have e : ∀ a : ℝ, ((md t.val ^ a : ℝ) : ℂ) = exp (Real.log (md t.val) * a) := fun a => by
    rw [Real.rpow_def_of_pos hm]; push_cast; rfl
  simp only [ch, zpow_zero, one_mul, e]
  rw [one_div, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
  congr 1; push_cast; ring

theorem dual_arg (g y : GL (Fin n) 𝕜) : wl n * transposeInverse₃ (dg sg * (dg sg * transposeInverse₃ (wl n * g) * y)) = g * transposeInverse₃ y := by
  have e : dg sg * (dg sg * transposeInverse₃ (wl n * g) * y) = transposeInverse₃ (wl n * g) * y := by
    rw [mul_assoc, ← mul_assoc, diagonalUnit_sign_mul_self, one_mul]
  rw [e, invTranspose_mul₁₁, invTranspose_invTranspose₉, ← mul_assoc, ← mul_assoc, longWeylElement_mul_self, one_mul]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem dual_integral_eq_ZL_one_sub (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (Ψ Ψ' : Mx n 𝕜 → ℂ) (hΨ : ∀ x, Ψ' x = Ψ (trL n 𝕜 x))
    (g : GL (Fin n) 𝕜) (s : ℂ) : GodementJacquetIntegralRight μ (MonoidHom.id _) W Ψ (0, s) g =
      GodementJacquetIntegralLeft μ (MonoidHom.id _) (fun x => W (wl n * transposeInverse₃ (dg sg * x))) Ψ' (0, 1 - s) (dg sg * transposeInverse₃ (wl n * g)) := by
  unfold GodementJacquetIntegralRight GodementJacquetIntegralLeft
  rw [← IG_comp_transposeInv_inv]
  congr 1
  funext y
  have e1 : dt (transposeInverse₃ y)⁻¹ = dt y := by
    apply Units.ext
    show ((transposeInverse₃ y)⁻¹).val.det = y.val.det
    exact det_transpose y.val
  have e2 : Ψ ((transposeInverse₃ y)⁻¹).val = Ψ' y.val := (hΨ (y.val : Mx n 𝕜)).symm
  simp only [MonoidHom.id_apply, inv_inv, e1, e2, dual_arg]
  rw [mul_assoc, mul_assoc, ← one_div_character_mul_modulus_rpow]
  ring

def W2 (W : GL (Fin n) 𝕜 → ℂ) : GL (Fin n) 𝕜 → ℂ := fun x => W (wl n * transposeInverse₃ (dg sg * x))

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem wt2 {W : GL (Fin n) 𝕜 → ℂ} (hW : IsWhittakerTypeWithGauges 1 W) : IsWhittakerTypeWithGauges 1 (W2 W) := by
  have h : IsWhittakerTypeWithGauges (- -1) (W2 W) := wt_sign (wt_dual hW)
  rwa [neg_neg] at h

theorem un2 (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (ν : Measure (GL (Fin n) 𝕜)) [SFinite ν] {W : GL (Fin n) 𝕜 → ℂ}
    (hU : IsWeightedSquareIntegrable μ ν fun g => W (wl n * transposeInverse₃ g)) : IsWeightedSquareIntegrable μ ν (W2 W) := by
  have h := Un_comp_dg_sg_mul (W := fun g => W (wl n * transposeInverse₃ g)) μ ν hU
  exact h

def SchwartzTranspose (Ψ : 𝓢(Mx n 𝕜, ℂ)) : 𝓢(Mx n 𝕜, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (trL n 𝕜).toContinuousLinearEquiv Ψ

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
theorem Pt_apply (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : Mx n 𝕜) : SchwartzTranspose Ψ x = Ψ (trL n 𝕜 x) := rfl

theorem core (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (W : GL (Fin n) 𝕜 → ℂ) (ε : ℝ)
    (h : ∀ (Ψ : 𝓢(Mx n 𝕜, ℂ)) g, DifferentiableOn ℂ (fun s : ℂ => GodementJacquetIntegralLeft μ (MonoidHom.id _) (W2 W) Ψ (0, s) g) {s | 1 / 2 - ε / 2 < s.re})
    (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : GL (Fin n) 𝕜) :
    DifferentiableOn ℂ (fun s : ℂ => GodementJacquetIntegralRight μ (MonoidHom.id _) W Ψ (0, s) g) {s | s.re < 1 / 2 + ε / 2} := by
  have h1 := h (SchwartzTranspose Ψ) (dg sg * transposeInverse₃ (wl n * g))
  have h2 : DifferentiableOn ℂ (fun s : ℂ => GodementJacquetIntegralLeft μ (MonoidHom.id _) (W2 W) (SchwartzTranspose Ψ) (0, 1 - s) (dg sg * transposeInverse₃ (wl n * g)))
      {s | s.re < 1 / 2 + ε / 2} :=
    h1.comp (f := fun s : ℂ => 1 - s) (differentiable_const (1 : ℂ) |>.sub differentiable_id).differentiableOn fun s hs => by
      simp only [Set.mem_ofPred_eq, sub_re, one_re] at hs ⊢; linarith
  refine h2.congr fun s _ => ?_
  exact dual_integral_eq_ZL_one_sub μ W Ψ (SchwartzTranspose Ψ) (Pt_apply Ψ) g s

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanRankinSelberg.GroupIntegralTranslationInvariant → GroupIntegralInversionInvariant → WhittakerZetaHolomorphyHalfPlane → DualWhittakerZetaHolomorphyHalfPlane := by
  intro _ _ _ hA 𝕜 _ _ _ μ n ν W hSD hν hW hU
  have hμ : μ.IsAddHaarMeasure := hSD.1
  have := hν.1
  obtain ⟨ε, hε, h⟩ := hA 𝕜 μ n ν (W2 W) hSD hν (wt2 hW) (un2 μ ν hU)
  exact ⟨ε, hε, core μ W ε h⟩

end GeneralLinearForms.Proofs₂.GodementJacquetDualIntegral₂
