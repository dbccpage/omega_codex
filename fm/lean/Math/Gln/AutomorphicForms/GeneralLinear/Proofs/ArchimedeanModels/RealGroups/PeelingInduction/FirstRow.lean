import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.PeelingInduction.ShiftRelation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives

variable {𝕜 : Type} [RCLike 𝕜] {l : ℕ}
open GeneralLinearForms.Proofs₂.MellinContinuation GeneralLinearForms.Proofs₂.MellinTransformRecursion

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)} {𝒱 : Submodule ℂ X} {𝔑 : ℕ → X → ℝ → Prop}

def DerivativeOperator (hR : SmoothVectorSpace R 𝒱 𝔑) (q : Fin (1 + l) × Fin (1 + l) × Bool) : 𝒱 →ₗ[ℂ] 𝒱 :=
  mkL (fun v => ⟨vectorDerivative R q v.val, hR.fl v.val v.2 q⟩) (by intro a v v'; apply Subtype.ext; exact hR.dl v.val v.2 v'.val v'.2 a q)

theorem Dp_val (hR : SmoothVectorSpace R 𝒱 𝔑) (q : Fin (1 + l) × Fin (1 + l) × Bool) (v : 𝒱) : (DerivativeOperator hR q v).val = vectorDerivative R q v.val := rfl

def cst (𝕜 : Type) [RCLike 𝕜] : ℂ := 2 * Real.pi * I * dd 𝕜

theorem cst_ne : cst 𝕜 ≠ 0 := by
  have : dd 𝕜 ≠ 0 := by rcases realDim_eq_one_or_two 𝕜 with h | h <;> omega
  unfold cst
  simp [Real.pi_ne_zero, this]

def HolomorphicRootOperator (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) : 𝒱 →ₗ[ℂ] 𝒱 := (cst 𝕜)⁻¹ • (DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) - I • DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, true))
def AntiholomorphicRootOperator (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) : 𝒱 →ₗ[ℂ] 𝒱 := (cst 𝕜)⁻¹ • (DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) + I • DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, true))

theorem whittaker_holomorphicRootOperator_torus (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) (v : 𝒱) (t : 𝕜ˣ) :
    ℓ (R (a1 t) (HolomorphicRootOperator hl hR v).val) = ch (1, 1 / (dd 𝕜 : ℂ)) t * ℓ (R (a1 t) v.val) := by
  show ℓ (R (a1 t) ((cst 𝕜)⁻¹ • (vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) v.val - I • vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, true) v.val))) = ch (e1 𝕜) t * _
  simp only [map_smul, map_sub, smul_eq_mul]
  rw [fld_row hl R 𝒱 𝔑 ℓ hR hc ty v.val v.2, fld_row hl R 𝒱 𝔑 ℓ hR hc ty v.val v.2, character_basicParameter_eq]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, re_I, cc]
  have h := inv_mul_cancel₀ (cst_ne (𝕜 := 𝕜))
  unfold cst at h ⊢
  push_cast
  linear_combination (((RCLike.re t.val : ℝ) : ℂ) + I * ((RCLike.im t.val : ℝ) : ℂ)) * ℓ (R (a1 t) v.val) * h

theorem Em_rel (hl : 0 < l) (hR : SmoothVectorSpace R 𝒱 𝔑) (ℓ : X →ₗ[ℂ] ℂ) (hc : Ctv 𝔑 𝒱 ℓ)
    (ty : ∀ v ∈ 𝒱, ∀ y : GL (Fin (1 + l)) 𝕜, Uni y → ℓ (R y v) = ek (sup 0 y) * ℓ v) (v : 𝒱) (t : 𝕜ˣ) :
    ℓ (R (a1 t) (AntiholomorphicRootOperator hl hR v).val) = ch (-1, 1 / (dd 𝕜 : ℂ)) t * ℓ (R (a1 t) v.val) := by
  show ℓ (R (a1 t) ((cst 𝕜)⁻¹ • (vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) v.val + I • vectorDerivative R (i0, ArchimedeanModels.lw ⟨0, hl⟩, true) v.val))) = ch (e1b 𝕜) t * _
  simp only [map_smul, map_add, smul_eq_mul]
  rw [fld_row hl R 𝒱 𝔑 ℓ hR hc ty v.val v.2, fld_row hl R 𝒱 𝔑 ℓ hR hc ty v.val v.2, ch_e1b_eq_conj_cc]
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, re_I, cc, map_add, map_mul, conj_ofReal, conj_I]
  have h := inv_mul_cancel₀ (cst_ne (𝕜 := 𝕜))
  unfold cst at h ⊢
  push_cast
  linear_combination (((RCLike.re t.val : ℝ) : ℂ) - I * ((RCLike.im t.val : ℝ) : ℂ)) * ℓ (R (a1 t) v.val) * h

theorem row0 [MeasurableSpace 𝕜] [BorelSpace 𝕜] (hch : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules) (hk : St_kill) (hK : LeadingFunctionalVanishing) (μ : Measure 𝕜) (hl : 0 < l) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) (p p' : Multiset ℂ) (kL kR : 𝕜ˣ → ℂ)
    (σ₀ : ℝ) (H : ℤ → 𝒱 →ₗ[ℂ] (ℂ → ℂ)) (i₀ : ℤ) (s₀ : ℂ) (ℓ' : X →ₗ[ℂ] ℂ) (hS : WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR) (hH : IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H)
    (hL : IsLeadingCoefficientAtPole (𝕜 := 𝕜) (l := l) 𝒱 p p' H i₀ s₀ ℓ') (v : X) (hv : v ∈ 𝒱) (b : Fin l) (ε : Bool) : ℓ' (vectorDerivative R (i0, ArchimedeanModels.lw b, ε) v) = 0 := by
  have hR : SmoothVectorSpace R 𝒱 𝔑 := hS.toSmoothVectorSpace
  by_cases hb : (⟨0, hl⟩ : Fin l) = b
  · subst hb
    obtain ⟨ν, ℓ₀, hT, hℓ⟩ := hL.top
    have kA := hk 𝒱 (H i₀) (H (i₀ + 1)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀, s)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀ + 1, s)) (pa 𝕜 l p i₀) (HolomorphicRootOperator hl hR) s₀ (1 / (dd 𝕜 : ℂ)) ν ℓ₀
      (hH.en _) (hH.en _) (differentiable_reciprocalGammaFactor 𝕜 l p p' _) (differentiable_reciprocalGammaFactor 𝕜 l p p' _) (differentiable_firstShiftFactor l p i₀) (Gf_eq_pa_mul_Gf l p p' i₀)
      (fun v s => H_shift μ hch R 𝒱 𝔑 ℓ z p p' σ₀ H hH i₀ 1 _ (differentiable_firstShiftFactor l p i₀) (Gf_eq_pa_mul_Gf l p p' i₀) v _ (whittaker_holomorphicRootOperator_torus hl hR ℓ hS.ct hS.ty v) s) hT hL.tp hL.n1 ⟨v, hv⟩
    have n2 := hL.n2
    have gb := Gf_eq_pb_mul_Gf (𝕜 := 𝕜) l p p' i₀
    rw [sub_eq_add_neg] at n2 gb
    have kB := hk 𝒱 (H i₀) (H (i₀ + -1)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀, s)) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i₀ + -1, s)) (pb 𝕜 l p p' i₀) (AntiholomorphicRootOperator hl hR) s₀ (1 / (dd 𝕜 : ℂ)) ν ℓ₀
      (hH.en _) (hH.en _) (differentiable_reciprocalGammaFactor 𝕜 l p p' _) (differentiable_reciprocalGammaFactor 𝕜 l p p' _) (differentiable_secondShiftFactor l p p' i₀) gb
      (fun v s => H_shift μ hch R 𝒱 𝔑 ℓ z p p' σ₀ H hH i₀ (-1) _ (differentiable_secondShiftFactor l p p' i₀) gb v _ (Em_rel hl hR ℓ hS.ct hS.ty v) s) hT hL.tp n2 ⟨v, hv⟩
    simp only [HolomorphicRootOperator, AntiholomorphicRootOperator, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, map_smul, map_sub, map_add, smul_eq_mul] at kA kB
    have hA := (mul_eq_zero.1 kA).resolve_left (inv_ne_zero cst_ne)
    have hB := (mul_eq_zero.1 kB).resolve_left (inv_ne_zero cst_ne)
    cases ε
    · have := hℓ (DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, false) ⟨v, hv⟩)
      rw [Dp_val] at this
      rw [this]
      linear_combination (hA + hB) / 2
    · have := hℓ (DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, true) ⟨v, hv⟩)
      rw [Dp_val] at this
      rw [this]
      have h2 : I * ℓ₀ (DerivativeOperator hR (i0, ArchimedeanModels.lw ⟨0, hl⟩, true) ⟨v, hv⟩) = 0 := by linear_combination (hB - hA) / 2
      exact (mul_eq_zero.1 h2).resolve_left I_ne_zero
  · refine hK 𝕜 μ l X R 𝒱 𝔑 ℓ z p p' σ₀ H i₀ s₀ ℓ' hH hL _ (hR.fl v hv _) fun t => ?_
    rw [fld_row hl R 𝒱 𝔑 ℓ hR hS.ct hS.ty v hv, if_neg hb, zero_mul]

end GeneralLinearForms.Proofs₂.PeelingUnipotentInvariance
