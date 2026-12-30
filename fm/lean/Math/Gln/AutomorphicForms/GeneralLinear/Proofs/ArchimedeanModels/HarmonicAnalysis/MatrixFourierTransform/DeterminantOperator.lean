import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.PartialDerivative

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap LineDeriv

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierDeterminantOperator
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.CapelliDeterminantFormula (ccH cc_det)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def T (Ψ : 𝓢(Mx n 𝕜, ℂ)) : 𝓢(Mx n 𝕜, ℂ) := ∑ σ : Equiv.Perm (Fin n), (((σ.sign : ℤ) : ℂ)) • W σ (List.finRange n) Ψ

theorem T_apply (Ψ : 𝓢(Mx n 𝕜, ℂ)) (x : Mx n 𝕜) : T Ψ x = ∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) : ℂ) * W σ (List.finRange n) Ψ x := by
  unfold T; rw [_root_.sum_apply]; rfl

theorem T_val (Ψ : 𝓢(Mx n 𝕜, ℂ)) (g : GL (Fin n) 𝕜) : T Ψ g.val = partialDerivDet (fun y => Ψ y.val) g := by
  unfold partialDerivDet
  simp_rw [foldr_partialDerivGL_schwartz]
  exact T_apply Ψ _

theorem tsupport_detOperator_subset (Ψ : 𝓢(Mx n 𝕜, ℂ)) : tsupport (T Ψ) ⊆ tsupport Ψ :=
  tsupport_subset_of_eq_zero fun x hx => by
    rw [T_apply]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_iteratedPartialDeriv_subset _ _ _ h), mul_zero]

theorem traceForm_neg₂ (y x : Mx n 𝕜) : ly (-y) x = -ly y x := by
  rw [ly_apply_eq_re_trace, ly_apply_eq_re_trace, show of (-y) = -of y from rfl, Matrix.mul_neg, Matrix.trace_neg, map_neg]; ring

theorem conj_expCharacter_traceForm_neg (y x : Mx n 𝕜) : conj (ee (ly (-y)) x) = ee (ly y) x := by
  unfold ee
  rw [← exp_conj, traceForm_neg₂]; congr 1
  rw [map_mul, conj_I, conj_ofReal]; push_cast; ring

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem Fm_cj_eq_conj_neg (Θ : 𝓢(Mx n 𝕜, ℂ)) (y : Mx n 𝕜) : MatrixFourierTransform₂ μ (cj Θ) y = conj (MatrixFourierTransform₂ μ Θ (-y)) := by
  rw [matrixFourier_eq_integral, matrixFourier_eq_integral, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show cj Θ x * _ = conj (Θ x * ee (ly (-y)) x)
  rw [map_mul, conj_expCharacter_traceForm_neg, schwartzConj_apply]

variable [(muM μ n n).IsAddHaarMeasure]

theorem Fm_W_eq_pow_mul_prod_mul (σ : Fin n → Fin n) (L : List (Fin n)) (Ψ : 𝓢(Mx n 𝕜, ℂ)) (y : Mx n 𝕜) :
    MatrixFourierTransform₂ μ (W σ L Ψ) y = (-(2 * Real.pi * I)) ^ L.length * (L.map fun b => cc (y b (σ b))).prod * MatrixFourierTransform₂ μ Ψ y := by
  induction L with
  | nil => simp [W]
  | cons b L ih =>
    rw [show W σ (b :: L) Ψ = PS (σ b) b (W σ L Ψ) from rfl, Fm_PS_eq_entry_mul, ih, List.length_cons, List.map_cons, List.prod_cons]; ring

theorem Fm_T_eq_pow_mul_det_mul (Ψ : 𝓢(Mx n 𝕜, ℂ)) (y : Mx n 𝕜) : MatrixFourierTransform₂ μ (T Ψ) y = (-(2 * Real.pi * I)) ^ n * cc (of y).det * MatrixFourierTransform₂ μ Ψ y := by
  rw [matrixFourier_eq_integral]
  simp_rw [T_apply, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun σ _ => (int_e _ _ _).const_mul _]
  simp_rw [integral_const_mul, ← matrixFourier_eq_integral, Fm_W_eq_pow_mul_prod_mul, List.length_finRange]
  rw [← Matrix.det_transpose, cc_det, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, of_apply]
  ring

theorem main : DeterminantOperatorFourierTransform := by
  intro 𝕜 _ _ _ μ n Ψ hμ
  have := hμ
  have : (muM μ n n).IsAddHaarMeasure := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar μ
  refine ⟨⟨T Ψ, T_val Ψ, tsupport_detOperator_subset Ψ, Fm_T_eq_pow_mul_det_mul μ Ψ⟩, cj (T (cj Ψ)), fun g => ?_, (tsupport_cj_subset _).trans ((tsupport_detOperator_subset _).trans (tsupport_cj_subset _)), fun y => ?_⟩
  · show conj (T (cj Ψ) g.val) = _
    rw [T_val]; rfl
  · rw [Fm_cj_eq_conj_neg, Fm_T_eq_pow_mul_det_mul, Fm_cj_eq_conj_neg, neg_neg, show of (-y) = -of y from rfl, Matrix.det_neg, Fintype.card_fin]
    have e : cc ((-1) ^ n * (of y).det) = (-1) ^ n * cc (of y).det := by
      show ccH _ = _ * ccH _
      rw [map_mul, map_pow, map_neg, map_one]
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, conj_conj, map_neg, map_neg, map_one, map_mul, map_mul, conj_I, conj_ofReal, map_ofNat,
      neg_pow (2 * (Real.pi : ℂ) * I) n]
    have h2 : (-(2 * (Real.pi : ℂ) * -I)) ^ n = (2 * (Real.pi : ℂ) * I) ^ n := by congr 1; ring
    rw [h2]; ring

end GeneralLinearForms.Proofs₂.FourierDeterminantOperator
