import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.MatrixDerivatives.EntryFunctions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliOperator.DeterminantFormula
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.HarmonicAnalysis.MatrixFourierTransform.SchwartzConjugation

open Filter Complex Matrix MeasureTheory Set RamanujanSelberg
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap LineDeriv

noncomputable section
namespace GeneralLinearForms.Proofs₂.FourierDeterminantOperator
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.MatrixDerivatives (P D P_congr extendZero_eq_of_forall_eq mem_U partialDeriv_eq_entryDeriv_extendZero singleEntry_apply realDegree_ne_zero)

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

def ly (y : Mx n 𝕜) : Mx n 𝕜 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun x => 2 * Real.pi * dd 𝕜 * RCLike.re (of x * of y).trace
    map_add' := fun x x' => by
      rw [show of (x + x') = of x + of x' from rfl, Matrix.add_mul, Matrix.trace_add, map_add]; ring
    map_smul' := fun r x => by
      rw [show of (r • x) = r • of x from rfl, Matrix.smul_mul, Matrix.trace_smul, RCLike.smul_re]
      simp only [RingHom.id_apply, smul_eq_mul]; ring }

theorem ly_apply_eq_re_trace (y x : Mx n 𝕜) : ly y x = 2 * Real.pi * dd 𝕜 * RCLike.re (of x * of y).trace := rfl

theorem additiveCharacter_trace_eq_expCharacter (y x : Mx n 𝕜) : ek (of x * of y).trace = ee (ly y) x := by
  unfold ek ee; rw [ly_apply_eq_re_trace]; congr 1; push_cast; ring

theorem ly_sgl_eq_re_mul (y : Mx n 𝕜) (k b : Fin n) (c : 𝕜) : ly y (singleTerm₂ k b c) = 2 * Real.pi * dd 𝕜 * RCLike.re (c * y b k) := by
  rw [ly_apply_eq_re_trace]; congr 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, of_apply, singleEntry_apply, ite_and, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_ite_irrel, Finset.sum_const_zero]

def PS (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) : 𝓢(Mx n 𝕜, ℂ) :=
  ((dd 𝕜 : ℂ)⁻¹) • (∂_{singleTerm₂ k b (1 : 𝕜)} Θ - I • ∂_{singleTerm₂ k b (RCLike.I : 𝕜)} Θ)

theorem schwartzPartialDeriv_apply (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) (x : Mx n 𝕜) :
    PS k b Θ x = (dd 𝕜 : ℂ)⁻¹ * ((∂_{singleTerm₂ k b (1 : 𝕜)} Θ) x - I * (∂_{singleTerm₂ k b (RCLike.I : 𝕜)} Θ) x) := rfl

theorem schwartzPartialDeriv_eq_partialDeriv (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) (x : Mx n 𝕜) : PS k b Θ x = P k b Θ x := by
  rw [schwartzPartialDeriv_apply, P, div_eq_inv_mul]; rfl

theorem partialDerivGL_schwartz (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) : pd k b (fun y : GL (Fin n) 𝕜 => Θ y.val) = fun y => PS k b Θ y.val := by
  funext g
  rw [partialDeriv_eq_entryDeriv_extendZero]
  exact (P_congr (extendZero_eq_of_forall_eq fun _ => rfl) k b (mem_U g)).trans (schwartzPartialDeriv_eq_partialDeriv k b Θ _).symm

theorem tsupport_schwartzPartialDeriv_subset (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) : tsupport (PS k b Θ) ⊆ tsupport Θ :=
  tsupport_subset_of_eq_zero fun x hx => by rw [schwartzPartialDeriv_apply, lineDeriv_eq_zero_of_notMem_tsupport Θ _ x hx, lineDeriv_eq_zero_of_notMem_tsupport Θ _ x hx]; simp

def W (σ : Fin n → Fin n) (L : List (Fin n)) (Ψ : 𝓢(Mx n 𝕜, ℂ)) : 𝓢(Mx n 𝕜, ℂ) := L.foldr (fun b h => PS (σ b) b h) Ψ

theorem foldr_partialDerivGL_schwartz (σ : Fin n → Fin n) (L : List (Fin n)) (Ψ : 𝓢(Mx n 𝕜, ℂ)) :
    L.foldr (fun b h => pd (σ b) b h) (fun y : GL (Fin n) 𝕜 => Ψ y.val) = fun y => W σ L Ψ y.val := by
  induction L with
  | nil => rfl
  | cons b L ih => rw [List.foldr_cons, ih, partialDerivGL_schwartz]; rfl

theorem tsupport_iteratedPartialDeriv_subset (σ : Fin n → Fin n) (L : List (Fin n)) (Ψ : 𝓢(Mx n 𝕜, ℂ)) : tsupport (W σ L Ψ) ⊆ tsupport Ψ := by
  induction L with
  | nil => exact subset_rfl
  | cons b L ih => exact (tsupport_schwartzPartialDeriv_subset _ _ _).trans ih

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜)

theorem matrixFourier_eq_integral (Θ : 𝓢(Mx n 𝕜, ℂ)) (y : Mx n 𝕜) : MatrixFourierTransform₂ μ Θ y = ∫ x, Θ x * ee (ly y) x ∂muM μ n n := by
  unfold MatrixFourierTransform₂; simp_rw [additiveCharacter_trace_eq_expCharacter]

theorem Fm_PS_eq_entry_mul [(muM μ n n).IsAddHaarMeasure] (k b : Fin n) (Θ : 𝓢(Mx n 𝕜, ℂ)) (y : Mx n 𝕜) :
    MatrixFourierTransform₂ μ (PS k b Θ) y = -(2 * Real.pi * I) * cc (y b k) * MatrixFourierTransform₂ μ Θ y := by
  rw [matrixFourier_eq_integral, matrixFourier_eq_integral]
  have e : ∀ x, PS k b Θ x * ee (ly y) x = (dd 𝕜 : ℂ)⁻¹ * ((∂_{singleTerm₂ k b (1 : 𝕜)} Θ) x * ee (ly y) x -
      I * ((∂_{singleTerm₂ k b (RCLike.I : 𝕜)} Θ) x * ee (ly y) x)) := fun x => by rw [schwartzPartialDeriv_apply]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_sub (int_e _ _ _) ((int_e _ _ _).const_mul I), integral_const_mul, ibp, ibp, ly_sgl_eq_re_mul, ly_sgl_eq_re_mul,
    one_mul, RCLike.I_mul_re]
  have hd := realDegree_ne_zero (𝕜 := 𝕜)
  unfold cc
  push_cast
  field_simp
  ring

end GeneralLinearForms.Proofs₂.FourierDeterminantOperator
