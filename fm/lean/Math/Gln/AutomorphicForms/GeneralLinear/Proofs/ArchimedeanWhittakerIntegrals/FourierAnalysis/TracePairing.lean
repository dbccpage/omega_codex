import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.EuclideanCoordinates

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped ComplexConjugate RealInnerProductSpace

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

lemma realDegree_cast_pos : 0 < (dd 𝕜 : ℝ) := by
  have : 0 < dd 𝕜 := Module.finrank_pos
  exact_mod_cast this

variable (𝕜) in
def sq : ℝ := Real.sqrt (dd 𝕜)
lemma sq_pos : 0 < sq 𝕜 := Real.sqrt_pos.mpr realDegree_cast_pos
lemma sq_mul : sq 𝕜 * sq 𝕜 = dd 𝕜 := Real.mul_self_sqrt realDegree_cast_pos.le
lemma sqK : ((sq 𝕜 : ℝ) : 𝕜) ≠ 0 := by
  exact_mod_cast (sq_pos (𝕜 := 𝕜)).ne'

def ScaledMatrixCoordinateEquiv : RealEuclideanCoordinates 𝕜 (Fin n × Fin n) ≃ₗ[ℝ] Mx n 𝕜 where
  toFun u a b := ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u (a, b)
  invFun x := mk fun i => ((sq 𝕜 : ℝ) : 𝕜) * x i.1 i.2
  map_add' u v := by
    funext a b; simp only [co_add, mul_add, Pi.add_apply]
  map_smul' r u := by
    funext a b
    simp only [co_smul, Pi.smul_apply, RingHom.id_apply, RCLike.real_smul_eq_coe_mul]
    ring
  left_inv u := by
    apply ext_co; intro i
    simp only [co_mk]
    rw [mul_inv_cancel_left₀ sqK]
  right_inv x := by
    funext a b
    simp only [co_mk]
    rw [inv_mul_cancel_left₀ sqK]

instance : FiniteDimensional ℝ (RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) := (ScaledMatrixCoordinateEquiv (𝕜 := 𝕜) (n := n)).symm.finiteDimensional

def EuclideanToMatrixEquiv : RealEuclideanCoordinates 𝕜 (Fin n × Fin n) ≃L[ℝ] Mx n 𝕜 := ScaledMatrixCoordinateEquiv.toContinuousLinearEquiv

lemma Lc_apply (u : RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) (a b : Fin n) :
    EuclideanToMatrixEquiv u a b = ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u (a, b) := rfl
lemma Lc_symm (x : Mx n 𝕜) (i : Fin n × Fin n) :
    co (EuclideanToMatrixEquiv.symm x) i = ((sq 𝕜 : ℝ) : 𝕜) * x i.1 i.2 := rfl

lemma normSq_symm (x : Mx n 𝕜) : ‖EuclideanToMatrixEquiv.symm x‖ ^ 2 = dd 𝕜 * ∑ a, ∑ b, ‖x a b‖ ^ 2 := by
  rw [nsq, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Lc_symm, norm_mul, RCLike.norm_ofReal, abs_of_pos sq_pos, mul_pow, ← sq_mul]
  ring

def ConjTransposeIsometry : RealEuclideanCoordinates 𝕜 (Fin n × Fin n) ≃ₗᵢ[ℝ] RealEuclideanCoordinates 𝕜 (Fin n × Fin n) where
  toFun u := mk fun i => conj (co u (i.2, i.1))
  invFun u := mk fun i => conj (co u (i.2, i.1))
  map_add' u v := by
    apply ext_co; intro i; simp only [co_mk, co_add, map_add]
  map_smul' r u := by
    apply ext_co; intro i; simp only [co_mk, co_smul, map_mul, RCLike.conj_ofReal, RingHom.id_apply]
  left_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj]
  right_inv u := by
    apply ext_co; intro i; simp only [co_mk, RCLike.conj_conj]
  norm_map' u := by
    have h : ‖(mk fun i : Fin n × Fin n => conj (co u (i.2, i.1)) : RealEuclideanCoordinates 𝕜 (Fin n × Fin n))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [nsq, nsq]
      simp only [co_mk, RCLike.norm_conj]
      exact (Equiv.prodComm (Fin n) (Fin n)).sum_comp (fun i => ‖co u i‖ ^ 2)
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

lemma Am_apply (u : RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) (i : Fin n × Fin n) : co (ConjTransposeIsometry u) i = conj (co u (i.2, i.1)) := rfl

lemma Am_Am (u : RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) : ConjTransposeIsometry (ConjTransposeIsometry u) = u := by
  apply ext_co; intro i; simp only [Am_apply, RCLike.conj_conj]

lemma pairing (u v : RealEuclideanCoordinates 𝕜 (Fin n × Fin n)) :
    ek (of (EuclideanToMatrixEquiv u) * of (EuclideanToMatrixEquiv v)).trace = Complex.exp ((2 * Real.pi * ⟪u, ConjTransposeIsometry v⟫ : ℝ) * I) := by
  have h : (dd 𝕜 : ℝ) * RCLike.re (of (EuclideanToMatrixEquiv u) * of (EuclideanToMatrixEquiv v)).trace = ⟪u, ConjTransposeIsometry v⟫ := by
    rw [inn, Matrix.trace, Fintype.sum_prod_type, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [of_apply, Lc_apply, Am_apply]
    rw [← map_mul, RCLike.conj_re, ← sq_mul]
    have : ((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co u (a, b) * (((sq 𝕜 : ℝ) : 𝕜)⁻¹ * co v (b, a)) =
        (((sq 𝕜 * sq 𝕜)⁻¹ : ℝ) : 𝕜) * (co v (b, a) * co u (a, b)) := by
      push_cast; ring
    rw [this, RCLike.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ (mul_pos sq_pos sq_pos).ne', one_mul]
  rw [ek, ← h]
  congr 1
  push_cast
  ring

end GeneralLinearForms.Proofs₂.MatrixFourierTransform₃
