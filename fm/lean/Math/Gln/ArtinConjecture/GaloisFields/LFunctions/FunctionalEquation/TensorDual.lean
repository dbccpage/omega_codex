import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalEquation.InductionDual
import Mathlib.LinearAlgebra.Matrix.Kronecker
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open NumberField Matrix LocalCorrespondence LocalCorrespondence.LF Module Filter ArtinGalois.EL ArtinGalois.Par
open scoped Classical Topology Kronecker
noncomputable section
namespace ArtinGaloisProofs.FunctionalEquationOperations
variable {x : LF} {n m l : ℕ}

theorem dual_N {V V' : WD x n} {B : GL (Fin n) ℂ} (h : V.Nᵀ * B.val = -(B.val * V'.N)) :
    V'.N * (B⁻¹).val = -((B⁻¹).val * V.Nᵀ) := by
  calc V'.N * (B⁻¹).val = (B⁻¹).val * (B.val * V'.N) * (B⁻¹).val := by rw [← Matrix.mul_assoc, (gl_mul B).1, Matrix.one_mul]
    _ = _ := by rw [← neg_neg (B.val * V'.N), ← h, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      (gl_mul B).2, Matrix.mul_one]

theorem dual_ρ {V V' : WD x n} {B : GL (Fin n) ℂ} (h : ∀ w, (V.ρ w)ᵀ * B.val * V'.ρ w = B.val) (w : x.W) :
    B.val * V'.ρ w = (V.ρ w⁻¹)ᵀ * B.val ∧ V'.ρ w * (B⁻¹).val = (B⁻¹).val * (V.ρ w⁻¹)ᵀ := by
  have e : B.val * V'.ρ w = (V.ρ w⁻¹)ᵀ * B.val := by
    conv_rhs => rw [← h w]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, (mat_inv V w).2, Matrix.transpose_one, Matrix.one_mul]
  refine ⟨e, ?_⟩
  calc V'.ρ w * (B⁻¹).val = (B⁻¹).val * (B.val * V'.ρ w) * (B⁻¹).val := by rw [← Matrix.mul_assoc, (gl_mul B).1, Matrix.one_mul]
    _ = _ := by rw [e, Matrix.mul_assoc, Matrix.mul_assoc, (gl_mul B).2, Matrix.mul_one]

theorem res_dual {y : LF} {e : Ext x y} {V V' : WD x n} {U U' : WD y n} (h : WD.IsRes e V U) (hV : V.IsDual V')
    (hU : U.IsDual U') : WD.IsRes e V' U' := by
  obtain ⟨X, hN, hX⟩ := h
  obtain ⟨A, hAN, hAρ⟩ := hV
  obtain ⟨B, hBN, hBρ⟩ := hU
  obtain ⟨H, -, -, -, hinv⟩ := im_grp e
  let Xt : GL (Fin n) ℂ := ⟨(X⁻¹).valᵀ, X.valᵀ, by rw [← Matrix.transpose_mul, (gl_mul X).2, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, (gl_mul X).1, Matrix.transpose_one]⟩
  refine ⟨B⁻¹ * Xt * A, ?_, fun w' w hw => ?_⟩
  · have e1 : U.Nᵀ * (X⁻¹).valᵀ = (X⁻¹).valᵀ * V.Nᵀ := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
      congr 1
      calc (X⁻¹).val * U.N = (X⁻¹).val * (U.N * X.val) * (X⁻¹).val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, (gl_mul X).2, Matrix.mul_one]
        _ = _ := by rw [hN, ← Matrix.mul_assoc, (gl_mul X).1, Matrix.one_mul]
    show U'.N * ((B⁻¹).val * (X⁻¹).valᵀ * A.val) = (B⁻¹).val * (X⁻¹).valᵀ * A.val * V'.N
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, dual_N hBN, Matrix.neg_mul, Matrix.mul_assoc (B⁻¹).val, e1,
      Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, hAN]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, neg_neg]
  · have e1 : (U.ρ w'⁻¹)ᵀ * (X⁻¹).valᵀ = (X⁻¹).valᵀ * (V.ρ w⁻¹)ᵀ := by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
      congr 1
      calc (X⁻¹).val * U.ρ w'⁻¹ = (X⁻¹).val * (U.ρ w'⁻¹ * X.val) * (X⁻¹).val := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, (gl_mul X).2, Matrix.mul_one]
        _ = _ := by rw [hX _ _ (hinv w' w hw), ← Matrix.mul_assoc, (gl_mul X).1, Matrix.one_mul]
    show U'.ρ w' * ((B⁻¹).val * (X⁻¹).valᵀ * A.val) = (B⁻¹).val * (X⁻¹).valᵀ * A.val * V'.ρ w
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (dual_ρ hBρ w').2, Matrix.mul_assoc (B⁻¹).val, e1,
      Matrix.mul_assoc, Matrix.mul_assoc, ← (dual_ρ hAρ w).1]
    simp only [Matrix.mul_assoc]

def ab (a : Fin n → ℂ) (b : Fin m → ℂ) : Fin n × Fin m → ℂ := fun p => a p.1 * b p.2

theorem kron_ab (A : Mat n) (B : Mat m) (a : Fin n → ℂ) (b : Fin m → ℂ) :
    (A ⊗ₖ B) *ᵥ ab a b = ab (A *ᵥ a) (B *ᵥ b) := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ab, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ab_single (i : Fin n) (j : Fin m) : ab (Pi.single i 1) (Pi.single j 1) = Pi.single (i, j) (1 : ℂ) := by
  funext p
  obtain ⟨a, b⟩ := p
  by_cases h1 : a = i <;> by_cases h2 : b = j <;> simp [ab, Pi.single_apply, h1, h2]

theorem ab_ext {ι : Type} {A B : Matrix ι (Fin n × Fin m) ℂ} (h : ∀ a b, A *ᵥ ab a b = B *ᵥ ab a b) : A = B := by
  ext i ⟨k, j⟩
  have := congrFun (h (Pi.single k 1) (Pi.single j 1)) i
  simpa [ab_single, Matrix.mulVec_single] using this

theorem bil_mat (t : (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ) →ₗ[ℂ] Fin l → ℂ) :
    ∃ T : Matrix (Fin l) (Fin n × Fin m) ℂ, ∀ a b, t a b = T *ᵥ ab a b := by
  refine ⟨Matrix.of fun i p => t (Pi.single p.1 1) (Pi.single p.2 1) i, fun a b => funext fun i => ?_⟩
  conv_lhs => rw [pi_eq_sum_univ' a, pi_eq_sum_univ' b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ab, Matrix.of_apply, Finset.mul_sum]
  first
    | exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
    | (rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring)

theorem mat_right_inv {N : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ Fin N) {T : Matrix (Fin N) κ ℂ}
    (h : Function.Surjective fun v => T *ᵥ v) : ∃ Ti : Matrix κ (Fin N) ℂ, T * Ti = 1 ∧ Ti * T = 1 := by
  choose f hf using h
  let Ti : Matrix κ (Fin N) ℂ := Matrix.of fun i j => f (Pi.single j 1) i
  have h1 : T * Ti = 1 := by
    ext i j
    have := congrFun (hf (Pi.single j 1)) i
    simpa [Matrix.mul_apply, Ti, Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using this
  exact ⟨Ti, h1, (Matrix.mul_eq_one_comm_of_equiv e.symm).1 h1⟩

theorem isTensor_dual {V V' : WD x n} {W W' : WD x m} {U U' : WD x l} (h : V.IsTensorProductWD W U) (hV : V.IsDual V')
    (hW : W.IsDual W') (hU : U.IsDual U') : V'.IsTensorProductWD W' U' := by
  obtain ⟨hl, t, hs, ht⟩ := h
  obtain ⟨A, hAN, hAρ⟩ := hV
  obtain ⟨C, hCN, hCρ⟩ := hW
  obtain ⟨B, hBN, hBρ⟩ := hU
  obtain ⟨T, hT⟩ := bil_mat t
  subst hl
  have sur : Function.Surjective fun v => T *ᵥ v := by
    have : LinearMap.range T.mulVecLin = ⊤ := by
      rw [eq_top_iff, ← hs, Submodule.span_le]
      rintro _ ⟨p, q, rfl⟩
      exact ⟨ab p q, (hT _ _).symm⟩
    exact LinearMap.range_eq_top.1 this
  obtain ⟨Ti, h1, h2⟩ := mat_right_inv finProdFinEquiv sur
  have tr : ∀ {Z : Mat (n * m)} {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ}, Z * T = T * M → Zᵀ * Tiᵀ = Tiᵀ * Mᵀ :=
    fun {Z M} e => by
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul]
      congr 1
      calc Ti * Z = Ti * (Z * T) * Ti := by rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]
        _ = _ := by rw [e, ← Matrix.mul_assoc, h2, Matrix.one_mul]
  let T' : Matrix (Fin (n * m)) (Fin n × Fin m) ℂ := (B⁻¹).val * Tiᵀ * (A.val ⊗ₖ C.val)
  have eN : U.N * T = T * (V.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ W.N) := ab_ext fun a b => by
    rw [← Matrix.mulVec_mulVec, ← hT, (ht a b).1, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, kron_ab, kron_ab,
      Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_add, ← hT, ← hT]
  have eρ : ∀ w, U.ρ w * T = T * (V.ρ w ⊗ₖ W.ρ w) := fun w => ab_ext fun a b => by
    rw [← Matrix.mulVec_mulVec, ← hT, (ht a b).2 w, ← Matrix.mulVec_mulVec, kron_ab, ← hT]
  have fN : U'.N * T' = T' * (V'.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ W'.N) := by
    have k : (V.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ W.N)ᵀ * (A.val ⊗ₖ C.val) =
        -((A.val ⊗ₖ C.val) * (V'.N ⊗ₖ (1 : Mat m) + (1 : Mat n) ⊗ₖ W'.N)) := by
      rw [Matrix.transpose_add, ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
        Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hAN, hCN, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one,
        Matrix.mul_one, neg_add]
      congr 1 <;> (ext p q; simp [Matrix.kroneckerMap_apply])
    show U'.N * ((B⁻¹).val * Tiᵀ * _) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, dual_N hBN, Matrix.neg_mul, Matrix.mul_assoc (B⁻¹).val, tr eN,
      Matrix.neg_mul, Matrix.mul_assoc, Matrix.mul_assoc, k]
    simp only [T', Matrix.mul_assoc, Matrix.mul_neg, neg_neg]
  have fρ : ∀ w, U'.ρ w * T' = T' * (V'.ρ w ⊗ₖ W'.ρ w) := fun w => by
    have k : (V.ρ w⁻¹ ⊗ₖ W.ρ w⁻¹)ᵀ * (A.val ⊗ₖ C.val) = (A.val ⊗ₖ C.val) * (V'.ρ w ⊗ₖ W'.ρ w) := by
      rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, (dual_ρ hAρ w).1,
        (dual_ρ hCρ w).1]
    show U'.ρ w * ((B⁻¹).val * Tiᵀ * _) = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (dual_ρ hBρ w).2, Matrix.mul_assoc (B⁻¹).val, tr (eρ w⁻¹),
      Matrix.mul_assoc, Matrix.mul_assoc, k]
    simp only [T', Matrix.mul_assoc]
  refine ⟨rfl, LinearMap.mk₂ ℂ (fun a b => T' *ᵥ ab a b)
    (fun a a' b => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [ab, add_mul])
    (fun c a b => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [ab, mul_assoc])
    (fun a b b' => by rw [← Matrix.mulVec_add]; congr 1; funext p; simp [ab, mul_add])
    (fun c a b => by rw [← Matrix.mulVec_smul]; congr 1; funext p; simp [ab]; ring), ?_, fun a b => ⟨?_, fun w => ?_⟩⟩
  · refine eq_top_iff.2 fun v _ => ?_
    let A' : Mat n := (A⁻¹).val
    let C' : Mat m := (C⁻¹).val
    have hv : T' *ᵥ ((A' ⊗ₖ C') *ᵥ (Tᵀ *ᵥ (B.val *ᵥ v))) = v := by
      simp only [Matrix.mulVec_mulVec]
      show ((B⁻¹).val * Tiᵀ * (A.val ⊗ₖ C.val) * ((A⁻¹).val ⊗ₖ (C⁻¹).val * (Tᵀ * B.val))) *ᵥ v = v
      rw [Matrix.mul_assoc ((B⁻¹).val * Tiᵀ), ← Matrix.mul_assoc (A.val ⊗ₖ C.val), ← Matrix.mul_kronecker_mul,
        (gl_mul A).2, (gl_mul C).2, Matrix.one_kronecker_one, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tiᵀ,
        ← Matrix.transpose_mul, h1, Matrix.transpose_one, Matrix.one_mul, (gl_mul B).1, Matrix.one_mulVec]
    rw [← hv, pi_eq_sum_univ' ((A' ⊗ₖ C') *ᵥ (Tᵀ *ᵥ (B.val *ᵥ v))), Matrix.mulVec_sum]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single p.1 1, Pi.single p.2 1, ?_⟩)
    show _ = T' *ᵥ ab _ _
    rw [ab_single]
  · simp only [LinearMap.mk₂_apply]
    rw [Matrix.mulVec_mulVec, fN, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, kron_ab, kron_ab, Matrix.one_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_add]
  · simp only [LinearMap.mk₂_apply]
    rw [Matrix.mulVec_mulVec, fρ, ← Matrix.mulVec_mulVec, kron_ab]

end ArtinGaloisProofs.FunctionalEquationOperations
end
