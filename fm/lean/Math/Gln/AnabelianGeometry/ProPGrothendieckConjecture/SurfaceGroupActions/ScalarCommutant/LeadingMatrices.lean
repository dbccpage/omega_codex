import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Orthogonality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Deformations.DeterminantDerivative

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix PowerSeries
variable {F J : Type} [Field F] [Fintype J] [DecidableEq J] (β : J → Prop) (A : Subalgebra F F⟦X⟧) (x : X ∈ A) (θ : A →ₐ[F] F⟦X⟧) (P : NonUnitalSubalgebra F⟦X⟧ (Matrix J J F⟦X⟧))
def irL : NonUnitalSubalgebra F (Matrix J J F) where
  carrier := {M | ∃ (N : ℕ) (T : Matrix J J A), T.map θ ∈ P ∧ (∀ l k, β l → T l k = 0) ∧ ∀ l k, ∃ u, (T l k : F⟦X⟧) = X ^ N * u ∧ constantCoeff u = M l k}
  zero_mem' := ⟨0, 0, by rw [Matrix.map_zero _ (map_zero _)]; exact P.zero_mem, fun _ _ _ => rfl, fun _ _ => ⟨0, by simp, by simp⟩⟩
  add_mem' := fun ⟨N, T, a, b, c⟩ ⟨N', T', a', b', c'⟩ => ⟨N + N', (⟨X, x⟩ : A) ^ N' • T + (⟨X, x⟩ : A) ^ N • T', by
    convert (show _ ∈ P from add_mem (P.smul_mem (θ (⟨X, x⟩ ^ N')) a) (P.smul_mem (θ (⟨X, x⟩ ^ N)) a')) using 1
    ext1 l k; simp, fun l k h => by simp [b l k h, b' l k h], fun l k => by
    obtain ⟨u, e, f⟩ := c l k
    obtain ⟨u', e', f'⟩ := c' l k
    exact ⟨u + u', by simp [e, e']; ring, by simp [f, f']⟩⟩
  smul_mem' s _ := fun ⟨N, T, a, b, c⟩ => ⟨N, s • T, by
    convert (show _ ∈ P from P.smul_mem (C s) a) using 1
    ext1 l k; simp [smul_eq_C_mul], fun l k h => by simp [b l k h], fun l k => by
    obtain ⟨u, e, f⟩ := c l k
    exact ⟨s • u, by simp [e], by simp [f, smul_eq_C_mul]⟩⟩
  mul_mem' := fun ⟨N, T, a, b, c⟩ ⟨N', T', a', b', c'⟩ => ⟨N + N', T * T', by rw [Matrix.map_mul]; exact P.mul_mem a a', fun l k h => by simp [mul_apply, b l _ h], fun l k => by
    choose u e f using c
    choose u' e' f' using c'
    refine ⟨∑ j, u l j * u' j k, ?_, by simp [f, f', mul_apply]⟩
    simp only [mul_apply, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, e, e', Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring⟩
omit [DecidableEq J] in
theorem leading_matrix_row_eq_zero {M} (h : M ∈ irL β A x θ P) (l k) (b : β l) : M l k = 0 := by
  obtain ⟨N, T, -, a, c⟩ := h
  obtain ⟨u, e, f⟩ := c l k
  rw [a l k b] at e
  rw [← f, (mul_eq_zero.1 e.symm).resolve_left (pow_ne_zero _ X_ne_zero), map_zero]
theorem exists_ne_zero_smul_mem_of_single_mem (i : Function.Injective θ) (h : ∀ l k, ¬ β l → single l k 1 ∈ irL β A x θ P) (B : Matrix J J F⟦X⟧) (b : ∀ l k, β l → B l k = 0) : ∃ s : F⟦X⟧, s ≠ 0 ∧ s • B ∈ P := by
  classical
  choose N T a c u e f using fun j : {l // ¬ β l} × J => h j.1 j.2 j.1.2
  let G : Matrix ({l // ¬ β l} × J) ({l // ¬ β l} × J) A := of fun j m => T j m.1 m.2
  have d : (A.val.mapMatrix G).det ≠ 0 := SurfaceGroupOuterActions.B.det_ne_zero_of_scaled_of_map_det_ne_zero constantCoeff (U := of fun j m => u j m.1 m.2) (V := 1) (a := fun j => X ^ N j) (b := 1) (fun _ => pow_ne_zero _ X_ne_zero)
    (fun _ => one_ne_zero) (fun j m => ⟨by simp [G, e], by simp [f, single_apply, one_apply, Prod.ext_iff, Subtype.ext_iff]⟩) (by simp)
  refine ⟨(θ.mapMatrix G).det, fun z => d ?_, ?_⟩
  · rw [← AlgHom.map_det] at z ⊢
    rw [i (z.trans (map_zero θ).symm), map_zero]
  let v := (fun m : {l // ¬ β l} × J => B m.1 m.2) ᵥ* adjugate (θ.mapMatrix G)
  convert sum_mem (S := P) (t := Finset.univ) fun j _ => P.smul_mem (v j) (a j) using 1
  ext1 l k
  by_cases q : β l
  · simp [Matrix.sum_apply, b l k q, c _ l k q]
  · have := congrFun (vecMul_vecMul (fun m : {l // ¬ β l} × J => B m.1 m.2) (adjugate (θ.mapMatrix G)) (θ.mapMatrix G)) (⟨l, q⟩, k)
    rw [adjugate_mul, vecMul_smul, vecMul_one] at this
    simpa [Matrix.sum_apply, v, vecMul, dotProduct, G] using this.symm
end ProPGrothendieck.SurfaceGroupOuterActions.K
