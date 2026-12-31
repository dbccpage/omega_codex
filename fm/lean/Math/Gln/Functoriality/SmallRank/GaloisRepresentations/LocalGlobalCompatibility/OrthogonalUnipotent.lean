import Mathlib
open Matrix
namespace AutomorphyLifting.MonodromyCompatibility.SquareZeroIsometryTrivial
variable {F : Type*} [Field F]
theorem rank_le_one {M : Matrix (Fin 3) (Fin 3) F} (hM2 : M * M = 0) :
    Module.finrank F (LinearMap.range M.mulVecLin) ≤ 1 := by
  have hle : LinearMap.range M.mulVecLin ≤ LinearMap.ker M.mulVecLin := by
    rintro _ ⟨y, rfl⟩
    simp [Matrix.mulVec_mulVec, hM2]
  have h1 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  have h2 := Submodule.finrank_mono hle
  simp only [Module.finrank_fin_fun] at h1
  omega
theorem iso_trivial {J M : Matrix (Fin 3) (Fin 3) F} (h2 : (2 : F) ≠ 0) (hJ : Jᵀ = J) (hdet : J.det ≠ 0)
    (hM2 : M * M = 0) (hiso : (1 + M)ᵀ * J * (1 + M) = J) : M = 0 := by
  have e1 : Mᵀ * J + J * M + Mᵀ * J * M = 0 := by
    have h := hiso
    simp only [transpose_add, transpose_one, add_mul, mul_add, one_mul, mul_one] at h
    have : J + Mᵀ * J + (J * M + Mᵀ * J * M) = J + (Mᵀ * J + J * M + Mᵀ * J * M) := by abel
    rw [this] at h
    simpa using h
  have e2 : Mᵀ * J * M = 0 := by
    have := congrArg (· * M) e1
    simp only [add_mul, Matrix.mul_assoc, hM2, Matrix.mul_zero, add_zero, zero_mul] at this
    simpa [Matrix.mul_assoc] using this
  have e3 : Mᵀ * J = -(J * M) := by
    rw [e2, add_zero] at e1; exact eq_neg_of_add_eq_zero_left e1
  by_contra hM
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → F, M *ᵥ v ≠ 0 := by
    by_contra h; push_neg at h
    exact hM (by ext i j; simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i)
  set u := M *ᵥ v with hu
  have hspan : ∀ y, ∃ α : F, M *ᵥ y = α • u := by
    intro y
    have hr := rank_le_one hM2
    have hu_mem : u ∈ LinearMap.range M.mulVecLin := ⟨v, rfl⟩
    have hsp : (Submodule.span F {u}) = LinearMap.range M.mulVecLin := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact (Submodule.span_singleton_le_iff_mem _ _).2 hu_mem
      · rw [finrank_span_singleton hv]; exact hr
    have : M *ᵥ y ∈ Submodule.span F {u} := hsp ▸ ⟨y, rfl⟩
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨α, hα.symm⟩
  have skew : ∀ x y : Fin 3 → F, (M *ᵥ x) ⬝ᵥ (J *ᵥ y) = -(x ⬝ᵥ (J *ᵥ (M *ᵥ y))) := by
    intro x y
    rw [Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.mulVec_mulVec, ← dotProduct_neg, ← Matrix.neg_mulVec, ← e3, dotProduct_comm]
  have symm : ∀ x y : Fin 3 → F, x ⬝ᵥ (J *ᵥ y) = y ⬝ᵥ (J *ᵥ x) := by
    intro x y
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hJ, dotProduct_comm]
  have hvu : v ⬝ᵥ (J *ᵥ u) = 0 := by
    have a := skew v v
    rw [← hu, symm u v] at a
    have : (2 : F) * (v ⬝ᵥ (J *ᵥ u)) = 0 := by rw [two_mul]; nth_rewrite 1 [a]; ring
    exact (mul_eq_zero.1 this).resolve_left h2
  have rad : ∀ y, u ⬝ᵥ (J *ᵥ y) = 0 := by
    intro y
    obtain ⟨α, hα⟩ := hspan y
    rw [hu, skew v y, hα, Matrix.mulVec_smul, dotProduct_smul, hvu, smul_zero, neg_zero]
  have hJu : J *ᵥ u = 0 := by
    ext i
    have := rad (Pi.single i 1)
    rw [symm u] at this
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  exact hv (Matrix.eq_zero_of_mulVec_eq_zero hdet hJu)
end AutomorphyLifting.MonodromyCompatibility.SquareZeroIsometryTrivial
