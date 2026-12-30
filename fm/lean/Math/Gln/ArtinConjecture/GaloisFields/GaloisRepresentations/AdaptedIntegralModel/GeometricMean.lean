import Mathlib
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section norms
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

def Int (M : Matrix ι ι K) : Prop := ∀ i j, ‖M i j‖ ≤ 1
def IsNearIdentity (M : Matrix ι ι K) : Prop := ∀ i j, ‖(M - 1) i j‖ < 1

theorem sum_lt {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  obtain ⟨i, hi, h1⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
  exact h1.trans_lt (h i hi)

theorem sum_le {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, ‖f i‖ ≤ 1) : ‖∑ i ∈ s, f i‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one h

theorem Int.mul {M N : Matrix ι ι K} (hM : Int M) (hN : Int N) : Int (M * N) := fun i j => by
  rw [Matrix.mul_apply]
  exact sum_le fun k _ => by rw [norm_mul]; exact mul_le_one₀ (hM i k) (norm_nonneg _) (hN k j)

theorem Int.one : Int (1 : Matrix ι ι K) := fun i j => by
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem small_mul {M N : Matrix ι ι K} (hM : Int M) (hN : ∀ i j, ‖N i j‖ < 1) : ∀ i j, ‖(M * N) i j‖ < 1 :=
  fun i j => by
    rw [Matrix.mul_apply]
    exact sum_lt fun k _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hM i k)).trans_lt (hN k j)
theorem mul_small {M N : Matrix ι ι K} (hM : ∀ i j, ‖M i j‖ < 1) (hN : Int N) : ∀ i j, ‖(M * N) i j‖ < 1 :=
  fun i j => by
    rw [Matrix.mul_apply]
    exact sum_lt fun k _ => by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hN k j)).trans_lt (hM i k)

theorem IsNearIdentity.int {M : Matrix ι ι K} (h : IsNearIdentity M) : Int M := fun i j => by
  have := h i j
  have e : M i j = (M - 1) i j + (1 : Matrix ι ι K) i j := by simp
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le this.le (Int.one i j))

theorem IsNearIdentity.conj {U V M : Matrix ι ι K} (hU : Int U) (hV : Int V) (hUV : U * V = 1) (hM : IsNearIdentity M) :
    IsNearIdentity (U * M * V) := by
  have e : U * M * V - 1 = U * ((M - 1) * V) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hUV, Matrix.mul_assoc]
  intro i j
  rw [e]
  exact small_mul hU (mul_small hM hV) i j

theorem IsNearIdentity.mul {M N : Matrix ι ι K} (hM : IsNearIdentity M) (hN : IsNearIdentity N) : IsNearIdentity (M * N) := by
  have e : M * N - 1 = (M - 1) * N + (N - 1) := by
    rw [Matrix.sub_mul, Matrix.one_mul]; abel
  intro i j
  rw [e, Matrix.add_apply]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (mul_small hM hN.int i j) (hN i j))

theorem geo {M : Matrix ι ι K} {d e : ι → K} (he : ∀ i, e i ≠ 0)
    (hde : ∀ i, ‖e i‖ ^ 2 = ‖d i‖) (h1 : IsNearIdentity M)
    (h2 : IsNearIdentity (Matrix.diagonal (fun i => (d i)⁻¹) * M * Matrix.diagonal d)) :
    IsNearIdentity (Matrix.diagonal (fun i => (e i)⁻¹) * M * Matrix.diagonal e) := by
  intro i j
  have a1 := h1 i j
  have a2 := h2 i j
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at a1 a2 ⊢
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.one_apply_eq] at a1 a2 ⊢
    rwa [mul_comm, ← mul_assoc, mul_inv_cancel₀ (he i), one_mul]
  · simp only [Matrix.one_apply_ne hij, sub_zero] at a1 a2 ⊢
    have key : ‖(e i)⁻¹ * M i j * e j‖ ^ 2 = ‖M i j‖ * ‖(d i)⁻¹ * M i j * d j‖ := by
      simp only [norm_mul, norm_inv, mul_pow, inv_pow, hde]; ring
    have : ‖(e i)⁻¹ * M i j * e j‖ ^ 2 < 1 := by
      rw [key]; exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) a1 a2.le
    nlinarith [norm_nonneg ((e i)⁻¹ * M i j * e j)]
end norms
end ArtinGaloisProofs.SchurConjugationElimination
