import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.CongruenceBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section diag2
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem IdOut.mono {T T' : Finset ι} (h : T' ⊆ T) {U : Matrix ι ι K} (hU : IdOut T' U) : IdOut T U := by
  rintro a b (ha | hb)
  · exact hU a b (Or.inl fun e => ha (h e))
  · exact hU a b (Or.inr fun e => hb (h e))

def nE (i : ι) (B : Matrix ι ι K) : Matrix ι ι K := Matrix.of fun k l => if l = i ∧ k ≠ i then -(B k i / B i i) else 0

theorem nE_sq (i : ι) (B : Matrix ι ι K) : nE i B * nE i B = 0 := by
  ext a b
  simp only [Matrix.mul_apply, nE, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

theorem nE_row (i : ι) (B : Matrix ι ι K) (l : ι) : nE i B i l = 0 := by simp [nE]

theorem elim_mul (i : ι) (B : Matrix ι ι K) : (1 + nE i B) * (1 - nE i B) = 1 := by
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, nE_sq]; abel

theorem elim_int {i : ι} {B : Matrix ι ι K} (hp : ∀ a b, ‖B a b‖ ≤ ‖B i i‖) :
    Int (1 + nE i B) ∧ Int (1 - nE i B) := by
  have hN : ∀ a b, ‖nE i B a b‖ ≤ 1 := fun a b => by
    simp only [nE, Matrix.of_apply]
    split_ifs with h
    · rw [norm_neg, norm_div]
      exact div_le_one_of_le₀ (hp a i) (norm_nonneg _)
    · simp
  have h1 : ∀ a b, ‖(1 : Matrix ι ι K) a b‖ ≤ 1 := Int.one
  constructor
  · intro a b
    rw [Matrix.add_apply]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 a b) (hN a b))
  · intro a b
    rw [Matrix.sub_apply, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h1 a b) (by rw [norm_neg]; exact hN a b))

theorem idOut_one_add_nE_and_one_sub_nE {T : Finset ι} {i : ι} {B : Matrix ι ι K} (hiT : i ∈ T) (hB : Supp T B) :
    IdOut T (1 + nE i B) ∧ IdOut T (1 - nE i B) := by
  have h : ∀ a b, (a ∉ T ∨ b ∉ T) → nE i B a b = 0 := by
    rintro a b hab
    simp only [nE, Matrix.of_apply]
    split_ifs with h
    · rcases hab with ha | hb
      · rw [hB a i (Or.inl ha), zero_div, neg_zero]
      · exact absurd (h.1 ▸ hiT) hb
    · rfl
  exact ⟨fun a b hab => by rw [Matrix.add_apply, h a b hab, add_zero],
    fun a b hab => by rw [Matrix.sub_apply, h a b hab, sub_zero]⟩

theorem elim_blk {s : ι → Bool} {i : ι} {B : Matrix ι ι K} (hB : Blk s B) :
    Blk s (1 + nE i B) ∧ Blk s (1 - nE i B) := by
  have h : ∀ a b, s a ≠ s b → nE i B a b = 0 := by
    intro a b hab
    simp only [nE, Matrix.of_apply]
    split_ifs with h
    · rw [hB a i (h.1 ▸ hab), zero_div, neg_zero]
    · rfl
  exact ⟨fun a b hab => by rw [Matrix.add_apply, h a b hab, add_zero, Blk.one s a b hab],
    fun a b hab => by rw [Matrix.sub_apply, h a b hab, sub_zero, Blk.one s a b hab]⟩

theorem elim_col {i : ι} {B : Matrix ι ι K} (hi : B i i ≠ 0) {k : ι} (hk : k ≠ i) :
    (((1 : Matrix ι ι K) + nE i B) * B * (1 + nE i B)ᵀ : Matrix ι ι K) k i = 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Matrix.transpose_apply, Matrix.add_apply, nE_row, add_zero, Matrix.one_apply_eq, mul_one,
      Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single i]
    · simp only [nE, Matrix.of_apply, hk, ne_eq, not_false_eq_true, and_self, if_true]
      field_simp; ring
    · intro m _ hm; simp [nE, hm]
    · simp
  · intro l _ hl
    rw [Matrix.transpose_apply, Matrix.add_apply, nE_row, add_zero, Matrix.one_apply_ne (Ne.symm hl), mul_zero]
  · simp
end diag2
end ArtinGaloisProofs.SchurConjugationElimination
