import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.GeometricMean
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section diag
variable {K : Type} [NormedField K] [IsUltrametricDist K] {ι : Type} [Fintype ι] [DecidableEq ι]

def IdOut (T : Finset ι) (U : Matrix ι ι K) : Prop := ∀ a b, (a ∉ T ∨ b ∉ T) → U a b = (1 : Matrix ι ι K) a b
def Supp (T : Finset ι) (A : Matrix ι ι K) : Prop := ∀ a b, (a ∉ T ∨ b ∉ T) → A a b = 0
def Blk (s : ι → Bool) (U : Matrix ι ι K) : Prop := ∀ a b, s a ≠ s b → U a b = 0

theorem IdOut.one (T : Finset ι) : IdOut T (1 : Matrix ι ι K) := fun _ _ _ => rfl

theorem IdOut.row {T : Finset ι} {U : Matrix ι ι K} (h : IdOut T U) {a : ι} (ha : a ∉ T) (b : ι) :
    U a b = (1 : Matrix ι ι K) a b := h a b (Or.inl ha)

theorem IdOut.mul {T : Finset ι} {U V : Matrix ι ι K} (hU : IdOut T U) (hV : IdOut T V) : IdOut T (U * V) := by
  rintro a b (ha | hb)
  · rw [Matrix.mul_apply]
    simp_rw [hU a _ (Or.inl ha)]
    rw [← Matrix.mul_apply, Matrix.one_mul, hV a b (Or.inl ha)]
  · rw [Matrix.mul_apply]
    simp_rw [hV _ b (Or.inr hb)]
    rw [← Matrix.mul_apply, Matrix.mul_one, hU a b (Or.inr hb)]

theorem Blk.mul {s : ι → Bool} {U V : Matrix ι ι K} (hU : Blk s U) (hV : Blk s V) : Blk s (U * V) := by
  intro a b hab
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : s a = s k
  · rw [hV k b (h ▸ hab), mul_zero]
  · rw [hU a k h, zero_mul]

theorem Blk.one (s : ι → Bool) : Blk s (1 : Matrix ι ι K) := fun a b h => by
  rw [Matrix.one_apply_ne fun e => h (by rw [e])]

theorem Blk.transpose {s : ι → Bool} {U : Matrix ι ι K} (hU : Blk s U) : Blk s Uᵀ := fun a b h =>
  hU b a (Ne.symm h)

theorem Supp.conj {T : Finset ι} {U A : Matrix ι ι K} (hU : IdOut T U) (hA : Supp T A) :
    Supp T (U * A * Uᵀ) := by
  rintro a b (ha | hb)
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [hU a _ (Or.inl ha)]
    rw [← Matrix.mul_apply, Matrix.one_mul, hA a l (Or.inl ha), zero_mul]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [Matrix.transpose_apply, hU b l (Or.inl hb)]
    by_cases e : b = l
    · subst e
      rw [Matrix.one_apply_eq, mul_one, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun k _ => by rw [hA k b (Or.inr hb), mul_zero]
    · rw [Matrix.one_apply_ne e, mul_zero]

theorem bd_sum {s : Finset ι} {f : ι → K} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc h

theorem bd_conj {U A : Matrix ι ι K} {c : ℝ} (hc : 0 ≤ c) (hU : Int U) (hA : ∀ a b, ‖A a b‖ ≤ c) :
    ∀ a b, ‖(U * A * Uᵀ) a b‖ ≤ c := fun a b => by
  rw [Matrix.mul_apply]
  refine bd_sum hc fun l _ => ?_
  rw [Matrix.mul_apply, norm_mul]
  have h1 : ‖∑ k, U a k * A k l‖ ≤ c := bd_sum hc fun k _ => by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hU a k)).trans (hA k l)
  calc _ ≤ c * 1 := mul_le_mul h1 (hU b l) (norm_nonneg _) hc
    _ = c := mul_one c
end diag
end ArtinGaloisProofs.SchurConjugationElimination
