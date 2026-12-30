import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.FactorizationMeasure
set_option autoImplicit false
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitUnipotentCoordinates

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}
variable (Q : QS G) (n r : ℕ)

theorem y_mid (a : QL.InertMiddleCoordinates n r → Q.x.K) (b b' : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (h : r ≤ i.val ∧ j.val < n - r) :
    Q.splitLocalYElement n r a b i j = Q.splitLocalYElement n r a b' i j := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem y_out (a a' : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (h : ¬ (r ≤ i.val ∧ j.val < n - r)) :
    Q.splitLocalYElement n r a b i j = Q.splitLocalYElement n r a' b i j := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem y_f (a : QL.InertMiddleCoordinates n r → Q.x.K) (b b' : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n)
    (hb : ∀ h, b ⟨(i, j), h⟩ = b' ⟨(i, j), h⟩) : Q.splitLocalYElement n r a b i j = Q.splitLocalYElement n r a b' i j := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs <;> first | rfl | exact hb _

theorem splitLocalYElement_apply_congr (a a' : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n)
    (ha : ∀ h, a ⟨(i, j), h⟩ = a' ⟨(i, j), h⟩) : Q.splitLocalYElement n r a b i j = Q.splitLocalYElement n r a' b i j := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs <;> first | rfl | exact ha _

theorem y_diag (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i : Fin n) : Q.splitLocalYElement n r a b i i = 1 := by
  simp [QS.splitLocalYElement]

theorem y_low (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (h : j.val < i.val) :
    Q.splitLocalYElement n r a b i j = 0 := by
  have h1 : i ≠ j := fun e => by rw [e] at h; omega
  have h2 : ¬ i < j := fun e => by rw [Fin.lt_def] at e; omega
  simp [QS.splitLocalYElement, h1, h2]

theorem y_zero (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n)
    (h : j.val < i.val ∨ (i.val < j.val ∧ (j.val < r ∨ n - r ≤ i.val))) : Q.splitLocalYElement n r a b i j = 0 := by
  rcases h with h | ⟨h, h'⟩
  · exact y_low Q n r a b i j h
  · have h1 : i ≠ j := fun e => by rw [e] at h; omega
    have h2 : ¬ (i < j ∧ ¬ j.val < r ∧ ¬ n - r ≤ i.val) := fun e => by omega
    simp only [QS.splitLocalYElement, Matrix.of_apply, h1, if_false, dif_neg h2]

theorem P_supp (a : QL.InertMiddleCoordinates n r → Q.x.K) (i j : Fin n) (h : ¬ (r ≤ i.val ∧ i.val < j.val ∧ j.val < n - r)) :
    Q.splitLocalYElement n r a 0 i j = if i = j then 1 else 0 := by
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs with h1 h2 h3 <;> first | rfl | simp | (exfalso; rw [Fin.lt_def] at h2; omega)

theorem det_y (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) : (Q.splitLocalYElement n r a b).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (fun i j (hij : j < i) => y_low Q n r a b i j hij)]
  simp [y_diag]

def MiddleUnipotentInverse (m : QL.InertMiddleCoordinates n r → Q.x.K) : Matrix (Fin n) (Fin n) Q.x.K := (Q.splitLocalYElement n r (-m) 0)⁻¹

theorem yU1_neg_mul_Pinv (m : QL.InertMiddleCoordinates n r → Q.x.K) : Q.splitLocalYElement n r (-m) 0 * MiddleUnipotentInverse Q n r m = 1 :=
  Matrix.mul_nonsing_inv _ (by rw [det_y]; exact isUnit_one)

theorem Pinv_mul_yU1_neg (m : QL.InertMiddleCoordinates n r → Q.x.K) : MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r (-m) 0 = 1 :=
  Matrix.nonsing_inv_mul _ (by rw [det_y]; exact isUnit_one)

theorem Pinv_apply_of_not_middle (m : QL.InertMiddleCoordinates n r → Q.x.K) : ∀ i j : Fin n, ¬ (r ≤ i.val ∧ i.val < j.val ∧ j.val < n - r) →
    MiddleUnipotentInverse Q n r m i j = if i = j then 1 else 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro j hij
    have e := congrFun (congrFun (yU1_neg_mul_Pinv Q n r m) i) j
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), y_diag, one_mul] at e
    have hz : ∑ x ∈ Finset.univ.erase i, Q.splitLocalYElement n r (-m) 0 i x * MiddleUnipotentInverse Q n r m x j = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxi : x ≠ i := Finset.ne_of_mem_erase hx
      by_cases hc : r ≤ i.val ∧ i.val < x.val ∧ x.val < n - r
      · have hxj : x ≠ j := fun e => hij (by rw [← e]; omega)
        rw [ih x (Fin.lt_def.2 hc.2.1) j (by omega), if_neg hxj, mul_zero]
      · rw [P_supp Q n r _ i x hc, if_neg hxi.symm, zero_mul]
    rw [hz, add_zero] at e
    rw [e, Matrix.one_apply]

theorem eq_or_middle_of_Pinv_ne_zero (m : QL.InertMiddleCoordinates n r → Q.x.K) (i x : Fin n) (h : MiddleUnipotentInverse Q n r m i x ≠ 0) :
    x = i ∨ (r ≤ i.val ∧ i.val < x.val ∧ x.val < n - r) := by
  by_contra hc
  push Not at hc
  apply h
  rw [Pinv_apply_of_not_middle Q n r m i x (fun h' => by have := hc.2; omega), if_neg hc.1.symm]

theorem Z_diag (m : QL.InertMiddleCoordinates n r → Q.x.K) (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i : Fin n) :
    (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r a b) i i = 1 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [Pinv_apply_of_not_middle Q n r m i i (by omega), if_pos rfl, y_diag, one_mul]
  · intro x _ hx
    by_cases h0 : MiddleUnipotentInverse Q n r m i x = 0
    · rw [h0, zero_mul]
    · rcases eq_or_middle_of_Pinv_ne_zero Q n r m i x h0 with h | h
      · exact absurd h hx
      · rw [y_low Q n r a b x i h.2.1, mul_zero]
  · simp

theorem Z_zero (m : QL.InertMiddleCoordinates n r → Q.x.K) (a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n)
    (h : j.val < i.val ∨ (i.val < j.val ∧ (j.val < r ∨ n - r ≤ i.val))) : (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r a b) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases h0 : MiddleUnipotentInverse Q n r m i x = 0
  · rw [h0, zero_mul]
  · rcases eq_or_middle_of_Pinv_ne_zero Q n r m i x h0 with h' | h'
    · subst h'; rw [y_zero Q n r a b x j h, mul_zero]
    · rw [y_low Q n r a b x j (by omega), mul_zero]

theorem repr (Z : Matrix (Fin n) (Fin n) Q.x.K) (h1 : ∀ i, Z i i = 1)
    (h0 : ∀ i j : Fin n, (j.val < i.val ∨ (i.val < j.val ∧ (j.val < r ∨ n - r ≤ i.val))) → Z i j = 0) :
    Q.splitLocalYElement n r (fun p => Z p.1.1 p.1.2) (fun p => Z p.1.1 p.1.2) = Z := by
  refine Matrix.ext fun i j => ?_
  simp only [QS.splitLocalYElement, Matrix.of_apply]
  split_ifs with e h2 h3
  · subst e; exact (h1 i).symm
  · rfl
  · rfl
  · symm; apply h0
    have := Fin.val_ne_of_ne e
    rw [Fin.lt_def] at h2
    omega

theorem middleUnipotentInverse_mul_apply_middle (m a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (hi : r ≤ i.val) (hj : j.val < n - r) :
    (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r a b) i j = (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r a 0) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : MiddleUnipotentInverse Q n r m i x = 0
  · rw [h0, zero_mul, zero_mul]
  · have : r ≤ x.val := by
      rcases eq_or_middle_of_Pinv_ne_zero Q n r m i x h0 with h | h
      · rw [h]; exact hi
      · omega
    rw [y_mid Q n r a b 0 x j ⟨this, hj⟩]

theorem middleUnipotentInverse_mul_apply_outer (m a : QL.InertMiddleCoordinates n r → Q.x.K) (b : QL.OffBlockIndex n r → Q.x.K) (i j : Fin n) (h : ¬ (r ≤ i.val ∧ j.val < n - r)) :
    (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r a b) i j = (MiddleUnipotentInverse Q n r m * Q.splitLocalYElement n r 0 b) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h0 : MiddleUnipotentInverse Q n r m i x = 0
  · rw [h0, zero_mul, zero_mul]
  · have : ¬ (r ≤ x.val ∧ j.val < n - r) := by
      rcases eq_or_middle_of_Pinv_ne_zero Q n r m i x h0 with h' | h'
      · rw [h']; exact h
      · omega
    rw [y_out Q n r a 0 b x j this]

end ArtinGaloisProofs.SplitUnipotentCoordinates
