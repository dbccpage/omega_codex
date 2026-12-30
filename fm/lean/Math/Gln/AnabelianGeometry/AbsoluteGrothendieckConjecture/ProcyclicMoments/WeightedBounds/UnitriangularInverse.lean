import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.WeightedBounds.Statement

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.W
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tri_sum_le {ι : Type*} (s : Finset ι) (x : ι → ℂ_[p]) {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : ∀ l ∈ s, ‖x l‖ * a ≤ b) : ‖∑ l ∈ s, x l‖ * a ≤ b := by
  rcases ha.lt_or_eq with ha | ha
  · rw [← le_div_iff₀ ha]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (div_nonneg hb ha.le) ?_
    intro l hl; rw [le_div_iff₀ ha]; exact h l hl
  · rw [← ha, mul_zero]; exact hb

def IsWeightedBoundedMatrix {n : ℕ} (al : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℂ_[p]) : Prop :=
  ∀ i j, ‖M i j‖ * al i ≤ al j

theorem isWeightedBoundedMatrix_mul {n : ℕ} {al : Fin n → ℝ} (hal : ∀ i, 0 ≤ al i)
    {M M' : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsWeightedBoundedMatrix p al M) (h' : IsWeightedBoundedMatrix p al M') :
    IsWeightedBoundedMatrix p al (M * M') := by
  intro i j
  rw [Matrix.mul_apply]
  refine tri_sum_le p _ _ (hal i) (hal j) fun l _ => ?_
  rw [norm_mul]
  calc ‖M i l‖ * ‖M' l j‖ * al i = ‖M' l j‖ * (‖M i l‖ * al i) := by ring
    _ ≤ ‖M' l j‖ * al l := mul_le_mul_of_nonneg_left (h i l) (norm_nonneg _)
    _ = ‖M' l j‖ * al l := rfl
    _ ≤ al j := h' l j

theorem isWeightedBoundedMatrix_one {n : ℕ} {al : Fin n → ℝ} (hal : ∀ i, 0 ≤ al i) :
    IsWeightedBoundedMatrix p al (1 : Matrix (Fin n) (Fin n) ℂ_[p]) := by
  intro i j
  rw [Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp [hal j]

theorem isWeightedBoundedMatrix_pow {n : ℕ} {al : Fin n → ℝ} (hal : ∀ i, 0 ≤ al i)
    {M : Matrix (Fin n) (Fin n) ℂ_[p]} (h : IsWeightedBoundedMatrix p al M) (k : ℕ) : IsWeightedBoundedMatrix p al (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact isWeightedBoundedMatrix_one p hal
  | succ k ih => rw [pow_succ]; exact isWeightedBoundedMatrix_mul p hal ih h

theorem unitriangularInverseBound_holds : UnitriangularInverseBound p := by
  intro n A al hA hd hal hb
  set N : Matrix (Fin n) (Fin n) ℂ_[p] := 1 - A with hN
  have hLowerBlockUnipotentMaximalIdeal : ∀ l j : Fin n, (j : ℕ) ≤ l → N l j = 0 := by
    intro l j hjl
    rcases hjl.lt_or_eq with hlt | heq
    · have h1 : A l j = 0 := hA (show j < l from hlt)
      have h2 : l ≠ j := fun e => by rw [e] at hlt; exact lt_irrefl _ hlt
      simp [hN, Matrix.sub_apply, Matrix.one_apply, h1, h2]
    · have e : j = l := Fin.ext heq
      subst e
      simp [hN, Matrix.sub_apply, hd]
  have hNz : ∀ k (i j : Fin n), (N ^ k) i j ≠ 0 → (i : ℕ) + k ≤ j := by
    intro k
    induction k with
    | zero =>
      intro i j h
      rw [pow_zero, Matrix.one_apply] at h
      split_ifs at h with e
      · subst e; simp
      · exact absurd rfl h
    | succ k ih =>
      intro i j h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, _, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih i l (left_ne_zero_of_mul hl)
      have h2 : N l j ≠ 0 := right_ne_zero_of_mul hl
      have h3 : (l : ℕ) < j := by
        by_contra hc; push_neg at hc; exact h2 (hLowerBlockUnipotentMaximalIdeal l j hc)
      omega
  have hNn : N ^ n = 0 := by
    ext i j
    by_contra h
    have := hNz n i j h
    have := j.isLt
    simp only [Matrix.zero_apply] at *
    omega
  have hNg : IsWeightedBoundedMatrix p al N := by
    intro i j
    by_cases e : i = j
    · subst e; rw [hLowerBlockUnipotentMaximalIdeal i i le_rfl, norm_zero, zero_mul]; exact hal i
    · have : N i j = -A i j := by simp [hN, Matrix.sub_apply, Matrix.one_apply, e]
      rw [this, norm_neg]; exact hb i j
  have hinv : A⁻¹ = ∑ k ∈ Finset.range n, N ^ k := by
    apply Matrix.inv_eq_right_inv
    have hA' : A = 1 - N := by simp [hN]
    rw [hA', mul_neg_geom_sum, hNn, sub_zero]
  intro i j
  rw [hinv, Matrix.sum_apply]
  exact tri_sum_le p _ _ (hal i) (hal j) fun k _ => isWeightedBoundedMatrix_pow p hal hNg k i j

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.W
