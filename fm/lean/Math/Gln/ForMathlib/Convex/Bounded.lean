import Gln.ForMathlib.Compatibility02.Lemmas

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}

theorem ConvexOn.apply_add_eq_of_le_on_line (hf : ConvexOn ℝ Set.univ f) {v : E} {M c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ M + t * c) (x : E) : f (x + v) = f x + c := by
  suffices le : ∀ v c, (∀ t : ℝ, f (t • v) ≤ M + t * c) → ∀ x, f (x + v) ≤ f x + c from
    (le v c line x).antisymm (by simpa using le (-v) (-c) (by simpa using line <| -·) (x + v))
  intro v c line x
  have mean (s : ℝ) (hs : s ∈ Set.Ioo 0 2⁻¹) :
      f (x + v) ≤ (1 - 2 * s) * f x + s * f ((2 : ℝ) • x) + (s * M + c) := by
    let w := ![1 - 2 * s, s, s]
    let p := ![x, (2 : ℝ) • x, s⁻¹ • v]
    have point : ∑ i, w i • p i = x + v := by
      simp [w, p, Fin.sum_univ_three, hs.1.ne']
      module
    have jensen : f (∑ i, w i • p i) ≤ ∑ i, w i * f (p i) := by
      apply hf.map_sum_le <;> simp [w, Fin.forall_fin_succ, Fin.sum_univ_three] <;> grind
    grw [← point, jensen, Fin.sum_univ_three, ← mul_inv_cancel_left₀ hs.1.ne' c, ← mul_add, ← line]
    · rfl
    · exact hs.1.le
  simpa using ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) mean
