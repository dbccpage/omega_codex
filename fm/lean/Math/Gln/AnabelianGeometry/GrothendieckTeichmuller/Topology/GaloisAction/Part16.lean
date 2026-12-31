import Gln.AnabelianGeometry.GrothendieckTeichmuller.Statements.GaloisAction.Topology

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
open Polynomial

section
variable {I : Type} (A : Set I) (b : PlaneConfiguration I) (c : ℂ) (h : I → ℂ[X])

theorem exists_collision_of_not_injective (hA : ∀ i ∈ A, h i = C c + C (b.1 i - c) * X)
    (hN : ∀ i ∉ A, h i = C (b.1 i)) (s : ℂ) (hs : ¬ Function.Injective fun i => (h i).eval s)
    (h0 : s ≠ 0) : ∃ i ∈ A, ∃ j ∉ A, (b.1 i - c) * s = b.1 j - c := by
  by_contra hne
  push Not at hne
  apply hs
  intro i j hij
  simp only at hij
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
  · have e1 : (h i).eval s = c + (b.1 i - c) * s := by rw [hA i hi]; simp
    have e2 : (h j).eval s = c + (b.1 j - c) * s := by rw [hA j hj]; simp
    rw [e1, e2] at hij
    have : (b.1 i - b.1 j) * s = 0 := by linear_combination hij
    rcases mul_eq_zero.1 this with h1 | h1
    · exact b.2 (sub_eq_zero.1 h1)
    · exact absurd h1 h0
  · have e1 : (h i).eval s = c + (b.1 i - c) * s := by rw [hA i hi]; simp
    have e2 : (h j).eval s = b.1 j := by rw [hN j hj]; simp
    rw [e1, e2] at hij
    exact absurd (by linear_combination hij) (hne i hi j hj)
  · have e1 : (h i).eval s = b.1 i := by rw [hN i hi]; simp
    have e2 : (h j).eval s = c + (b.1 j - c) * s := by rw [hA j hj]; simp
    rw [e1, e2] at hij
    exact absurd (by linear_combination -hij) (hne j hj i hi)
  · have e1 : (h i).eval s = b.1 i := by rw [hN i hi]; simp
    have e2 : (h j).eval s = b.1 j := by rw [hN j hj]; simp
    rw [e1, e2] at hij
    exact b.2 hij

theorem lt_norm_of_not_injective_eval (hA : ∀ i ∈ A, h i = C c + C (b.1 i - c) * X)
    (hN : ∀ i ∉ A, h i = C (b.1 i)) (ρ : ℝ)
    (H : ∀ i ∈ A, ∀ j ∉ A, ‖b.1 i - c‖ * ρ < ‖b.1 j - c‖)
    (s : ℂ) (hs : ¬ Function.Injective fun i => (h i).eval s) (h0 : s ≠ 0) : ρ < ‖s‖ := by
  obtain ⟨i, hi, j, hj, e⟩ := exists_collision_of_not_injective A b c h hA hN s hs h0
  by_contra hle
  push Not at hle
  have h1 : ‖b.1 j - c‖ = ‖b.1 i - c‖ * ‖s‖ := by rw [← e, norm_mul]
  have h2 : ‖b.1 i - c‖ * ‖s‖ ≤ ‖b.1 i - c‖ * ρ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  linarith [H i hi j hj]

theorem finite_collision_parameters [Finite I] (hb : ∀ i ∉ A, b.1 i ≠ c) (hA : ∀ i ∈ A, h i = C c + C (b.1 i - c) * X)
    (hN : ∀ i ∉ A, h i = C (b.1 i)) :
    ({0} ∪ {z | ¬ Function.Injective fun i => (h i).eval z} : Set ℂ).Finite := by
  apply ((Set.finite_range (fun p : I × I => (b.1 p.2 - c) / (b.1 p.1 - c))).insert 0).subset
  rintro s (hs | hs)
  · exact Or.inl hs
  · by_cases h0 : s = 0
    · exact Or.inl h0
    · right
      obtain ⟨i, hi, j, hj, e⟩ := exists_collision_of_not_injective A b c h hA hN s hs h0
      have hne : b.1 i - c ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at e
        exact hb j hj (sub_eq_zero.1 e.symm)
      refine ⟨(i, j), ?_⟩
      show (b.1 j - c) / (b.1 i - c) = s
      rw [← e, mul_div_cancel_left₀ _ hne]
end

theorem norm_circleExp (u : ℝ) : ‖ex u‖ = 1 := by
  unfold ex
  have : (2 * Real.pi * Complex.I * u : ℂ) = ((2 * Real.pi * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

def CircleLoopThrough {S : Set ℂ} (z : Lf S) (hz : ∀ s ∈ S, ‖s‖ ≠ ‖z.1‖) : Path z z where
  toFun u := ⟨ex (u : ℝ) * z.1, fun hm => hz _ hm (by rw [norm_mul, norm_circleExp, one_mul])⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold ex
    exact (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_subtype_val))).mul continuous_const
  source' := by apply Subtype.ext; simp [ex]
  target' := by apply Subtype.ext; simp [ex, Complex.exp_two_pi_mul_I]

theorem circleLoopThrough_val {S : Set ℂ} (z : Lf S) (hz : ∀ s ∈ S, ‖s‖ ≠ ‖z.1‖) (u : unitInterval) :
    ((CircleLoopThrough z hz) u).1 = ex (u : ℝ) * z.1 := rfl

end PadicSections.GrothendieckTeichmullerTheory.GaloisActionOnCovers
