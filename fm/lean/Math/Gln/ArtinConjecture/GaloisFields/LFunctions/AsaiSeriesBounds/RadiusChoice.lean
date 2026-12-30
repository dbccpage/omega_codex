import Mathlib.Analysis.Complex.AbsMax
set_option autoImplicit false
open Complex Metric Set Filter Topology
noncomputable section
namespace ArtinGaloisProofs.a12_s3a

theorem norm_le_of_forall_mem_sphere {f : ℂ → ℂ} {u₀ : ℂ} {r : ℝ} (hr : 0 < r) (hf : ∀ u ∈ closedBall u₀ r, DifferentiableAt ℂ f u)
    {C : ℝ} (hC : ∀ u ∈ sphere u₀ r, ‖f u‖ ≤ C) : ‖f u₀‖ ≤ C := by
  have hd : DiffContOnCl ℂ f (ball u₀ r) := by
    refine ⟨fun u hu => (hf u (ball_subset_closedBall hu)).differentiableWithinAt, ?_⟩
    rw [closure_ball u₀ hr.ne']
    exact fun u hu => (hf u hu).continuousAt.continuousWithinAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · rw [frontier_ball u₀ hr.ne']; exact hC
  · exact subset_closure (mem_ball_self hr)

theorem radius_choice (J : ℕ) (Z : Finset ℂ) (hZ : Z.card ≤ J) (u₀ : ℂ) (a s : ℝ) (hs : 0 < s) :
    ∃ i : ℕ, i ≤ J ∧ ∀ z ∈ Z, s / 3 ≤ |‖z - u₀‖ - (a + i * s)| := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  choose! f hfZ hf using hcon
  have hinj : Set.InjOn f (Finset.range (J + 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i ≤ J := by simp at hi; omega
    have hj' : j ≤ J := by simp at hj; omega
    have h1 := hf i hi'
    have h2 := hf j hj'
    rw [hij] at h1
    have h3 : |((i : ℝ) - j) * s| < 2 * s / 3 := by
      have := abs_sub_lt_iff.mp h1; have := abs_sub_lt_iff.mp h2
      rw [abs_lt]; constructor <;> nlinarith
    rw [abs_mul, abs_of_pos hs] at h3
    have h4 : |(i : ℝ) - j| < 1 := by
      by_contra h; replace h := not_lt.mp h; nlinarith
    rw [abs_lt] at h4
    have h5 : (i : ℝ) < j + 1 := by linarith
    have h6 : (j : ℝ) < i + 1 := by linarith
    have : i < j + 1 := by exact_mod_cast h5
    have : j < i + 1 := by exact_mod_cast h6
    omega
  have hc := Finset.card_le_card_of_injOn f (by intro i hi; exact hfZ i (by simp at hi; omega)) hinj
  simp at hc
  omega

end ArtinGaloisProofs.a12_s3a
