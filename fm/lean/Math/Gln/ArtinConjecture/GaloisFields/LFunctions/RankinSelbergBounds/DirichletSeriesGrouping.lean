import Mathlib
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.a4d

def grp {ι : Type} (c : ι → ℝ) (N : ι → ℕ) (m : ℕ) : ℝ := ∑' x, if N x = m then c x else 0

lemma grp_nonneg {ι : Type} (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (N : ι → ℕ) (m : ℕ) : 0 ≤ grp c N m :=
  tsum_nonneg fun x => by split_ifs <;> simp [hc x]

lemma grp_eq_zero {ι : Type} (c : ι → ℝ) (N : ι → ℕ) (m : ℕ) (h : ∀ x, N x ≠ m) : grp c N m = 0 := by
  unfold grp; simp [h]

lemma fiber_eq {ι : Type} {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α]
    (f : ι → α) (N : ι → ℕ) (m : ℕ) :
    ∑' b : N ⁻¹' {m}, f b = ∑' x, if N x = m then f x else 0 := by
  rw [tsum_subtype (N ⁻¹' {m}) f]
  congr 1; ext x
  simp [Set.indicator, Set.mem_preimage]

lemma regroup {ι : Type} (c : ι → ℝ) (hc : ∀ x, 0 ≤ c x) (N : ι → ℕ) (hN : ∀ x, 0 < N x)
    (z : ℂ) (hs : Summable fun x => c x * (N x : ℝ) ^ (-z.re)) :
    Summable (fun m : ℕ => grp c N m * (m : ℝ) ^ (-z.re)) ∧
      ∑' m : ℕ, (grp c N m : ℂ) * (m : ℂ) ^ (-z) = ∑' x, (c x : ℂ) * (N x : ℂ) ^ (-z) := by
  have key : ∀ x, ‖(c x : ℂ) * (N x : ℂ) ^ (-z)‖ = c x * (N x : ℝ) ^ (-z.re) := by
    intro x
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc x), Complex.norm_natCast_cpow_of_pos (hN x)]
    simp
  have hsC : Summable fun x => (c x : ℂ) * (N x : ℂ) ^ (-z) :=
    Summable.of_norm (hs.congr fun x => (key x).symm)
  have fibR : ∀ m : ℕ, (∑' b : N ⁻¹' {m}, c b * (N b : ℝ) ^ (-z.re)) = grp c N m * (m : ℝ) ^ (-z.re) := by
    intro m
    rw [fiber_eq (fun x => c x * (N x : ℝ) ^ (-z.re)), grp, ← tsum_mul_right]
    congr 1; ext x
    split_ifs with h
    · rw [h]
    · simp
  have fibC : ∀ m : ℕ, (∑' b : N ⁻¹' {m}, (c b : ℂ) * (N b : ℂ) ^ (-z)) = (grp c N m : ℂ) * (m : ℂ) ^ (-z) := by
    intro m
    rw [fiber_eq (fun x => (c x : ℂ) * (N x : ℂ) ^ (-z)), grp, Complex.ofReal_tsum, ← tsum_mul_right]
    congr 1; ext x
    split_ifs with h
    · rw [h]
    · simp
  refine ⟨?_, ?_⟩
  · have := hs.hasSum.tsum_fiberwise N
    simp only [fibR] at this
    exact this.summable
  · have := hsC.hasSum.tsum_fiberwise N
    simp only [fibC] at this
    exact this.tsum_eq

end ArtinGaloisProofs.a4d
