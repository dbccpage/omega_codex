import Mathlib
set_option autoImplicit false
open Complex Metric
noncomputable section
namespace ArtinGaloisProofs.a12_as

theorem good_radius (ρ : ℝ) (hρ : 0 < ρ) (Z : Finset ℂ) (s : ℂ) :
    ∃ r : ℝ, ρ / 2 ≤ r ∧ r ≤ ρ ∧ ∀ a ∈ Z, ∀ z ∈ sphere s r, ρ / (8 * (Z.card + 1)) ≤ ‖z - a‖ := by
  classical
  set N := Z.card with hN
  set δ : ℝ := ρ / (8 * (N + 1)) with hδ
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have hδ0 : 0 < δ := by positivity
  let r : Fin (N + 1) → ℝ := fun j => ρ / 2 + (j.val + 1) * (4 * δ)
  have hr4 : ∀ j : Fin (N + 1), (j.val + 1 : ℝ) * (4 * δ) ≤ ρ / 2 := by
    intro j
    have hj : (j.val + 1 : ℝ) ≤ N + 1 := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    calc (j.val + 1 : ℝ) * (4 * δ) ≤ (N + 1) * (4 * δ) := by gcongr
      _ = ρ / 2 := by rw [hδ]; field_simp; ring
  let bad := Finset.univ.filter fun j : Fin (N + 1) => ∃ a ∈ Z, |r j - ‖a - s‖| < 2 * δ
  have hbad : bad.card ≤ N := by
    have hch : ∀ j ∈ bad, ∃ a ∈ Z, |r j - ‖a - s‖| < 2 * δ := fun j hj => (Finset.mem_filter.1 hj).2
    choose! A hA hA' using hch
    refine le_of_le_of_eq (Finset.card_le_card_of_injOn A (fun j hj => hA j hj) ?_) hN.symm
    intro j hj k hk hjk
    by_contra hne
    have h1 := hA' j hj
    have h2 := hA' k hk
    rw [hjk] at h1
    have h3 : |r j - r k| < 4 * δ := by
      calc |r j - r k| = |(r j - ‖A k - s‖) - (r k - ‖A k - s‖)| := by ring_nf
        _ ≤ |r j - ‖A k - s‖| + |r k - ‖A k - s‖| := abs_sub _ _
        _ < 2 * δ + 2 * δ := add_lt_add h1 h2
        _ = 4 * δ := by ring
    have h4 : 4 * δ ≤ |r j - r k| := by
      have hne' : j.val ≠ k.val := fun h => hne (Fin.ext h)
      have : r j - r k = ((j.val : ℝ) - k.val) * (4 * δ) := by simp only [r]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * δ)]
      have : (1 : ℝ) ≤ |(j.val : ℝ) - k.val| := by
        rcases lt_or_gt_of_ne hne' with h | h
        · have h' : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        · have h' : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
          rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith [hδ0]
    linarith
  have hlt : bad.card < (Finset.univ : Finset (Fin (N + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨r j, by simp only [r]; nlinarith [hδ0], by have := hr4 j; simp only [r]; linarith, fun a ha z hz => ?_⟩
  have hgood : 2 * δ ≤ |r j - ‖a - s‖| := by
    by_contra h
    push Not at h
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ha, h⟩)
  rw [mem_sphere, dist_eq_norm] at hz
  have : |‖z - s‖ - ‖a - s‖| ≤ ‖z - a‖ := by
    have := abs_norm_sub_norm_le (z - s) (a - s)
    rwa [show z - s - (a - s) = z - a by ring] at this
  rw [hz] at this
  rw [hδ] at hgood
  linarith
end ArtinGaloisProofs.a12_as
