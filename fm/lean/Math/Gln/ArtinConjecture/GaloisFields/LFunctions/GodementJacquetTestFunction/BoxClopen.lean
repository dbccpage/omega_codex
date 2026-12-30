import Gln.ArtinConjecture.GaloisFields.LFunctions.GodementJacquetTestFunction.Vanishing
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GodementJacquetBox
variable {x : LF}

theorem ball_clopen (c : x.K) (R : ℝ) (hR : 0 < R) : IsClopen {z : x.K | ‖z - c‖ ≤ R} := by
  have : {z : x.K | ‖z - c‖ ≤ R} = Metric.closedBall c R := by ext z; simp [dist_eq_norm]
  rw [this]; exact IsUltrametricDist.isClopen_closedBall c hR.ne'

theorem box_clopen (n : ℕ) (r : ℝ) (hr : 0 < r) (A d m : ℤ) : IsClopen (Box (x := x) n r A d m) := by
  have e : Box (x := x) n r A d m = ⋂ i : Fin n, ⋂ j : Fin n, (fun M : Matrix (Fin n) (Fin n) x.K => M i j) ⁻¹'
      {z | (i.val = 0 → j.val = 0 → ‖z - 0‖ ≤ r ^ A) ∧ (i.val = 0 → j.val ≠ 0 → ‖z - 0‖ ≤ r ^ d) ∧
        (i.val ≠ 0 → ‖z - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m)} := by
    ext M; simp [Box]
  rw [e]
  refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j => ?_
  refine IsClopen.preimage ?_ ((continuous_apply j).comp (continuous_apply i))
  by_cases hi : i.val = 0
  · by_cases hj : j.val = 0
    · have : {z : x.K | (i.val = 0 → j.val = 0 → ‖z - 0‖ ≤ r ^ A) ∧ (i.val = 0 → j.val ≠ 0 → ‖z - 0‖ ≤ r ^ d) ∧
          (i.val ≠ 0 → ‖z - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m)} = {z | ‖z - 0‖ ≤ r ^ A} := by
        ext z; simp [hi, hj]
      rw [this]; exact ball_clopen 0 _ (zpow_pos hr _)
    · have : {z : x.K | (i.val = 0 → j.val = 0 → ‖z - 0‖ ≤ r ^ A) ∧ (i.val = 0 → j.val ≠ 0 → ‖z - 0‖ ≤ r ^ d) ∧
          (i.val ≠ 0 → ‖z - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m)} = {z | ‖z - 0‖ ≤ r ^ d} := by
        ext z; simp [hi, hj]
      rw [this]; exact ball_clopen 0 _ (zpow_pos hr _)
  · have : {z : x.K | (i.val = 0 → j.val = 0 → ‖z - 0‖ ≤ r ^ A) ∧ (i.val = 0 → j.val ≠ 0 → ‖z - 0‖ ≤ r ^ d) ∧
        (i.val ≠ 0 → ‖z - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m)} =
        {z | ‖z - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ r ^ m} := by
      ext z; simp [hi]
    rw [this]; exact ball_clopen _ _ (zpow_pos hr _)

theorem boxIndicatorSchwartz_holds : BoxIndicatorSchwartz := by
  intro x n D A d m
  have hr : 0 < ‖(D.ϖ : x.K)‖ := norm_pos_iff.2 (Units.ne_zero _)
  set r := ‖(D.ϖ : x.K)‖
  have hB := box_clopen (x := x) n r hr A d m
  refine ⟨⟨fun s => ?_, ?_⟩, fun h => absurd h (by decide)⟩
  · by_cases h1 : (1 : ℂ) ∈ s <;> by_cases h0 : (0 : ℂ) ∈ s
    · have : (fun M : Matrix (Fin n) (Fin n) x.K => if M ∈ Box n r A d m then (1 : ℂ) else 0) ⁻¹' s = Set.univ := by
        ext M; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; split_ifs <;> assumption
      rw [this]; exact isOpen_univ
    · have : (fun M : Matrix (Fin n) (Fin n) x.K => if M ∈ Box n r A d m then (1 : ℂ) else 0) ⁻¹' s =
          Box n r A d m := by
        ext M; simp only [Set.mem_preimage]; split_ifs with h <;> simp_all
      rw [this]; exact hB.isOpen
    · have : (fun M : Matrix (Fin n) (Fin n) x.K => if M ∈ Box n r A d m then (1 : ℂ) else 0) ⁻¹' s =
          (Box n r A d m)ᶜ := by
        ext M; simp only [Set.mem_preimage, Set.mem_compl_iff]; split_ifs with h <;> simp_all
      rw [this]; exact hB.compl.isOpen
    · have : (fun M : Matrix (Fin n) (Fin n) x.K => if M ∈ Box n r A d m then (1 : ℂ) else 0) ⁻¹' s = ∅ := by
        ext M; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]; split_ifs <;> assumption
      rw [this]; exact isOpen_empty
  · set R : ℝ := r ^ A + r ^ d + r ^ m + 1
    have hK : IsCompact (Set.pi Set.univ fun _ : Fin n => Set.pi Set.univ fun _ : Fin n =>
        Metric.closedBall (0 : x.K) R) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
    refine HasCompactSupport.intro (hK.of_isClosed_subset hB.isClosed fun M hM => ?_) fun M hM => if_neg hM
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right]
    intro i j
    obtain ⟨h1, h2, h3⟩ := hM i j
    have p1 := zpow_pos hr A; have p2 := zpow_pos hr d; have p3 := zpow_pos hr m
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · have := h1 hi hj; show ‖M i j‖ ≤ R; linarith
      · have := h2 hi hj; show ‖M i j‖ ≤ R; linarith
    · have := h3 hi
      have h4 : ‖(1 : Matrix (Fin n) (Fin n) x.K) i j‖ ≤ 1 := by
        rw [one_apply]; split_ifs <;> simp
      have := norm_le_norm_add_norm_sub' (M i j) ((1 : Matrix (Fin n) (Fin n) x.K) i j)
      show ‖M i j‖ ≤ R
      have h5 : ‖(1 : Matrix (Fin n) (Fin n) x.K) i j - M i j‖ = ‖M i j - (1 : Matrix (Fin n) (Fin n) x.K) i j‖ :=
        norm_sub_rev _ _
      linarith

end ArtinGaloisProofs.GodementJacquetBox
