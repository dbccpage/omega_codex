import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.OrthonormalBases.Basic

namespace AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
noncomputable section

theorem on_best : BestApproximationExistence := by
  intro K _ _ h l N e w hS hN he
  have hbdd : BddBelow (Set.range fun y : Fin l → K => N (w - ∑ a, y a • e a)) :=
    ⟨0, by rintro _ ⟨y, rfl⟩; exact normOn_nonneg hN _⟩
  have hd0 : 0 ≤ ⨅ y : Fin l → K, N (w - ∑ a, y a • e a) :=
    le_ciInf fun y => normOn_nonneg hN _
  have hex : ∀ n : ℕ, ∃ y : Fin l → K,
      N (w - ∑ a, y a • e a) < (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact exists_lt_of_ciInf_lt (by linarith)
  choose Y hY using hex
  have hr : Antitone fun n : ℕ => (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro m n hmn
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    dsimp only
    gcongr
  have hrpos : ∀ n : ℕ, 0 ≤ (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hstep : ∀ n : ℕ, ‖Y (n + 1) - Y n‖ ≤
      (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro n
    rw [norm_sub_rev]
    exact (dist_le hN he w (Y n) (Y (n + 1))).trans
      (max_le (hY n).le ((hY (n + 1)).le.trans (hr (Nat.le_succ n))))
  have hcoord : ∀ a : Fin l, ∃ z : K, ∀ n : ℕ,
      ‖z - Y n a‖ ≤ (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro a
    refine hS (fun n => Y n a) _ hr fun n => ?_
    exact (norm_le_pi_norm (Y (n + 1) - Y n) a).trans (hstep n)
  choose z hz using hcoord
  refine ⟨z, fun y' => ?_⟩
  have hle : ∀ n : ℕ, N (w - ∑ a, z a • e a) ≤
      (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : ‖Y n - z‖ ≤ (⨅ y : Fin l → K, N (w - ∑ a, y a • e a)) + 1 / ((n : ℝ) + 1) := by
      rw [norm_sub_rev]
      exact (pi_norm_le_iff_of_nonneg (hrpos n)).2 fun a => hz a n
    exact (res_le hN he w (Y n) z).trans (max_le (hY n).le h1)
  have hz0 : N (w - ∑ a, z a • e a) ≤ ⨅ y : Fin l → K, N (w - ∑ a, y a • e a) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact (hle n).trans (by linarith)
  exact hz0.trans (ciInf_le hbdd y')

end
end AbsoluteGrothendieck.WittFrames.UltrametricOrthonormalBases
