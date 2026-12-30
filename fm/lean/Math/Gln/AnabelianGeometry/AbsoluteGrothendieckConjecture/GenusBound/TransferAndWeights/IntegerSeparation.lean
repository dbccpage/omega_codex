import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusBound.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EtaBound.StabiliserIndex
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OperatorLogarithm.Logarithm

namespace AbsoluteGrothendieck.W83.TransferAndWeights
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.L1 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints Filter
  Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_pos_le_of_pos_on_finset {α : Type} (s : Finset α) (f : α → ℝ) : ∃ δ > 0, ∀ a ∈ s, 0 < f a → δ ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    by_cases hfa : 0 < f a
    · refine ⟨min δ (f a), lt_min hδ hfa, fun b hb hb0 => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h b hb hb0)
    · refine ⟨δ, hδ, fun b hb hb0 => ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact absurd hb0 hfa
      · exact h b hb hb0

theorem one_lt_mul_norm_natCast {n : ℕ} (G : GaussField₂ p n) {d R : ℕ} (hd : d ≠ 0) (hR : d < R) :
    (1 : ℝ) < R * ‖(d : G.CC)‖ := by
  have h1 := AbsoluteGrothendieck.one_le_mul_norm_natCast₂ (𝕜 := G.CC) (Fact.out : p.Prime) G.norm_p hd
  have hpos : 0 < ‖(d : G.CC)‖ := lt_of_le_of_ne (norm_nonneg _) fun h0 => by
    rw [← h0, mul_zero] at h1; exact absurd h1 (by norm_num)
  have h2 : (d : ℝ) < R := by exact_mod_cast hR
  nlinarith [mul_lt_mul_of_pos_right h2 hpos]

theorem one_lt_mul_norm_natCast_sub {n : ℕ} (G : GaussField₂ p n) {a b R : ℕ} (ha : a < R) (hb : b < R) (hab : a ≠ b) :
    (1 : ℝ) < R * ‖((a : G.CC) - b)‖ := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hd : ((a : G.CC) - b) = -((b - a : ℕ) : G.CC) := by push_cast [h.le]; ring
    rw [hd, norm_neg]; exact one_lt_mul_norm_natCast G (by omega) (by omega)
  · have hd : ((a : G.CC) - b) = ((a - b : ℕ) : G.CC) := by push_cast [h.le]; ring
    rw [hd]; exact one_lt_mul_norm_natCast G (by omega) (by omega)

end
end AbsoluteGrothendieck.W83.TransferAndWeights
