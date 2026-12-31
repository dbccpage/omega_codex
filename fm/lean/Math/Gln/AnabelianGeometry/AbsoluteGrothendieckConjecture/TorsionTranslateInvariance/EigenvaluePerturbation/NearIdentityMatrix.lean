import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.BoundedSeries

namespace AbsoluteGrothendieck.W72.Core
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W72 Filter Topology
noncomputable section

open Matrix
variable {CC : Type} [NormedField CC] {ι : Type} [Fintype ι] [DecidableEq ι] {κ : ℝ}

theorem norm_mulVec_le_card_mul₂ (N : Matrix ι ι CC) (hκ : 0 ≤ κ) (hN : ∀ i j, ‖N i j‖ ≤ κ) (x : ι → CC) :
    ‖N *ᵥ x‖ ≤ Fintype.card ι * κ * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ j, N k j * x j‖ ≤ ∑ j, ‖N k j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, κ * ‖x‖ := Finset.sum_le_sum fun j _ =>
        (norm_mul_le _ _).trans (mul_le_mul (hN k j) (norm_le_pi_norm x j) (norm_nonneg _) hκ)
    _ = Fintype.card ι * κ * ‖x‖ := by simp [Finset.sum_const, Finset.card_univ]; ring

theorem mulVec_eq_add_sub_one_mulVec (Φ : Matrix ι ι CC) (x : ι → CC) : Φ *ᵥ x = x + (Φ - 1) *ᵥ x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel

theorem mulVec_injective_of_near_one (Φ : Matrix ι ι CC) (hκ : 0 ≤ κ) (hΦ : ∀ i j, ‖(Φ - 1) i j‖ ≤ κ)
    (hn : Fintype.card ι * κ ≤ 1 / 2) : Function.Injective Φ.mulVec := by
  intro x y hxy
  have h0 : Φ *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr hxy
  rw [mulVec_eq_add_sub_one_mulVec] at h0
  have h1 : x - y = -((Φ - 1) *ᵥ (x - y)) := eq_neg_of_add_eq_zero_left h0
  have h2 := norm_mulVec_le_card_mul₂ (Φ - 1) hκ hΦ (x - y)
  rw [← norm_neg, ← h1] at h2
  have h3 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h3)

theorem norm_sub_le_of_mulVec_eq_of_near_one (Φ : Matrix ι ι CC) (hκ : 0 ≤ κ) (hΦ : ∀ i j, ‖(Φ - 1) i j‖ ≤ κ)
    (hn : Fintype.card ι * κ ≤ 1 / 2) (x e : ι → CC) (he : ‖e‖ ≤ 1) (hx : Φ *ᵥ x = e) :
    ‖x - e‖ ≤ 2 * (Fintype.card ι * κ) := by
  rw [mulVec_eq_add_sub_one_mulVec] at hx
  have h1 : x - e = -((Φ - 1) *ᵥ x) := by rw [← hx]; abel
  have h2 := norm_mulVec_le_card_mul₂ (Φ - 1) hκ hΦ x
  rw [← norm_neg, ← h1] at h2
  have h3 : ‖x‖ ≤ ‖e‖ + ‖x - e‖ := by
    calc ‖x‖ = ‖e + (x - e)‖ := by rw [add_sub_cancel]
      _ ≤ ‖e‖ + ‖x - e‖ := norm_add_le _ _
  have hc : 0 ≤ Fintype.card ι * κ := by positivity
  nlinarith [norm_nonneg x, norm_nonneg (x - e)]

theorem norm_mulVec_le_sum_norm_entries_mul {ρ : Type} [Fintype ρ] (Y : Matrix ρ ι CC) (d : ι → CC) (r : ρ) :
    ‖(Y *ᵥ d) r‖ ≤ (∑ r', ∑ k, ‖Y r' k‖) * ‖d‖ := by
  simp only [Matrix.mulVec, dotProduct]
  calc ‖∑ k, Y r k * d k‖ ≤ ∑ k, ‖Y r k * d k‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖Y r k‖ * ‖d‖ := Finset.sum_le_sum fun k _ =>
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm d k) (norm_nonneg _))
    _ = (∑ k, ‖Y r k‖) * ‖d‖ := by rw [Finset.sum_mul]
    _ ≤ (∑ r', ∑ k, ‖Y r' k‖) * ‖d‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun r' => ∑ k, ‖Y r' k‖)
          (fun r' _ => Finset.sum_nonneg fun k _ => norm_nonneg _) (Finset.mem_univ r)) (norm_nonneg _)

end
end AbsoluteGrothendieck.W72.Core
