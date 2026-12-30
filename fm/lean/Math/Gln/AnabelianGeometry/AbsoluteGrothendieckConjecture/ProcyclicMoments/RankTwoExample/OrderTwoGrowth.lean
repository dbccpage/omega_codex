import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.RankTwoExample.SmallElements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem plane_hasCosetGrowthOrder_two (V : Subgroup (MultiplicativePadicPlane p)) (hV : IsOpen (V : Set (MultiplicativePadicPlane p))) : HasCosetGrowthOrder p plQ 2 V := by
  obtain ⟨N, hN⟩ := exists_ball_subset_of_isOpen V hV
  refine ⟨2 * N, fun n d hd f hf => ?_⟩
  have hlev : Lev p (fun x : AbsoluteGrothendieck.SecondMomentDistributions.Lat p (Fin 2) => f (Multiplicative.ofAdd x)) (n + N) := by
    intro x y hxy
    have hw : (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y ∈ NN p n V := by
      apply small_NN hN n
      intro i
      rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, Pi.add_apply, Pi.neg_apply,
        neg_add_eq_sub, norm_sub_rev]
      exact hxy i
    have key : d⁻¹ * Multiplicative.ofAdd y = (d⁻¹ * Multiplicative.ofAdd x) *
        ((Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y) := by group
    have key2 : d⁻¹ * Multiplicative.ofAdd x = (d⁻¹ * Multiplicative.ofAdd y) *
        ((Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y)⁻¹ := by group
    by_cases hx : d⁻¹ * Multiplicative.ofAdd x ∈ NN p n V
    · have hy : d⁻¹ * Multiplicative.ofAdd y ∈ NN p n V := key ▸ plane_level_subgroup_mul_mem hx hw
      exact ((hf _).1 hx).trans ((hf _).1 hy).symm
    · have hy : d⁻¹ * Multiplicative.ofAdd y ∉ NN p n V := fun hy =>
        hx (key2 ▸ plane_level_subgroup_mul_mem hy (plane_level_subgroup_inv_mem hw))
      exact ((hf _).2 hx).trans ((hf _).2 hy).symm
  have hb := norm_haarDistribution_le (p := p) (ι := Fin 2) f (n + N) hlev (fun x => forall_norm_indicator_le_one f _ hf x)
  rw [plane_distribution_apply, norm_mul]
  have h1 : ‖(V.index : ℂ_[p])‖ ≤ 1 := padicComplex_norm_natCast_le_one₂ _
  calc ‖(V.index : ℂ_[p])‖ * ‖haarDistribution (p := p) (ι := Fin 2) f‖
      ≤ 1 * (p : ℝ) ^ ((n + N) * Fintype.card (Fin 2)) :=
        mul_le_mul h1 hb (norm_nonneg _) zero_le_one
    _ = (p : ℝ) ^ (2 * n + 2 * N) := by
        rw [Fintype.card_fin, one_mul]; congr 1; ring

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.RankTwoAbelianExample
