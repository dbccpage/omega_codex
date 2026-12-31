import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.IndexUpperBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.ProcyclicStabiliser.IndexLowerBound

namespace AbsoluteGrothendieck.LevelTower.Ee
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open AbsoluteGrothendieck.LevelTower.Dc AbsoluteGrothendieck.LevelTower.Nl AbsoluteGrothendieck.LevelTower.Cn

theorem limitSubgroupInProcyclic_holds₃ (hI : In p) (hNL : LevelMatricesCocycle p) (hF : ApproximantFamilyExists p) (hB0 : AncestorLimitsBaseLevel p) : Cn.limitSubgroupInProcyclic p hNL := by
  intro X A _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := stabiliser_relIndex_upper_bound hI hNL hB0 X A
  refine ⟨fun M0 z0 M => 4 * M.V.relIndex M0.V + ⌈c M0 z0 M⌉₊ + 1, fun Φ hB a y hy => ?_⟩
  by_contra hn
  obtain ⟨c', i, h⟩ := prime_pow_three_mul_le_relIndex hI hNL hF Φ _ (isClosed_chainStabiliser₅ Φ hNL y) hn fun v hv => ((mem_chainStabiliser_iff₂ Φ hNL y v).1 hv).1
  obtain ⟨l, hl1, hl2⟩ : ∃ l, i ≤ l ∧ 3 * c' ≤ l := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h1 : 4 * (Φ.V l).relIndex (Φ.V 0) + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ + 1 ≤ Φ.k l := hB l
  have h2 : l ≤ (Φ.V l).relIndex (Φ.V 0) := (hNL X A Φ.toSc l).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 := h l hl1 (pointStabiliser Φ hNL (l + 1) (y (l + 1)) l) (fun h0 => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      ((relIndex_levelSubgroup_succ₂ Φ.toSc l).symm.trans (Subgroup.relIndex_eq_zero_of_le_right (pointStabiliser_le_level Φ hNL _ _ _) h0)))
    (fun v hv hv' => ⟨hv', ((mem_chainStabiliser_iff₂ Φ hNL y v).1 hv).2 _⟩) (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) (by omega)
  have h4 := hc Φ a l _ (hy (l + 1)).1
  have h5 := (Nat.cast_le (α := ℝ).2 h3).trans h4
  rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hp1] at h5
  have h6 := h5.trans (add_le_add_right (Nat.le_ceil _) _)
  have h7 : 3 * (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) ≤ 2 * Φ.k l + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ := by
    exact_mod_cast h6
  omega

end
end AbsoluteGrothendieck.LevelTower.Ee
