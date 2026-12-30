import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.ChainCounting.FreenessCriterion
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.UpperBound
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.StabilizerIndex.WeightOneDivisibility


namespace AbsoluteGrothendieck.W77.StabilizerIndex
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.W77 Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open AbsoluteGrothendieck.W77.FormDecomposition AbsoluteGrothendieck.W77.NormBoundLevels AbsoluteGrothendieck.W77.ChainCounting

theorem limitSubgroupInProcyclic_of_ancestorLimits_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hF : ApproximantFamilyExistsAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) : ChainCounting.limitSubgroupInProcyclicAtEveryPrime p hNL := by
  intro X A _
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨c, hc⟩ := relIndex_stabilizer_le_pow_atEveryPrime hI hNL hB0 X A
  refine ⟨fun M0 z0 M => 4 * M.V.relIndex M0.V + ⌈c M0 z0 M⌉₊ + 1, fun Φ hB a y hy => ?_⟩
  by_contra hn
  obtain ⟨c', i, h⟩ := pow_three_mul_le_relIndex_atEveryPrime hI hNL hF Φ _ (isClosed_chainStabilizer₂_atEveryPrime Φ hNL y) hn fun v hv => ((mem_chainStabilizer₂_atEveryPrime Φ hNL y v).1 hv).1
  obtain ⟨l, hl1, hl2⟩ : ∃ l, i ≤ l ∧ 3 * c' ≤ l := ⟨_, le_max_left _ _, le_max_right _ _⟩
  have h1 : 4 * (Φ.V l).relIndex (Φ.V 0) + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ + 1 ≤ Φ.k l := hB l
  have h2 : l ≤ (Φ.V l).relIndex (Φ.V 0) := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h3 := h l hl1 (pointStabilizer₂AtEveryPrime Φ hNL (l + 1) (y (l + 1)) l) (fun h0 => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
      ((relIndex_succ_eq_pow₃_atEveryPrime Φ.toScAtEveryPrime l).symm.trans (Subgroup.relIndex_eq_zero_of_le_right (pointStabilizer_le_atEveryPrime Φ hNL _ _ _) h0)))
    (fun v hv hv' => ⟨hv', ((mem_chainStabilizer₂_atEveryPrime Φ hNL y v).1 hv).2 _⟩) (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) (by omega)
  have h4 := hc Φ a l _ (hy (l + 1)).1
  have h5 := (Nat.cast_le (α := ℝ).2 h3).trans h4
  rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_le_rpow_left_iff hp1] at h5
  have h6 := h5.trans (add_le_add_right (Nat.le_ceil _) _)
  have h7 : 3 * (Φ.k l - c' - (Φ.V l).relIndex (Φ.V 0)) ≤ 2 * Φ.k l + ⌈c (Φ.M 0) (Φ.z 0) (Φ.M l)⌉₊ := by
    exact_mod_cast h6
  omega

end

end AbsoluteGrothendieck.W77.StabilizerIndex
