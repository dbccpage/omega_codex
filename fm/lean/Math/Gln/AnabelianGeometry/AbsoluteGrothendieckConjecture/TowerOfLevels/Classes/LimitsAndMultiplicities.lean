import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.WeightOneLiftBound

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_B0 (hI : In p) (hD : WeightZeroOneDecomposition p) : AncestorLimitsBaseLevel p := by
  intro X A Φ
  refine ⟨fun l x => ⟨fun a b => cl_lim Φ l x a b, cl_bdd Φ l x, fun a y hA hy =>
      ⟨cl_Eaa Φ hI l x a y hA hy, fun j b => cl_atlim Φ l x a y hA hy j b,
        fun y' hA' hy' => cl_atuniq Φ hI l x a y hA hy y' hA' hy', ancestorZero_at_restricted_point Φ l x a y hA hy⟩,
      class_multiplicity_pos₄ Φ l x, (cl_repCl Φ l).mono fun t h => h x, fun b => sum_multiplicity_children_in_cluster Φ hI.cl l x b⟩,
    fun l => cl_sum Φ hI.cl l,
    fun l x' => ⟨fun j b => cl_step Φ l x' j b, fun y' h => cl_atpar Φ l x' y' h,
      fun a y 𝒴 hA hy hE i φ hφ b => norm_weight_one_lift_le Φ hI hD l x' a y 𝒴 hA hy hE i φ hφ b⟩,
    cl_x0_inj Φ, level_zero_representatives₂ Φ, fun t => perturbed_point_level_zero Φ t,
    fun x => ⟨cl_m0 Φ x, fun t j b => limit_coord_level_zero_eq Φ x t j b, fun y hy => at_level_zero_iff₆ Φ x y hy, fun a => visible_level_zero_iff₆ Φ x a⟩⟩

end
end AbsoluteGrothendieck.LevelTower.Cl
