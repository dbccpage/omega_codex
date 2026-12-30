import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.AncestorLimits
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.WeightOneBound

namespace AbsoluteGrothendieck.W77.ClassesAtPoint
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_B0_atEveryPrime (hI : InAtEveryPrime p) (hD : WeightZeroOneDecompositionAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p := by
  intro X A Φ
  refine ⟨fun l x => ⟨fun a b => cl_lim_atEveryPrime Φ l x a b, cl_bdd_atEveryPrime Φ l x, fun a y hA hy =>
      ⟨cl_Eaa_atEveryPrime Φ hI l x a y hA hy, fun j b => cl_atlim_atEveryPrime Φ l x a y hA hy j b,
        fun y' hA' hy' => cl_atuniq_atEveryPrime Φ hI l x a y hA hy y' hA' hy', at_ancestorZero₃_atEveryPrime Φ l x a y hA hy⟩,
      multiplicity_pos₂_atEveryPrime Φ l x, (cl_repCl_atEveryPrime Φ l).mono fun t h => h x, fun b => sum_multiplicity_fiber_eq_atEveryPrime Φ hI.cl l x b⟩,
    fun l => cl_sum_atEveryPrime Φ hI.cl l,
    fun l x' => ⟨fun j b => cl_step_atEveryPrime Φ l x' j b, fun y' h => cl_atpar_atEveryPrime Φ l x' y' h,
      fun a y 𝒴 hA hy hE i φ hφ b => norm_weightOne_lift_le_atEveryPrime Φ hI hD l x' a y 𝒴 hA hy hE i φ hφ b⟩,
    cl_x0_inj_atEveryPrime Φ, reps_level_zero₂_atEveryPrime Φ, fun t => translatedPoint_level_zero_atEveryPrime Φ t,
    fun x => ⟨cl_m0_atEveryPrime Φ x, fun t j b => coordinate_level_zero_eq_atEveryPrime Φ x t j b, fun y hy => at_level_zero_iff₅_atEveryPrime Φ x y hy, fun a => visible_level_zero_iff₅_atEveryPrime Φ x a⟩⟩

end

end AbsoluteGrothendieck.W77.ClassesAtPoint
