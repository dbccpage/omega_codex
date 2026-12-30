import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.TowerClasses.ClassesAtPoint
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Tower

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

theorem cl_hom_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : IsHom p M.V fun y => M.ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M)
  exact hP.2.2.1 i

theorem cl_coord_mem_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) :
    (fun v : M.V => GaussFieldAbelConverse.zc p (M.ab v i)) ∈ ContinuousPadicComplexHoms p M.V := by
  show isContinuousHomToCp p M.V _
  refine ⟨zc_continuous.comp (continuousOn_iff_continuous_domRestrict.mp (cl_hom_atEveryPrime M i).1), fun u v => ?_⟩
  simp only [Subgroup.coe_mul, (cl_hom_atEveryPrime M i).2 _ u.2 _ v.2, map_add]

def cl_co_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (i : Fin M.h) : ContinuousPadicComplexHoms p M.V := ⟨_, cl_coord_mem_atEveryPrime M i⟩

theorem cl_co_sum_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (c : Fin M.h → ℂ_[p]) (v : M.V) :
    ((∑ i, c i • cl_co_atEveryPrime M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) v = form c (M.ab v) := by
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, form]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem cl_ev_co_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {g : ℕ} (G : GaussField₂ p g) (L : Matrix (Fin M.h) (Fin (M.d + 1)) ℂ_[p])
    (hL : ∀ (η : Fin M.h → G.CC), (∀ c : Fin M.h → ℂ_[p], M.ClosedFormHasWeight 0 c → G.frm c η = 0) →
      ∀ i, η i = ∑ j, G.io (L i j) * G.frm (z.c j) η)
    (y : Fin (M.d + 1) → G.CC) (𝒴 : ContinuousPadicComplexHoms p M.V →ₗ[ℂ_[p]] G.CC) (hE : IsEvAtEveryPrime z y 𝒴) (i : Fin M.h) :
    𝒴 (cl_co_atEveryPrime M i) = ∑ j, G.io (L i j) * y j := by
  have hs : ∀ c : Fin M.h → ℂ_[p], G.frm c (fun i => 𝒴 (cl_co_atEveryPrime M i)) = 𝒴 (∑ i, c i • cl_co_atEveryPrime M i) := by
    intro c
    simp only [GF.frm, map_sum, map_smul, Algebra.smul_def]
    rfl
  have h1 := hL (fun i => 𝒴 (cl_co_atEveryPrime M i)) (fun c hc => by
    rw [hs]
    refine hE.1 _ ?_
    have : ((∑ i, c i • cl_co_atEveryPrime M i : ContinuousPadicComplexHoms p M.V) : M.V → ℂ_[p]) = fun v : M.V => form c (M.ab v) := funext (cl_co_sum_atEveryPrime M c)
    rw [this]; exact hc) i
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hs, hE.2 j _ (cl_co_sum_atEveryPrime M (z.c j))]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.LevelTower.Cl

end
