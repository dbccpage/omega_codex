import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.WeightOneInjectivity.Reduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.ClosedSurfaceGroups.CompleteCurves.Statement

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
export _root_.AbsoluteGrothendieck.ClosedSurfaceGroupGalois.L0.Base (F g hyp n x ρ)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceGroupGalois.L0.Base
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneInjectivity₂
export _root_.AbsoluteGrothendieck.ClosedSurfaceTowers.WeightOneInjectivity (additiveOn_conj semidirectProduct_conj_inl logFormPullbackAt_comp_pr)
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneInjectivity₂
namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers


namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneInjectivity₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.CrossedProductTowers
open AbsoluteGrothendieck.L0 (Qb chi form)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem differentialInjective_of_splitEmbedding (hG : GaloisTheoryStatement p) (hN : SmoothCurveNoNode.SmoothCurveGroupNoNode p) (hI : W83.DifferentialInjective p) (hP : PuncturedCurveFullTower p) :
    DifferentialInjective p := by
  intro X A T V hV w hw hO v hv
  have := (hG X A T.toPre0 V hV).1
  obtain ⟨Y, B, T', pr, j, c0, hF, hc, hn, -, hC, hpc, hr, -, ha, -, he⟩ := hP X A T V 3 hV
  have hm : ∀ d, pr d ∈ T.D ⊓ V := fun d => hr ▸ ⟨d, rfl⟩
  have hns : NoStableNoncuspidalClass p Y.ρ Y.x := AbsoluteGrothendieck.CrossedProductTowers.TowerReduction₂.noStableNoncuspidalClass_of_ext Y.hyp ⟨B.G1_open, B.cont, B.mem, B.res, B.marked⟩
    (hN X.hyp.1.1 B.G1 Y.F B.ρ1 Y.g Y.n Y.x B.G1_open (by omega) (by omega) hC)
  obtain ⟨hw1, hw2, U, hU, hw3⟩ := hw
  have hw' : (fun d => w (pr d)) ∈ AbsoluteGrothendieck.CrossedProductTowers.WeightOneHomomorphisms B ⊤ := by
    refine ⟨hw1.comp hpc.continuousOn fun d _ => (hm d).2, fun d _ d' _ => ?_, U, hU, fun u hu d _ =>
      ⟨Subgroup.mem_top _, ?_⟩⟩
    · show w (pr (d * d')) = w (pr d) + w (pr d')
      rw [map_mul, hw2 _ (hm d).2 _ (hm d').2]
    · obtain ⟨e, e1, e2, -, e3⟩ := he ⟨SemidirectProduct.inr u, by rw [hF.1]; exact Subgroup.mem_top _⟩
      have e4 := e3 d
      rw [semidirectProduct_conj_inl] at e4
      have e5 := SemidirectProduct.inl_injective e4
      simp only [SemidirectProduct.left_inr, SemidirectProduct.right_inr, one_mul, inv_one, mul_one] at e5 e2
      obtain ⟨k1, k2⟩ := hw3 (e : GaloisSemidirectProduct A).right (e2 ▸ hu) (pr d) (hm d).2
      show w (pr (B.ρ1 u d)) = chi p u * (u : padicAbsGaloisGroup p) • w (pr d)
      rw [e5, additiveOn_conj hw2 e1 k1, k2, e2]
  have hO' : T'.IsFormOfHomomorphism ⊤ (fun d => w (pr d)) 0 := by
    obtain ⟨h, c, P, o1, o2, o3⟩ := hO
    refine ⟨h, c, fun d => P (pr d), fun i => ⟨(o1 i).1.comp hpc.continuousOn fun d _ => (hm d).2,
      fun d _ d' _ => ?_⟩, fun d _ => o2 _ (hm d).2, ?_⟩
    · show P (pr (d * d')) i = P (pr d) i + P (pr d') i
      rw [map_mul]
      exact (o1 i).2 _ (hm d).2 _ (hm d').2
    · have hx : (j : T.KK →+* T'.KK) T.x = T'.x := j.commutes _
      rw [← hx]
      refine logFormPullbackAt_comp_pr (j : T.KK →+* T'.KK) (fun s => ?_) pr hm ha o3
      rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK,
        IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T'.KK]
      exact j.commutes _
  rw [← hr] at hv
  obtain ⟨d, rfl⟩ := hv
  exact hI Y B c0 T' hc (by omega) hns hF _ hw' hO' d

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.T.ClosedSurfaceTowers.WeightOneInjectivity₂
