import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.CompatiblePairsProjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.SurfaceGroupPresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SurfaceGroupLift.HeisenbergRelationImageCorrection

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem special_lift_of_projective_of_fills (hP : InertiaProjectiveProP p) (hF : LiftChangeFillsCommutator p) : LiftingStatement p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hH0 hPF hS hact hchi
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, e, hPP, hfree, hprc, hprs, hker, hec, he1, hpa, hpb⟩ :=
    exists_surface_group_presentation p hPF g a b hS
  have honto := exists_lift_relator_pow_cyclotomic p hF ρ gen pr e a b hS hpa hpb hPP hfree hprc hprs hker hact hec he1 hchi
  have hpre : SurfaceFreeCoverData p ρ gen pr e := ⟨hPP, hfree, hprc, hprs, hker, hact, hec, he1, honto⟩
  obtain ⟨ρt, h1, h2, h3⟩ := exists_action_lift_of_section₂ p ρ gen pr e hpre hP hH0 hPF
  refine ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, e, hPP, hfree, hprc, hprs, ?_, hker, h1, h2,
    hec, he1, h3⟩
  have ea : (fun i => (⟨pr (gen (i, 0)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F))) = a :=
    funext fun i => Subtype.ext (hpa i)
  have eb : (fun i => (⟨pr (gen (i, 1)), Subgroup.mem_top _⟩ : (⊤ : Subgroup F))) = b :=
    funext fun i => Subtype.ext (hpb i)
  rw [ea, eb]
  exact hS
end
end AbsoluteGrothendieck.InertiaProjectiveLifting.Lift
