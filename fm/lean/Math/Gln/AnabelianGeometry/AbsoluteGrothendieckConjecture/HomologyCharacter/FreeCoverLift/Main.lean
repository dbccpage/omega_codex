import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.FreeCoverLift.ProjectionKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SplitCase

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.DepthThreeHigherOrderDivision AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.PowerAutomorphism AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble
  AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.InertiaProjectiveLifting.Lift Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
  (ρ : H0 →* MulAut F) {Ph : Type} [Group Ph] [TopologicalSpace Ph] [IsTopologicalGroup Ph]
  [CompactSpace Ph] [T2Space Ph] [TotallyDisconnectedSpace Ph] {g : ℕ} (gen : Fin g × Fin 2 → Ph)
  (pr : Ph →* F) (hpre : freeCoverOfSurfaceGroupAction p ρ gen pr)

include hpre in
theorem exists_action_lift_of_section (hCharacterProjectionTrace : InertiaProjectiveProP p) (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hPF : ProP p F) :
    ∃ ρt : H0 →* MulAut Ph, isJointlyContinuousAction p H0 Ph ρt ∧ ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v) := by
  have hc := c_compact p ρ gen pr hpre hH0 hPF
  have hg := c_group p ρ gen pr hpre hH0 hPF
  obtain ⟨s, hsc, hs⟩ := hCharacterProjectionTrace H0 (compatibleAutPairGroup p ρ gen pr hpre) (compatiblePairProjection p ρ gen pr hpre) hH0
    (d_pi_cont p ρ gen pr hpre) (d_pi_surj p ρ gen pr hpre hPF) (proP_ker_compatiblePairProjection p ρ gen pr hpre hH0 hPF)
  let ρt : H0 →* MulAut Ph :=
    (MonoidHom.snd H0 (MulAut Ph)).comp ((compatibleAutPairGroup p ρ gen pr hpre).subtype.comp s)
  have hfst : ∀ σ, (s σ).1.1 = σ := hs
  have hcomp : ∀ (σ : H0) (v : Ph), pr (ρt σ v) = ρ σ (pr v) := by
    intro σ v
    have h1 := (s σ).2.2 v
    rw [hfst] at h1
    exact h1
  refine ⟨ρt, ?_, hcomp⟩
  · show Continuous fun q : H0 × Ph => (s q.1).1.2 q.2
    have h1 : (fun q : H0 × Ph => (s q.1).1.2 q.2) = fun q =>
        endOfBasisImages p gen hpre.proP (universal_property_of_freeSys p gen hpre.free) (compatiblePairCoordinates p ρ gen pr hpre (s q.1)).2 q.2 :=
      funext fun q => compatiblePair_apply_eq_endOfBasisImages p ρ gen pr hpre (s q.1) q.2
    rw [h1]
    exact (continuous_endOfBasisImages_eval p gen hpre.proP (universal_property_of_freeSys p gen hpre.free)).comp
      (((continuous_snd.comp (continuous_pairGroup_inclusion p ρ gen pr hpre)).comp (hsc.comp continuous_fst)).prodMk
        continuous_snd)
end

theorem action_lifts_to_free_cover : AbsoluteGrothendieck.CharacterOnH2FromWeights.Lift_Cut p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hH0 hPF hS hact
  obtain ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, e, hPP, hfree, hprc, hprs, hker, -, -, hpa, hpb⟩ :=
    exists_surface_group_presentation p hPF g a b hS
  have hpre : freeCoverOfSurfaceGroupAction p ρ gen pr := ⟨hPP, hfree, hprc, hprs, hker, hact⟩
  obtain ⟨ρt, h1, h2⟩ := exists_action_lift_of_section p ρ gen pr hpre (AbsoluteGrothendieck.InertiaProjectiveLifting.inertiaProjectiveProP_holds p) hH0 hPF
  exact ⟨Ph, i1, i2, i3, i4, i5, i6, gen, pr, ρt, hPP, hfree, hprc, hprs, hker, hpa, hpb, h1, h2⟩
end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.FreeCoverLift
