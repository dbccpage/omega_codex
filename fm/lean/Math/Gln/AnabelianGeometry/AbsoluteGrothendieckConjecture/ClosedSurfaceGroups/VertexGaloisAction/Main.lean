import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.CuspPreservingSection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.TwistedWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.MarkedSystems

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem actionOnVertexGroup_holds : AbsoluteGrothendieck.ClosedSurfaceGroups.GaloisActionOnVertexGroup p := by
  intro hLU hS H0 F _ _ _ _ _ _ ρ g a b hC k z D g' n' α' β' y hD hM hz hy hKS hPer
  have hG := hC.1
  have hp : p ≠ 2 := hG.1
  have hPF : ProP p F := hG.2.2.1
  have hSu : Surf p (⊤ : Subgroup F) := hG.2.2.2.1
  have hA : isJointlyContinuousAction p H0 F ρ := hG.2.2.2.2.1
  have hG1 : openSubgroupHomologyHodgeTate p H0 F ρ := hG.2.2.2.2.2
  have hSS : SurfSys p ⊤ g a b := hC.2.1
  obtain ⟨H1, h, f, ρ1, hH1o, hT1, hA1, hKC⟩ := hS H0 F ρ g a b hC k z D g' n' α' β' y hD hM
    (fun s => ⟨(hz s).1, keep_chi p ρ (z s) (hz s).2⟩) hy hKS hPer
  choose HK hHKo hHK1 hHKk using hKC
  choose es hes hes1 HC hHCo hHC0 hχ using fun s => (hz s).2
  have hle : H1 ⊓ (⨅ e, HK e) ⊓ (⨅ s, HC s) ≤ H1 := inf_le_left.trans inf_le_left
  have hH2o : IsOpen ((H1 ⊓ (⨅ e, HK e) ⊓ (⨅ s, HC s) : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf, Subgroup.coe_inf]
    exact (hH1o.inter (isOpen_iInf_inertia_subgroup p HK hHKo)).inter (isOpen_iInf_inertia_subgroup p HC hHCo)
  have hT2 := twistOn_comp_inclusion p hT1 hle
  have hA2 := continuous_action_comp_inclusion p ρ1 hA1 hle
  have : CompactSpace D := isCompact_iff_compactSpace.1 hD.isCompact
  have hPD : ProP p D := prop_sub p hPF D
  have hFD : IsFreeProP p (⊤ : Subgroup D) := by
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by have := hM.1; omega⟩
    exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_free α' β' y hM
  have hcore := fun U' hU' => exists_hom_mem_span_restrictedEigenHoms p ρ hPF hSu hG1 hLU hD hFD hT2 hH2o hA2 U' hU'
  refine ⟨_, hle.trans h, _, _, hT2, ⟨⟨hp, hH2o, hPD, hFD, hA2, eigenHoms_span_twisted_action p ρ _ hcore⟩, hM, ?_⟩,
    ?_, fun hW => w01_of p ρ _ hcore hp hW⟩
  · intro j
    obtain ⟨s, u, hsu⟩ := hy j
    exact vertex_cusp_marked_of_twist p ρ hA hPF hSS D hD hT2 (y j) (z s) u (hz s).1 hsu (es s) (hes s) (hes1 s)
      (fun σ => hχ s ⟨σ, (hle.trans h) σ.2⟩ (Subgroup.mem_iInf.1 σ.2.2 s))
      (fun σ => hHKk j ⟨σ, hle σ.2⟩ (Subgroup.mem_iInf.1 σ.2.1.2 j))
  · intro hZ d hd
    exact hPer d (hZ (coe_mem_ZG_of_twistOn p ρ hG1 hT2 hH2o d hd))

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
