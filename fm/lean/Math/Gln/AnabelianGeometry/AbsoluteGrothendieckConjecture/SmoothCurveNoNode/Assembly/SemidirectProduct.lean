import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements

namespace AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem semidirectProduct_isMarkedExtension (hW : ExtensionHypothesisOfSection p) : Hyp_Cut p := by
  intro G1 H0 F _ _ _ _ _ _ ρ1 ρ g n α β x hP hM hE hT h01
  have i1 := isTopologicalGroup_galoisSemidirect ρ1 hE.2.1
  have : CompactSpace G1 := isCompact_iff_compactSpace.1 (G1.isClosed_of_isOpen hE.1).isCompact
  have i2 : CompactSpace (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.compactSpace
  have i3 : T2Space (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.t2Space
  have i4 : TotallyDisconnectedSpace (galoisSemidirect ρ1) := (semidirectHomeomorph ρ1).symm.totallyDisconnectedSpace
  have hs : Sct (galoisSemidirectRight ρ1) (semidirectKernelEquiv ρ1) ρ1 := by
    refine ⟨hE.1, continuous_semidirectKernelEquiv ρ1, (SemidirectProduct.inr : G1 →* F ⋊[ρ1] G1), ?_, fun σ => rfl, fun σ v => ?_⟩
    · exact continuous_induced_rng.2 (continuous_const.prodMk continuous_id)
    · refine Eq.trans ?_ (tw_conj ρ1 (semidirectMk ρ1 1 σ) v).symm
      rw [semidirectAction_apply₃]
      show _ = ((tw_j ρ1 (1 * ρ1 σ v * 1⁻¹) : (galoisSemidirectRight ρ1).ker) : galoisSemidirect ρ1)
      rw [one_mul, inv_one, mul_one]
      rfl
  refine ⟨i1, i2, i3, i4, hs, hE.1, sr_cont ρ1, fun σ => ⟨semidirectMk ρ1 1 σ, rfl⟩,
    proP_of_continuous_mulEquiv (semidirectKernelEquiv ρ1) (continuous_semidirectKernelEquiv ρ1) hP, tw_mark (semidirectKernelEquiv ρ1) (continuous_semidirectKernelEquiv ρ1) (continuous_semidirectKernelEquiv_symm ρ1) hM, fun c => ?_,
    hW G1 G1 H0 (galoisSemidirect ρ1) F (galoisSemidirectRight ρ1) (semidirectKernelEquiv ρ1) ρ1 ρ (sr_cont ρ1) hs ⟨hE.1, hE.2.1, hE.2.2.1, hE.2.2.2.1⟩
      hT h01⟩
  obtain ⟨e, e1, e2, e3⟩ := hE.2.2.2.2 c
  refine ⟨(tw_j ρ1).comp e, (tw_j_cont ρ1).comp e1, congrArg (tw_j ρ1) e2, fun γ => ?_⟩
  obtain ⟨t, ht⟩ := e3 (galoisSemidirectRight ρ1 γ)
  refine ⟨tw_j ρ1 (galoisSemidirectLeft ρ1 γ * t), (tw_conj ρ1 γ (x c)).trans (congrArg Subtype.val ?_)⟩
  rw [semidirectAction_apply₃, ht, MonoidHom.comp_apply, ← map_inv, ← map_mul, ← map_mul]
  congr 1
  group

end
end AbsoluteGrothendieck.SmoothCurveNoNode.TowerAssembly₂
