import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.VertexGroupTransport
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.ConjugateOpenSubgroup

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.Top
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.ProPTreeDecomposition AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.Top MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem stableClassGraphOfGroups_of_tree_steps (hTD : ExistsTreeNoPartCoboundary p) (hRE : ExistsRepresentatives p) (hV : VertexGroupsMarkedByEdges p) (hCO : ConnectednessViaSurjection p)
    (hPE : FixesEdgeAtVertex p) (hST : FixesTwoVerticesFixesEdge p) (hNE : NearOneKeepsStabilisers p) (hU : CrossingHomNeZero p) (hX : EdgeDualKillsStabilisers p) :
    StableClassGraphOfGroups p := by
  intro H0 F _ _ _ _ _ _ ρ g a b hC k z hk hK hz
  obtain ⟨⟨hp, hH0, hP, -, hA, -⟩, hS, -⟩ := hC
  obtain ⟨V, _, _, _, _, _, _, o, t, hT, hRd, hN⟩ := hTD F g a b k z hK
  obtain ⟨R, r, ωs, xs, hRe⟩ := hRE F k z V o t hT
  obtain ⟨gv, nv, α, β, y, hM, -⟩ := hV hp F g a b k z V o t hK hk hT hRd hN R r ωs xs hRe
  have hPa : Paired z (fun ω => stabilizer F (r ω)) (fun s => ωs (s, false)) (fun s => ωs (s, true))
      (fun s => xs (s, false)) (fun s => xs (s, true)) nv y := by
    intro v
    obtain ⟨φ, hφ⟩ := (hM v).2
    refine ⟨φ.trans (Equiv.subtypeEquivRight fun f => by rw [cond_flag_snd_eq]), fun e => ?_⟩
    obtain ⟨u, hu, he⟩ := hφ e
    refine ⟨u, hu, ?_⟩
    rw [he, cond_flag_snd_eq xs]
    rfl
  have hcl : ∀ v : V, IsClosed (stabilizer F v : Set F) := fun v =>
    isClosed_eq (continuous_id.smul continuous_const) continuous_const
  refine ⟨R, _, _, _, _, _, gv, nv, α, β, y,
    graphOf_of_paired p hPa (fun v => ⟨hcl _, (hM v).1⟩) (fun b => b.elim0) ?_, hPa, fun v => ⟨?_, ?_⟩, ?_⟩
  · intro bb h1 h2 h3
    exact hCO F k z V o t hT R r ωs xs hRe F (MonoidHom.id F) continuous_id Function.surjective_id bb h1
      h2 h3
  · obtain ⟨W, -, hWo, hW⟩ := hNE F g a b k z V o t hK hT hRd hN
    obtain ⟨U, hUo, hU1, hUp⟩ := grp_loc_triv p ρ hA W hWo
    obtain ⟨H, hHo, hH0', hH⟩ := AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂.mv_sub p hH0 (P := fun σ => σ ∈ U) (hUo.mem_nhds hU1)
    choose Hs hHs hHs0 hHk using hz
    refine ⟨H ⊓ ⨅ s, Hs s, ?_, inf_le_left.trans hH0', fun σ hσ => ?_⟩
    · rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact hHo.inter (isOpen_iInter_of_finite hHs)
    · exact hW (ρ σ) (continuous_action_mulAut p hA σ) (fun s => hHk s σ (Subgroup.mem_iInf.1 hσ.2 s))
        (hUp σ (hH σ hσ.1)) (r v)
  · intro d hdc
    obtain ⟨f, hf, v1, hv1, hdv⟩ := hPE hST F k z V o t hP hT R r ωs xs hRe v d d.2 hdc
    obtain ⟨φ, hφ⟩ := (hM v).2
    obtain ⟨v2, hv2, he⟩ := hφ (φ.symm ⟨f, hf⟩)
    rw [Equiv.apply_symm_apply] at he
    refine ⟨φ.symm ⟨f, hf⟩, ⟨v1 * v2⁻¹, mul_mem hv1 (inv_mem hv2)⟩,
      AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension.mem_cyc_of_coe_mem_cyc₂ _ (hcl _) ?_⟩
    have h7 := cyc_conj_eq_cyc_conj (v1 * v2⁻¹) he
    rw [show v1 * v2⁻¹ * (v2 * ((xs f)⁻¹ * z f.1 * xs f) * v2⁻¹) * (v1 * v2⁻¹)⁻¹ =
      v1 * ((xs f)⁻¹ * z f.1 * xs f) * v1⁻¹ by group] at h7
    rw [← h7] at hdv
    exact hdv
  · intro s hs l hl v d hd
    exact hX hU F g a b k z V o t hP hS hT hK.2.2.1 hN s hs l hl (r v) d hd
end
end AbsoluteGrothendieck.ClosedSurfaceGroups.Top
