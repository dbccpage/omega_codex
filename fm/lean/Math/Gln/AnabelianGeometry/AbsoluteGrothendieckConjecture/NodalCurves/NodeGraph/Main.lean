import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.FlagFolding
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.VertexGroupRetraction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.VertexAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.RetractionSwap

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem pre_of (hDl : pre_DeltaS p) (hA : graphOfGroupsFromDouble p) : Pre_Cut p := by
  intro hPT hMV hp F _ _ _ _ _ _ g n α β x k c hP hM hc hnc hAdm
  obtain ⟨D, _, _, _, _, _, _, A, B, i, i', r, t, c0, hD, h1⟩ := SurfaceGroupDouble.dbl_main p F g n α β x hP hM
  obtain ⟨r0, τ, hr0, hri, hri', hrt, hτ, hτi, hτi', hτt, hinv, hrτ⟩ := pre_swap p hP hD
  have hdl : pre_Dlt x i i' := hDl hPT F g n α β x hP hM D _ A B i i' r t c0 hD
  have hK := hAdm D _ A B i i' r t c0 hD h1
  have hPD : ProP p D := hD.1
  have hi : Continuous i := hD.2.2.1
  have hi' : Continuous i' := hD.2.2.2.1
  have hrel : ∀ b, i (x b) = t b * i' (x b) * (t b)⁻¹ := hD.2.2.2.2.2.2.2.2.1
  have hm := hK.2.2.1
  have hnc := hK.2.2.2.1
  have hmal : ∀ (s : Fin (n + (k + k))) (u : D), u ∉ Cyc (Fam i i' x c s) →
      Cyc (Fam i i' x c s) ⊓ Cyc (u * Fam i i' x c s * u⁻¹) = ⊥ := fun s u hu =>
    (AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic.procyclicSubgroupProperties_holds p).2.2.2.2.2.1 D _ A B hPD hD.2.1 _ _ (hm s) hu
  have hST := Top.fixesTwoVerticesFixesEdge_holds p
  obtain ⟨V, _, _, _, _, _, _, o, t', hT, hRd, hN⟩ := Top.existsTreeNoPartCoboundary_holds p D _ A B _ (Fam i i' x c) hK
  obtain ⟨R, rr, ωs, xs, hRe⟩ := EffectiveTreeProperty.tr_reps_main p D _ (Fam i i' x c) V o t' hT
  have hk : 0 < n + (k + k) := by have := hM.1; omega
  obtain ⟨gv, nv, α', β', y, hVM, hcnt⟩ :=
    Top.vertexGroupsMarkedByEdges_holds p hp D _ A B _ _ V o t' hK hk hT hRd hN R rr ωs xs hRe
  have hside : ∀ v : V, stabilizerInConjImage i v ∨ stabilizerInConjImage i' v := fun v => by
    obtain ⟨s, h | h⟩ := VertexGroupSides.s2_side_main p (Top.coboundaryOnStabilisers_holds p) F g n α β x hP hM D _ A B i i' r t c0 hD _
      (Fam i i' x c) (Fin.castAdd _) V o t' (pre_fam_b i i' x c) (Fin.castAdd_injective _ _) hm hT hN v
    exacts [Or.inl ⟨s, h⟩, Or.inr ⟨s, h⟩]
  obtain ⟨σ, hss, hsg, hst⟩ := pre_sig p hMV hST _ A B hPD hD.2.1 hT hRd hm hN τ hτ hinv (pre_eps n k)
    (pre_eps_cc i i' x c τ t hτi hτi' hrel)
  obtain ⟨σb, h, hh, hbb, hbst, hfold⟩ := pre_bar τ σ hss hsg hst hRe.1 hRe.2.1
  exact hA F g n k x c R (fun ω => stabilizerInConjImage i (rr ω)) (fun ω => (stabilizer D (rr ω)).map r0) gv nv
    (fun ω j => r0.subgroupMap _ (α' ω j)) (fun ω j => r0.subgroupMap _ (β' ω j))
    (fun ω j => r0.subgroupMap _ (y ω j)) ωs (fun f => r0 (xs f)) σb (fun ω => r0 (h ω)) hM.1
    (fun ω => vertex_marking_map_retraction p r0 hr0 hri hri' ω (hVM ω) (hside _))
    (pre_push_mem p r0 hr0 hri hri' hT hRe)
    (fun j s => node_edge_ends_sides p hRe.2.2 hside hdl hT r0 hr0 hri hri' hi hi' (fun j => (hc j).2) j s)
    (fun b => (cusp_edge_exactly_one_end_on_side p hRe.2.2 hside hST hPD hT hm hnc hmal τ hτ hinv σ hss hsg hst hRd hdl hτi hτi'
      t hτt hrel b).1)
    (fun ω => ⟨hbb ω, mirror_side_iff_not_side p hside hdl hT hRd hm τ hinv hτi hτi' σ hss hst σb h hh ω⟩)
    (fun ω _ d => pre_push_conj τ σb h r0 hrτ hinv hbst ω d) hcnt
    (fun j => edge_flags_fold p hRe.2.2 hST hPD hT hm hnc hmal τ hτ hinv σ hss hsg hst hτi σb h r0 hrτ hfold j)
    (fun b s _ => cusp_flag_fold p hRe.2.2 hside hST hPD hT hm hnc hmal τ hτ hinv σ hss hsg hst hτi σb h r0
      hrτ hfold hRd hdl hτi' t hτt hrel hrt b s)
    (fun bb h1 h2 h3 => EffectiveTreeProperty.tr_conn_main p D _ (Fam i i' x c) V o t' hT R rr ωs xs hRe F r0 hr0
      (fun u => ⟨i u, hri u⟩) bb h1 (fun ω u d hd => h2 ω u _ ⟨d, hd, rfl⟩) h3)
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
