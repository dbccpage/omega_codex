import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.VertexFlagGroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.GraphContraction.FixedEdges

namespace AbsoluteGrothendieck.LevelTreeComparison.Gd
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Pt AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k n : ℕ} {x : Fin n → F} {G : CuspidalGraphOfGroups F k n}

theorem edge_fix {c : Fin k → F} {d g : F} {e : Fin k} (h : g⁻¹ * d * g ∈ Cyc (c e)) :
    d • (⟨e, (g : F ⧸ Cyc (c e))⟩ : procyclicCosetSpace c) = ⟨e, (g : F ⧸ Cyc (c e))⟩ := by
  have h1 : ((d * g : F) : F ⧸ Cyc (c e)) = g := (QuotientGroup.eq.2 (by rwa [← mul_assoc])).symm
  show (⟨e, ((d * g : F) : F ⧸ Cyc (c e))⟩ : procyclicCosetSpace c) = _
  rw [h1]

theorem edge_classes_of_presentation (hp : p ≠ 2) (hP : ProP p F) (hS : G.Str p x) (hC : G.Conn p) (hR : G.Pres p) : G.Cls x := by
  rcases k with _ | k
  · exact ⟨fun e => e.elim0, fun e => e.elim0⟩
  obtain ⟨V, _, _, _, _, _, _, o, t, w, hT, hst, -, hdis, hend⟩ := pt_tree hP hS hC hR 0
  have hen : ∀ (b : Bool) (e : Fin (k + 1)) (s : F), treeEdgeEnd o t (b, ⟨e, (s : F ⧸ Cyc (G.c e))⟩) =
      (s * halfEdgeConjugator G e b) • w (G.vx (Sum.inl (e, b))) := by
    intro b e s
    have h1 : (⟨e, (s : F ⧸ Cyc (G.c e))⟩ : procyclicCosetSpace G.c) = s • baseEdge G.c e := by
      show _ = (⟨e, ((s * 1 : F) : F ⧸ Cyc (G.c e))⟩ : procyclicCosetSpace G.c)
      rw [mul_one]
    rw [h1, mul_smul]
    cases b
    · exact (hT.2.2.1 s _).trans (congrArg _ (hend e).1)
    · exact (hT.2.2.2.1 s _).trans (congrArg _ ((hend e).2.trans (one_smul F _).symm))
  have hfl : ∀ (d f s : F) (b0 : GraphFlag (k + 1) n) (b : Bool) (e : Fin (k + 1)), d ≠ 1 → f⁻¹ * d * f ∈ Cyc (G.y b0) →
      d • (⟨e, (s : F ⧸ Cyc (G.c e))⟩ : procyclicCosetSpace G.c) = ⟨e, (s : F ⧸ Cyc (G.c e))⟩ →
      treeEdgeEnd o t (b, ⟨e, (s : F ⧸ Cyc (G.c e))⟩) = f • w (G.vx b0) →
      Sum.inl (e, b) = b0 ∧ f⁻¹ * (s * halfEdgeConjugator G e b) ∈ Cyc (G.y (Sum.inl (e, b))) := by
    intro d f s b0 b e hd h1 h2 h3
    rw [hen, ← inv_smul_eq_iff, smul_smul] at h3
    have h4 := hdis _ _ _ h3
    refine (flag_groups_malnormal_at_vertex hp hP hS _).2 b0 _ _ h4.symm (by rw [← hst, mem_stabilizer_iff, h3, h4]) ?_
      ((mem_cyc_edge_iff_halfEdge hS.2.1 e b _).1 (pt_fix_edge h2)) (by convert h1 using 1; group)
    intro h
    apply hd
    have h5 : d = s * halfEdgeConjugator G e b * ((halfEdgeConjugator G e b)⁻¹ * (s⁻¹ * d * s⁻¹⁻¹) * halfEdgeConjugator G e b) * (s * halfEdgeConjugator G e b)⁻¹ := by group
    rw [h5, h, mul_one, mul_inv_cancel]
  have hone : ∀ d : F, d ≠ 1 → ∀ z z' : procyclicCosetSpace G.c, d • z = z → d • z' = z' → z = z' := by
    intro d hd
    refine fixed_edge_unique p hP hT d ?_
    rintro ⟨b, e, q⟩ ⟨b', e', q'⟩ h1 h2 h3
    induction q using QuotientGroup.induction_on with | _ s => ?_
    induction q' using QuotientGroup.induction_on with | _ s' => ?_
    obtain ⟨h4, h5⟩ := hfl d (s' * halfEdgeConjugator G e' b') s (Sum.inl (e', b')) b e hd (by
      convert (mem_cyc_edge_iff_halfEdge hS.2.1 e' b' _).1 (pt_fix_edge h2) using 1
      group) h1 (h3.trans (hen _ _ _))
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Sum.inl.inj h4)
    have h6 : (s' : F ⧸ Cyc (G.c e)) = s := QuotientGroup.eq.2 ((mem_cyc_edge_iff_halfEdge hS.2.1 e b _).2 (by
      convert h5 using 1
      group))
    rw [h6]
  have hc1 : ∀ e, G.c e ≠ 1 := fun e => (flag_groups_malnormal_at_vertex hp hP hS _).1
  have hmal : ∀ (e e' : Fin (k + 1)) (s : F), s⁻¹ * G.c e * s ∈ Cyc (G.c e') → e = e' ∧ s ∈ Cyc (G.c e) := by
    intro e e' s h
    have h1 := hone _ (hc1 e) _ _ (edge_fix (g := 1) (e := e) (by simpa using grp_self _)) (edge_fix h)
    obtain rfl : e = e' := congrArg Sigma.fst h1
    exact ⟨rfl, by simpa using QuotientGroup.eq.1 (sigma_mk_injective (β := fun i => F ⧸ Cyc (G.c i)) h1)⟩
  refine ⟨fun e => ⟨⟨hc1 e, fun c' h => grp_le_of_mem (hmal e e c' ?_).2⟩, ?_⟩, fun e e' hne ⟨s, hs⟩ =>
    hne (hmal e e' s⁻¹ ?_).1⟩
  · rw [mul_assoc, grp_cyc_comm (h (grp_self _)) (grp_self c'), inv_mul_cancel_left]
    exact grp_self _
  · rintro ⟨j, s, h⟩
    obtain ⟨u, hu⟩ := hS.2.2 j
    have h1 : (s * u⁻¹)⁻¹ * G.c e * (s * u⁻¹) ∈ Cyc (G.y (Sum.inr j)) := by
      rw [hu, mem_cyc_conj_iff_inv_conj_mem]
      convert (mem_cyc_conj_iff_inv_conj_mem _ _ _).1 h using 1
      group
    have hz := edge_fix (c := G.c) (d := G.c e) (g := 1) (e := e) (by simpa using grp_self _)
    by_cases hne : (s * u⁻¹) • w (G.vx (Sum.inr j)) = treeEdgeEnd o t (true, ⟨e, ((1 : F) : F ⧸ Cyc (G.c e))⟩)
    · exact Sum.inl_ne_inr (hfl _ _ _ _ _ _ (hc1 e) h1 hz hne.symm).1
    obtain ⟨⟨e', q⟩, h2, h3⟩ := ProPTreeDecomposition.EffectiveTreeProperty.tr_star_main p F _ G.c V o t hP hT (Cyc (G.c e)) _ _
      (Subgroup.isClosed_topologicalClosure _) hne fun g hg => ⟨grp_le_of_mem (show G.c e ∈ Cyc (s * u⁻¹ * G.y (Sum.inr j) * (s * u⁻¹)⁻¹) from
        (mem_cyc_conj_iff_inv_conj_mem _ _ _).2 h1) hg |> fun h4 => by
          have h5 := cyc_flag_le_vertexGroup (fun v => (hS.1 v).1) _ ((mem_cyc_conj_iff_inv_conj_mem _ _ _).1 h4)
          rwa [← hst, mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff] at h5,
        (hT.2.2.2.1 g _).symm.trans (congrArg t (edge_fix (by simpa using hg)))⟩
    induction q using QuotientGroup.induction_on with | _ s' => ?_
    rcases h2 with h2 | h2
    · exact Sum.inl_ne_inr (hfl _ _ _ _ false _ (hc1 e) h1 (h3 _ (grp_self _)) h2).1
    · exact Sum.inl_ne_inr (hfl _ _ _ _ true _ (hc1 e) h1 (h3 _ (grp_self _)) h2).1
  · rw [hs, inv_inv]
    exact grp_self _

end
end AbsoluteGrothendieck.LevelTreeComparison.Gd
