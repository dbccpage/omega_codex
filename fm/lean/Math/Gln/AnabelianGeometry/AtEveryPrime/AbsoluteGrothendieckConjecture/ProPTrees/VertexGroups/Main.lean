import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroups.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements


namespace AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ MulAction

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem vertexGroupsMarkedByEdges_of_steps_atEveryPrime (hREL : VertexEdgeRelationWithUnitsAtEveryPrime p) (hCNT : CountStatement p) (hKernelFiniteRank : VertexGroupRankSum p) (hconnectingJumps : ConnectingMapJumps p)
    (hFreeFundamentalGroup : FreenessStep p) (hFD : FD_Cut p) (hLVL : TreeForOpenNormalSubgroup p) (hA3 : AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.MarkedRelatorNormalForm p) : VertexGroupsMarkedByEdgesAtEveryPrime p := by
  intro hp2 F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t H hk hT hRed hN R r ωs xs hR
  classical
  have hP := H.1
  have hS := H.2.1
  have hM := H.2.2.1
  have hc1 : ∀ s, c s ≠ 1 := fun s => (hM s).1
  obtain ⟨ε, hε⟩ := hREL hp2 F g a b k c V o t hP hS hT hM hRed hN R r ωs xs hR
  let cf : Fin k × Bool → F := fun f => (xs f)⁻¹ * c f.1 * xs f
  have hcf : ∀ ω (f : {f : Fin k × Bool // ωs f = ω}), cf f ∈ stabilizer F (r ω) := fun ω f => by
    have h := flag_edge_mem_vertex_stabilizer p hT hR f.1
    rwa [f.2] at h
  choose R' v hv h2 using fun ω => vertex_stabilizer_free_two_le_rank p hLVL hFreeFundamentalGroup hFD H hk hT hRed hN hR ω
  choose m hφ using fun ω => exists_equiv_fin_flags_at_vertex p hT hR ω
  let φ : ∀ ω, Fin (m ω + 1) ≃ {f : Fin k × Bool // ωs f = ω} := fun ω => (hφ ω).some
  have hrel : ∀ ω l, IsHom p (stabilizer F (r ω)) l →
      ∑ e, ((ε (φ ω e) : ℤ_[p]ˣ) : ℤ_[p]) * l (cf (φ ω e)) = 0 := fun ω l hl => by
    rw [← sum_flags_at_vertex_eq_sum_equiv ωs ω (φ ω) (fun f => (ε f : ℤ_[p]) * l (cf f))]
    exact hε ω l hl
  have hmod : ∀ ω h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h →
      ∑ f ∈ Finset.univ.filter (fun f => ωs f = ω), PadicInt.toZMod (ε f : ℤ_[p]) * h (cf f) = 0 := by
    intro ω h hh
    have hGc := isClosed_vertex_stabilizer₂ (F := F) (r ω)
    have : CompactSpace (stabilizer F (r ω)) := isCompact_iff_compactSpace.mp hGc.isCompact
    choose E hEc hE1 hEx using fun e => exists_padicPower_in_closed_subgroup p hP hGc (hcf ω (φ ω e))
    rw [sum_flags_at_vertex_eq_sum_equiv ωs ω (φ ω) (fun f => PadicInt.toZMod (ε f : ℤ_[p]) * h (cf f))]
    exact edge_relation_modP_of_padic p (fun e => cf (φ ω e)) (fun e => hcf ω (φ ω e)) (fun e => ε (φ ω e)) E hEc
      (fun e => Subtype.ext (hE1 e)) (v ω) (hv ω) (hrel ω) h hh
  have hεb0 : ∀ f, PadicInt.toZMod (ε f : ℤ_[p]) ≠ 0 := fun f => toZMod_units_ne_zero p (ε f)
  have hC := hCNT hconnectingJumps F g a b k c V o t hP hS hT R r ωs xs hR hc1 hk _ hεb0 hmod
  have hRk := hKernelFiniteRank hconnectingJumps F g a b k c V o t hP hS hT R r ωs xs hR hc1 hk _ hεb0 hmod
  have hloc : ∀ ω, ∃ (g' : ℕ) (α β : Fin g' → stabilizer F (r ω)) (y : Fin (m ω + 1) → stabilizer F (r ω)),
      CuspsAreEdgeGroupsAtVertex p c r ωs xs ω α β y ∧
        Module.finrank (ZMod p) (locallyConstantHomsZMod p (stabilizer F (r ω))) = 2 * g' + m ω := by
    intro ω
    have hback : ∀ P : Fin k × Bool → Prop, (∀ e, P (φ ω e)) → ∀ f, ωs f = ω → P f := by
      intro P h0 f hf
      have := h0 ((φ ω).symm ⟨f, hf⟩)
      rwa [Equiv.apply_symm_apply] at this
    have hAL : ∀ ξ : Fin (m ω + 1) → ZMod p,
        ∑ e, PadicInt.toZMod ((ε (φ ω e) : ℤ_[p]ˣ) : ℤ_[p]) * ξ e = 0 →
        ∃ h, isLocallyConstantHomZMod p (stabilizer F (r ω)) h ∧ ∀ e, h (cf (φ ω e)) = ξ e := by
      intro ξ hξ
      let ξ' : Fin k × Bool → ZMod p := fun f => if hf : ωs f = ω then ξ ((φ ω).symm ⟨f, hf⟩) else 0
      have hξ' : ∀ e, ξ' (φ ω e) = ξ e := fun e => by simp [ξ', (φ ω e).2]
      obtain ⟨h, hh, hhv⟩ := (hC ω).1 ξ' (by
        rw [sum_flags_at_vertex_eq_sum_equiv ωs ω (φ ω) (fun f => PadicInt.toZMod (ε f : ℤ_[p]) * ξ' f), ← hξ]
        exact Finset.sum_congr rfl fun e _ => by rw [hξ'])
      exact ⟨h, hh, fun e => (hhv _ (φ ω e).2).trans (hξ' e)⟩
    obtain ⟨g', α, β, y, hMk, hcyc, hfr⟩ := free_subgroup_marked_of_edge_relation p hA3 hP _ (isClosed_vertex_stabilizer₂ (r ω)) (v ω) (hv ω) (h2 ω)
      (fun e => cf (φ ω e)) (fun e => hcf ω (φ ω e)) (fun e => ε (φ ω e)) (hrel ω) hAL
      (fun h hh h0 hT' => (hC ω).2 h hh (hback _ h0) fun h' hh' h'0 => by
        obtain ⟨T, h1, h2', h3⟩ := hT' h' hh' (fun e => h'0 _ (φ ω e).2)
        exact ⟨T, h1, h2', hback _ h3⟩)
    exact ⟨g', α, β, y, ⟨hMk, φ ω, hcyc⟩, hfr⟩
  choose g' α β y hV hfr using hloc
  refine ⟨g', fun ω => m ω + 1, α, β, y, hV, ?_⟩
  have hcd : ∀ ω, Fintype.card {f : Fin k × Bool // ωs f = ω} = m ω + 1 := fun ω => by
    rw [← Fintype.card_congr (φ ω), Fintype.card_fin]
  have hsumc : ∑ ω, (m ω + 1) = 2 * k := by
    simp only [← hcd]
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv ωs)]
    simp [mul_comm]
  simp only [hfr] at hRk
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hRk
  rw [Finset.sum_add_distrib] at hsumc
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsumc
  omega

end

end AbsoluteGrothendieck.ProPTreeDecomposition.MarkedVertexGroups
