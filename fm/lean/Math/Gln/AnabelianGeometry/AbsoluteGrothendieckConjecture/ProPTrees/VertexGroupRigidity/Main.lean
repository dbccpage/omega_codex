import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ClassPreservationStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.OpenNormalLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Main

namespace AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupRigidity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V]
  [T2Space V] [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

theorem nr_closed (v : V) : IsClosed (stabilizer F v : Set F) :=
  isClosed_eq (continuous_id.smul continuous_const) continuous_const

theorem nr_one (hS : FixesTwoVerticesFixesEdge p) (hP : ProP p F) (hT : isProfiniteTreeModP p c V o t) (hM : ∀ s, MaxCyc (c s))
    (hR : isReducedTree c V o t) {v v' : V} (h : ∀ z ∈ stabilizer F v, z • v' = v') : v = v' := by
  by_contra hne
  obtain ⟨⟨s', q⟩, -, he⟩ := hS F k c V o t hP hT (stabilizer F v) v v' (nr_closed v) hne
    fun z hz => ⟨hz, h z hz⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨f, x, hx⟩ := exists_smul_edgeEnd_eq p c o t hT v
  have hG : ∀ z, z • baseEdgeEndpoint c o t f = baseEdgeEndpoint c o t f → z ∈ Cyc (x⁻¹ * a * c s' * (x⁻¹ * a)⁻¹) := by
    intro z hz
    have h1 := he (x * z * x⁻¹) (by
      rw [mem_stabilizer_iff, ← hx, mul_smul, inv_smul_smul, mul_smul, hz])
    have h2 : ((x * z * x⁻¹ * a : F) : F ⧸ Cyc (c s')) = (a : F ⧸ Cyc (c s')) :=
      eq_of_heq (Sigma.mk.inj h1).2
    have h3 := conj_mem_cyc_conj_of_mem₂ (x⁻¹ * a) (QuotientGroup.eq.1 h2.symm)
    rwa [show x⁻¹ * a * (a⁻¹ * (x * z * x⁻¹ * a)) * (x⁻¹ * a)⁻¹ = z by group] at h3
  have h4 := (hM f.1).2 _ (cyc_le_cyc_of_mem (hG _ (SharpEdgeCount.smul_edge_endpoint_eq_of_mem_cyc p c o t hT f.1 f.2 _ (self_mem_cyc₃ _))))
  obtain ⟨s, _ | _⟩ := f
  · obtain ⟨y, hy, hy'⟩ := (hR s).1
    exact hy (h4 (hG y hy'))
  · obtain ⟨y, hy, hy'⟩ := (hR s).2
    exact hy (h4 (hG y hy'))

theorem nr_sep (v v' : V) (h : ∀ x : F, ¬ ∀ z ∈ stabilizer F v, z • (x • v') = x • v') :
    ∃ W : Subgroup F, W.Normal ∧ IsOpen (W : Set F) ∧
      ∀ x : F, ¬ ∀ z ∈ stabilizer F v, ∃ w ∈ W, w • (x • v') = z • (x • v') := by
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := tr_lim (F := F)
    (fun W => {x : F | ∀ z ∈ stabilizer F v, ∃ w ∈ W, w • (x • v') = z • (x • v')})
    (fun W _ hWo => by
      have e : {x : F | ∀ z ∈ stabilizer F v, ∃ w ∈ W, w • (x • v') = z • (x • v')} =
          ⋂ z : stabilizer F v, {x : F | ∃ w ∈ W, w • (x • v') = (z : F) • (x • v')} := by
        ext y
        simp only [Set.mem_iInter, Subtype.forall]
        rfl
      rw [e]
      refine isClosed_iInter fun z => ?_
      have hS : IsClosed {q : F × F | q.1 ∈ W ∧ q.1 • (q.2 • v') = (z : F) • (q.2 • v')} :=
        ((W.isClosed_of_isOpen hWo).preimage continuous_fst).inter
          (isClosed_eq (continuous_fst.smul (continuous_snd.smul continuous_const))
            ((continuous_snd.smul continuous_const).const_smul _))
      convert isClosedMap_snd_of_compactSpace _ hS using 1
      ext y
      exact ⟨fun ⟨w, h1, h2⟩ => ⟨(w, y), ⟨h1, h2⟩, rfl⟩, fun ⟨q, ⟨h1, h2⟩, h3⟩ => ⟨q.1, h1, h3 ▸ h2⟩⟩)
    (fun W hn ho => hno W hn ho)
    (fun W W' hW y hy z hz => by
      obtain ⟨w, hw, e⟩ := hy z hz
      exact ⟨w, hW hw, e⟩)
  exact h x fun z hz => tr_sep (F := F) _ _ fun W hn ho => hx W hn ho z hz
end

theorem nr_near_of (hMo : TransportStatement p) (hC : CoboundaryOnStabilisers p) (hF : CoboundaryFixesVertex p) (hS : FixesTwoVerticesFixesEdge p)
    (hRe : ExistsRepresentatives p) : NearOneKeepsStabilisers p := by
  classical
  intro F _ _ _ _ _ _ g a b k c V _ _ _ _ _ _ o t H hT hR hN
  obtain ⟨R, r, ωs, xs, hcov, hdist, -⟩ := hRe F k c V o t hT
  have hone := fun v v' => nr_one p hS H.1 hT H.2.2.1 hR (v := v) (v' := v')
  choose W hWn hWo hW using fun q : {q : Fin R × Fin R // q.1 ≠ q.2} =>
    nr_sep (F := F) (r q.1.1) (r q.1.2) fun x hx => q.2 (hdist _ _ x (hone _ _ hx).symm).symm
  refine ⟨⨅ q, W q, Subgroup.normal_iInf_normal hWn, ?_, fun φ hφ hk hφW v => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite hWo
  have hφ' : Continuous (φ⁻¹ : MulAut F) :=
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := φ.toEquiv) hφ
  have hk' : ∀ s, ConjCyc (c s) ((φ⁻¹ : MulAut F) (c s)) := fun s => by
    have := conjCyc_map ((φ⁻¹ : MulAut F) : F →* F) hφ' (hk s)
    simp only [MonoidHom.coe_coe, MulAut.inv_apply_self] at this
    exact conjCyc_symm₂ this
  obtain ⟨v', h1⟩ := hMo hC hF F g a b k c V o t H.1 H.2.1 hT H.2.2.1 hN φ hφ hk v
  obtain ⟨v'', h2⟩ := hMo hC hF F g a b k c V o t H.1 H.2.1 hT H.2.2.1 hN φ⁻¹ hφ' hk' v'
  have h3 : v = v'' := hone _ _ fun z hz => by
    have := h2 (φ z) (h1 z hz)
    rwa [MulAut.inv_apply_self] at this
  subst h3
  obtain ⟨ω, x, rfl⟩ := hcov v
  obtain ⟨ω', x', rfl⟩ := hcov v'
  have h4 : ω = ω' := by
    by_contra hne
    refine hW ⟨(ω, ω'), hne⟩ (x⁻¹ * x') fun z hz => ?_
    have hz' : x * z * x⁻¹ ∈ stabilizer F (x • r ω) := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_smul, mul_smul, mem_stabilizer_iff.1 hz]
    have h5 := h1 _ hz'
    have h6 := Subgroup.mem_iInf.1 (hφW (x * z * x⁻¹)) ⟨(ω, ω'), hne⟩
    refine ⟨x⁻¹ * (φ (x * z * x⁻¹) * ((x * z * x⁻¹)⁻¹ * φ (x * z * x⁻¹))⁻¹ * (φ (x * z * x⁻¹))⁻¹) * x⁻¹⁻¹,
      (hWn _).conj_mem _ ((hWn _).conj_mem _ (inv_mem h6) _) _, ?_⟩
    conv_lhs => rw [mul_smul x⁻¹ x', ← h5]
    simp only [smul_smul]
    congr 1
    group
  subst h4
  refine ⟨x * x'⁻¹, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · have h5 : φ z • (x' • r ω) = x' • r ω := by
      have := congrArg (fun w => (x' * x⁻¹) • w) (mem_stabilizer_iff.1 hz)
      simp only [smul_smul] at this ⊢
      rw [show x' * x⁻¹ * x = x' by group,
        show x' * x⁻¹ * (x * x'⁻¹ * φ z * (x * x'⁻¹)⁻¹ * x) = φ z * x' by group] at this
      exact this
    have := h2 _ h5
    rwa [MulAut.inv_apply_self] at this
  · have := congrArg (fun w => (x * x'⁻¹) • w) (h1 z hz)
    simp only [smul_smul] at this
    rw [mem_stabilizer_iff, smul_smul,
      show x * x'⁻¹ * φ z * (x * x'⁻¹)⁻¹ * x = x * x'⁻¹ * (φ z * x') by group, this]
    congr 1
    group
end
end AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupRigidity
