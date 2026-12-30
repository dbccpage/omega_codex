import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.NodeGraph.TreeStabilisers

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProPTreeDecomposition MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D] [T2Space D]
  [TotallyDisconnectedSpace D] {k : ℕ} {c : Fin k → D}
  {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V]
  [MulAction D V] [ContinuousSMul D V] {o t : procyclicCosetSpace c → V}

theorem pre_uniq (hST : FixesTwoVerticesFixesEdge p) (hP : ProP p D) (hT : isProfiniteTreeModP p c V o t) (Γ : Subgroup D)
    (hΓ : IsClosed (Γ : Set D)) (hnp : ∀ z, ¬ Γ ≤ Cyc z) {v v' : V} (hv : ∀ g ∈ Γ, g • v = v)
    (hv' : ∀ g ∈ Γ, g • v' = v') : v = v' := by
  by_contra hne
  obtain ⟨⟨s, q⟩, -, he⟩ := hST D k c V o t hP hT Γ v v' hΓ hne (fun g hg => ⟨hv g hg, hv' g hg⟩)
  induction q using QuotientGroup.induction_on with
  | H x => exact hnp _ (fun g hg => (smul_edge_eq_iff_mem_cyc s x g).1 (he g hg))

omit [CompactSpace V] [T2Space V] [TotallyDisconnectedSpace V] [ContinuousSMul D V] in
theorem pre_ne_ends (hT : isProfiniteTreeModP p c V o t) (e : procyclicCosetSpace c) : o e ≠ t e := by
  intro h
  obtain ⟨f, hf⟩ := hT.2.2.2.2.2.2 (LocallyConstant.const _ 1)
  have := hf e
  rw [h, sub_self] at this
  exact one_ne_zero this.symm

theorem pre_ends (hST : FixesTwoVerticesFixesEdge p) (hP : ProP p D) (hT : isProfiniteTreeModP p c V o t) (hm : ∀ s, MaxCyc (c s))
    (hnc : ∀ s s', s ≠ s' → ¬ ConjCyc (c s) (c s'))
    (hmal : ∀ (s : Fin k) (u : D), u ∉ Cyc (c s) → Cyc (c s) ⊓ Cyc (u * c s * u⁻¹) = ⊥)
    (s : Fin k) (x : D) (w : V) (hw : ∀ z ∈ Cyc (x * c s * x⁻¹), z • w = w) :
    w = o ⟨s, QuotientGroup.mk x⟩ ∨ w = t ⟨s, QuotientGroup.mk x⟩ := by
  by_cases ho : w = o ⟨s, QuotientGroup.mk x⟩
  · exact Or.inl ho
  right
  have hΓ : IsClosed ((Cyc (x * c s * x⁻¹) : Subgroup D) : Set D) := Subgroup.isClosed_topologicalClosure _
  have hfe : ∀ g ∈ Cyc (x * c s * x⁻¹), g • o ⟨s, QuotientGroup.mk x⟩ = o ⟨s, QuotientGroup.mk x⟩ :=
    fun g hg => by rw [← hT.2.2.1, (smul_edge_eq_iff_mem_cyc s x g).2 hg]
  obtain ⟨⟨s', q⟩, hq, he'⟩ := hST D k c V o t hP hT _ w _ hΓ ho (fun g hg => ⟨hw g hg, hfe g hg⟩)
  induction q using QuotientGroup.induction_on with
  | H x' =>
    have h1 : Cyc (x * c s * x⁻¹) ≤ Cyc (x' * c s' * x'⁻¹) := fun g hg => (smul_edge_eq_iff_mem_cyc s' x' g).1 (he' g hg)
    have hmx : MaxCyc (x * c s * x⁻¹) := by
      have := as_max (MulAut.conj x) ((continuous_const.mul continuous_id).mul continuous_const) (hm s)
      rwa [MulAut.conj_apply] at this
    have heq : Cyc (x' * c s' * x'⁻¹) = Cyc (x * c s * x⁻¹) := le_antisymm (hmx.2 _ h1) h1
    have hcc : Cyc (c s') = Cyc ((x'⁻¹ * x) * c s * (x'⁻¹ * x)⁻¹) := by
      have := cyc_conj_eq_cyc_conj x'⁻¹ heq
      rwa [show x'⁻¹ * (x' * c s' * x'⁻¹) * x'⁻¹⁻¹ = c s' by group,
        show x'⁻¹ * (x * c s * x⁻¹) * x'⁻¹⁻¹ = (x'⁻¹ * x) * c s * (x'⁻¹ * x)⁻¹ by group] at this
    have hss : s' = s := by
      by_contra h
      exact hnc s s' (Ne.symm h) ⟨_, hcc⟩
    subst hss
    have hu : x'⁻¹ * x ∈ Cyc (c s') := by
      by_contra hu
      have hb := hmal s' _ hu
      rw [← hcc, inf_idem] at hb
      exact (hm s').1 (Subgroup.mem_bot.1 (hb ▸ grp_self (c s')))
    have hee : (⟨s', QuotientGroup.mk x'⟩ : procyclicCosetSpace c) = ⟨s', QuotientGroup.mk x⟩ := by
      rw [(QuotientGroup.eq (s := Cyc (c s'))).2 hu]
    rw [hee] at hq
    rcases hq with h | h
    · exact absurd h.symm ho
    · exact h.symm
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups
