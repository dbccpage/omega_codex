import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.EdgeMeasure

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k : ℕ}

theorem tr_edge_stab (c : Fin k → F) (s : Fin k) (g d : F) :
    d • (g • baseEdge c s) = g • baseEdge c s ↔ g⁻¹ * d * g ∈ Cyc (c s) := by
  have e1 : ∀ x : F, x • baseEdge c s = (⟨s, QuotientGroup.mk x⟩ : procyclicCosetSpace c) := fun x => by
    show (⟨s, x • (QuotientGroup.mk 1 : F ⧸ Cyc (c s))⟩ : procyclicCosetSpace c) = _
    rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  have e2 : (d * g)⁻¹ * g = (g⁻¹ * d * g)⁻¹ := by group
  rw [← mul_smul, e1, e1]
  constructor
  · intro h
    have h2 := QuotientGroup.eq.1 (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
    rw [e2] at h2
    exact inv_mem_iff.1 h2
  · intro h
    exact congrArg (Sigma.mk s) (QuotientGroup.eq.2 (by rw [e2]; exact inv_mem_iff.2 h))

theorem tr_conj_inv (c t h : F) (hh : h ∈ Cyc (t * c * t⁻¹)) : t⁻¹ * h * t ∈ Cyc c := by
  have := bi_conj (t * c * t⁻¹) t⁻¹ (t⁻¹ * h * t) (by rw [inv_inv]; group at hh ⊢; exact hh)
  have e : t⁻¹ * (t * c * t⁻¹) * t⁻¹⁻¹ = c := by group
  rwa [e] at this

theorem tr_cyc_stab {V : Type} [TopologicalSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V]
    (d : F) (x : V) (h : d • x = x) : Cyc d ≤ stabilizer F x := by
  apply Subgroup.topologicalClosure_minimal
  · rw [Subgroup.zpowers_le]
    exact h
  · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
end

theorem tr_pert_main : FixesEdgeAtVertex p := by
  intro hStar F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hP hT R r ωs xs hR ω d hd hdc
  obtain ⟨s, g, hdg⟩ := hdc
  have hde : d • (g • baseEdge c s) = g • baseEdge c s := (tr_edge_stab c s g d).2 (tr_conj_inv _ _ _ hdg)
  have hd' : d • r ω = r ω := hd
  obtain ⟨e, he, hfe⟩ : ∃ e, (o e = r ω ∨ t e = r ω) ∧ d • e = e := by
    by_cases h0 : o (g • baseEdge c s) = r ω ∨ t (g • baseEdge c s) = r ω
    · exact ⟨_, h0, hde⟩
    · push Not at h0
      have hs1 := tr_cyc_stab d (r ω) hd'
      have hs2 := tr_cyc_stab d (o (g • baseEdge c s)) (by rw [← hT.2.2.1, hde])
      obtain ⟨e, he, hfix⟩ := hStar F k c V o t hP hT (Cyc d) (r ω) (o (g • baseEdge c s))
        (Subgroup.isClosed_topologicalClosure _) (Ne.symm h0.1) (fun z hz => ⟨hs1 hz, hs2 hz⟩)
      exact ⟨e, he, hfix d (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers d))⟩
  have key : ∀ (f : Fin k × Bool) (h : F), h • baseEdgeEndpoint c o t f = r ω →
      h⁻¹ * d * h ∈ Cyc (c f.1) → ∃ f, ωs f = ω ∧ ∃ v ∈ stabilizer F (r ω),
        d ∈ Cyc (v * ((xs f)⁻¹ * c f.1 * xs f) * v⁻¹) := by
    intro f h hf hh
    have h1 : (h * xs f) • r (ωs f) = r ω := by rw [mul_smul, hR.2.2 f, hf]
    have hω : ωs f = ω := hR.2.1 _ _ _ h1
    refine ⟨f, hω, h * xs f, ?_, ?_⟩
    · show (h * xs f) • r ω = r ω
      rw [hω] at h1
      exact h1
    · have e : h * xs f * ((xs f)⁻¹ * c f.1 * xs f) * (h * xs f)⁻¹ = h * c f.1 * h⁻¹ := by group
      rw [e]
      exact bi_conj _ _ _ hh
  have hE := edge_eq_out_smul_baseEdge c e
  rw [hE] at hfe he
  have hh := (tr_edge_stab c e.1 _ d).1 hfe
  rcases he with ho | ht
  · exact key (e.1, false) _ (by rw [← ho, hT.2.2.1]; rfl) hh
  · exact key (e.1, true) _ (by rw [← ht, hT.2.2.2.1]; rfl) hh
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
