import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {g g' k k' : ℕ} {G : CuspidalGraphOfGroups F k 0} {G' : CuspidalGraphOfGroups F' k' 0}

theorem exists_graphIso_of_vertexGroups_conj (hp : p ≠ 2) (hP : ProP p F) (hG : G.Good p (nl F) g) (hG' : G'.Good p (nl F') g')
    (hR : G.Rig) (hR' : G'.Rig) (φ : F ≃* F') (hφ : Continuous φ)
    (he : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (he' : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e)))
    (hv : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (hv' : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v) :
    ∃ I : CuspidalGraphOfGroups.Iso G G', MapsVertexAndFlagGroups G G' φ I := by
  have hs := as_symm_cont φ hφ
  have hP' : ProP p F' := proP_of_continuous_mulEquiv₂ hφ hP
  have hy : ∀ b : GraphFlag k 0, G.y b ≠ 1 := fun b => (flag_generator_maximal_procyclic hG.1 hG.2.1 b).1
  have hy' : ∀ b : GraphFlag k' 0, G'.y b ≠ 1 := fun b => (flag_generator_maximal_procyclic hG'.1 hG'.2.1 b).1
  have vex := exists_mapsOntoConjugate_vertex hR hv hv'
  have vex' := exists_mapsOntoConjugate_vertex (φ := φ.symm) hR' hv' hv
  obtain ⟨σ, hσ⟩ := exists_equiv_of_rel_total_unique (fun (v : Fin (G.r + 1)) (w : Fin (G'.r + 1)) => ∃ f : F', mapsOntoConjugate φ f (G.D v) (G'.D w))
    vex (fun w => by
      obtain ⟨v, f, hf⟩ := vex' w
      exact ⟨v, _, mapsOntoConjugate_symm hf⟩)
    (fun v w w' ⟨_, h⟩ ⟨_, h'⟩ => (mapsOntoConjugate_vertex_unique hR' h h').1)
    (fun v v' w ⟨_, h⟩ ⟨_, h'⟩ => (mapsOntoConjugate_vertex_unique hR (mapsOntoConjugate_symm h) (mapsOntoConjugate_symm h')).1)
  choose f hf using hσ
  have edge : ∀ e : Fin k, ∃ e' : Fin k', ∀ s : Bool, ∃ s' : Bool,
      flagsCorrespond G G' φ (Sum.inl (e, s)) (Sum.inl (e', s')) := by
    intro e
    obtain ⟨e', h⟩ := he e
    refine ⟨e', fun s => R_edge hG'.1 hR' (hy _) (hf _) (conjCyc_trans h ?_)⟩
    exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : F →* F') hφ (cc_edge hG.1 e s)
  have uq : ∀ (b : GraphFlag k 0) (b₁ b₂ : GraphFlag k' 0), flagsCorrespond G G' φ b b₁ → flagsCorrespond G G' φ b b₂ → b₁ = b₂ :=
    fun _ _ _ h h' => flagsCorrespond_unique hp hP' hG'.1 hR' h h'
  obtain ⟨τ, hτ⟩ := exists_equiv_of_rel_total_unique (flagsCorrespond G G' φ)
    (by
      rintro (⟨e, s⟩ | j)
      · obtain ⟨e', h⟩ := edge e
        obtain ⟨s', h'⟩ := h s
        exact ⟨_, h'⟩
      · exact j.elim0)
    (by
      rintro (⟨e', s'⟩ | j)
      · obtain ⟨e, h⟩ := he' e'
        obtain ⟨v, t, ht⟩ := vex' (G'.vx (Sum.inl (e', s')))
        have h1 : ConjCyc (φ.symm (φ (G.c e))) (φ.symm (G'.y (Sum.inl (e', s')))) :=
          ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ.symm : F' →* F) hs (conjCyc_trans (conjCyc_symm₂ h) (cc_edge hG'.1 e' s'))
        rw [MulEquiv.symm_apply_apply] at h1
        obtain ⟨s, h2⟩ := R_edge hG.1 hR (hy' _) ht h1
        exact ⟨_, flagsCorrespond_symm (φ := φ.symm) hφ h2⟩
      · exact j.elim0)
    uq (fun _ _ _ h h' => flagsCorrespond_unique hp hP hG.1 hR (flagsCorrespond_symm hs h) (flagsCorrespond_symm hs h'))
  have hvx : ∀ b : GraphFlag k 0, G'.vx (τ b) = σ (G.vx b) := fun b => by
    obtain ⟨t, ht, -⟩ := hτ b
    exact (mapsOntoConjugate_vertex_unique hR' ht (hf _)).1
  have hfl : ∀ b : GraphFlag k 0, τ (MarkedGraphOfGroups.flip b) = MarkedGraphOfGroups.flip (τ b) := by
    rintro (⟨e, s⟩ | j)
    · obtain ⟨e', h⟩ := edge e
      obtain ⟨s₁, h1⟩ := h s
      obtain ⟨s₂, h2⟩ := h (!s)
      have e1 := uq _ _ _ (hτ _) h1
      have e2 := uq _ _ _ (hτ _) h2
      have hne : s₂ ≠ s₁ := by
        rintro rfl
        have h3 := τ.injective (e1.trans e2.symm)
        simp at h3
      change τ (Sum.inl (e, !s)) = _
      rw [e1, e2, Bool.eq_not.2 hne]
      rfl
    · exact j.elim0
  refine ⟨⟨σ, τ, hvx, hfl⟩, f, hf, fun b => ?_⟩
  obtain ⟨t, ht, h1⟩ := hτ b
  refine ⟨(f (G.vx b))⁻¹ * t, ?_, ?_⟩
  · have h2 := (mapsOntoConjugate_vertex_unique hR' (hf _) ht).2
    rwa [hvx] at h2
  · rw [mul_inv_cancel_left]
    exact h1

end
end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
