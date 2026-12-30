import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.FlagCorrespondence

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups mapsOntoConjugate flagsCorrespond mapsOntoConjugate_symm mapsOntoConjugate_mul cyc_inv_conj_eq_of_cyc_eq_conj exists_equiv_of_rel_total_unique flagsCorrespond_symm as_symm_cont Legs MapsVertexAndFlagGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups NoInclusionsBetweenVertexGroups)
noncomputable section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] {k n k' : ℕ}

theorem exists_graphIso_of_vertexGroups_conj₂ {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'} {φ : F ≃* F'} {u : ProfiniteInt₂ˣ}
    (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x') (hR : IsRigidProfiniteGraph G) (hR' : IsRigidProfiniteGraph G') (hφ : Continuous φ) (hMk : MkA x x' φ u)
    (he : ∀ e : Fin k, ∃ e' : Fin k', ConjCyc (G'.c e') (φ (G.c e)))
    (he' : ∀ e' : Fin k', ∃ e : Fin k, ConjCyc (G'.c e') (φ (G.c e)))
    (hv : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (hv' : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v) :
    ∃ I : CuspidalGraphOfGroups.Iso G G', Legs I ∧ MapsVertexAndFlagGroups G G' φ I := by
  have hs := as_symm_cont φ hφ
  have vex := st_V_ex hR.1 hv hv'
  have vex' := st_V_ex (φ := φ.symm) hR'.1 hv' hv
  obtain ⟨σ, hσ⟩ := exists_equiv_of_rel_total_unique (fun (v : Fin (G.r + 1)) (w : Fin (G'.r + 1)) => ∃ f : F', mapsOntoConjugate φ f (G.D v) (G'.D w))
    vex (fun w => by
      obtain ⟨v, f, hf⟩ := vex' w
      exact ⟨v, _, mapsOntoConjugate_symm hf⟩)
    (fun v w w' ⟨_, h⟩ ⟨_, h'⟩ => (st_V_uniq hR'.1 h h').1)
    (fun v v' w ⟨_, h⟩ ⟨_, h'⟩ => (st_V_uniq hR.1 (mapsOntoConjugate_symm h) (mapsOntoConjugate_symm h')).1)
  choose f hf using hσ
  have leg : ∀ j : Fin n, flagsCorrespond G G' φ (Sum.inr j) (Sum.inr j) := by
    intro j
    exact st_R_leg hS' hR' (hf _) (st_cc_leg hS hS' hφ hMk j)
  have edge : ∀ e : Fin k, ∃ e' : Fin k', ∀ s : Bool, ∃ s' : Bool,
      flagsCorrespond G G' φ (Sum.inl (e, s)) (Sum.inl (e', s')) := by
    intro e
    obtain ⟨e', h⟩ := he e
    refine ⟨e', fun s => st_R_edge hS' hR' (hf _) (conjCyc_trans h ?_)⟩
    exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : F →* F') hφ (st_cc_edge hS e s)
  have uq : ∀ (b : GraphFlag k n) (b₁ b₂ : GraphFlag k' n), flagsCorrespond G G' φ b b₁ → flagsCorrespond G G' φ b b₂ → b₁ = b₂ :=
    fun _ _ _ h h' => st_R_uniq hR' h h'
  obtain ⟨τ, hτ⟩ := exists_equiv_of_rel_total_unique (flagsCorrespond G G' φ)
    (by
      rintro (⟨e, s⟩ | j)
      · obtain ⟨e', h⟩ := edge e
        obtain ⟨s', h'⟩ := h s
        exact ⟨_, h'⟩
      · exact ⟨_, leg j⟩)
    (by
      rintro (⟨e', s'⟩ | j)
      · obtain ⟨e, h⟩ := he' e'
        obtain ⟨v, t, ht⟩ := vex' (G'.vx (Sum.inl (e', s')))
        have h1 : ConjCyc (φ.symm (φ (G.c e))) (φ.symm (G'.y (Sum.inl (e', s')))) :=
          ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ.symm : F' →* F) hs (conjCyc_trans (conjCyc_symm₂ h) (st_cc_edge hS' e' s'))
        rw [MulEquiv.symm_apply_apply] at h1
        obtain ⟨s, h2⟩ := st_R_edge hS hR ht h1
        exact ⟨_, flagsCorrespond_symm (φ := φ.symm) hφ h2⟩
      · exact ⟨_, leg j⟩)
    uq (fun _ _ _ h h' => st_R_uniq hR (flagsCorrespond_symm hs h) (flagsCorrespond_symm hs h'))
  have hvx : ∀ b : GraphFlag k n, G'.vx (τ b) = σ (G.vx b) := fun b => by
    obtain ⟨t, ht, -⟩ := hτ b
    exact (st_V_uniq hR'.1 ht (hf _)).1
  have hleg : ∀ j : Fin n, τ (Sum.inr j) = Sum.inr j := fun j => uq _ _ _ (hτ _) (leg j)
  have hfl : ∀ b : GraphFlag k n, τ (flip b) = flip (τ b) := by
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
    · change τ (Sum.inr j) = _
      rw [hleg]
      rfl
  refine ⟨⟨σ, τ, hvx, hfl⟩, hleg, f, hf, fun b => ?_⟩
  obtain ⟨t, ht, h1⟩ := hτ b
  refine ⟨(f (G.vx b))⁻¹ * t, ?_, ?_⟩
  · have h2 := (st_V_uniq hR'.1 (hf _) ht).2
    rwa [hvx] at h2
  · rw [mul_inv_cancel_left]
    exact h1

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
