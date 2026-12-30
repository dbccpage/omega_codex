import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.FunctorialityStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem inducedGraphBijection_proof_atEveryPrime : InducedGraphBijectionAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g n α β x F' _ _ _ _ _ _ g' α' β' x' k k' G G' φ u hP hM hM' hG hG' hR hR' hφ hMk
    he he' hv hv'
  have hs := as_symm_cont φ hφ
  have hP' : ProP p F' := proP_of_continuous_mulEquiv₂ hφ hP
  have hy : ∀ b : GraphFlag k n, G.y b ≠ 1 := fun b => (maxCyc_flag_generator_atEveryPrime hp hP hM hG.1 hG.2.1 b).1
  have hy' : ∀ b : GraphFlag k' n, G'.y b ≠ 1 := fun b => (maxCyc_flag_generator_atEveryPrime hp hP' hM' hG'.1 hG'.2.1 b).1
  have vex := exists_mapsOntoConjugate_vertex hR hv hv'
  have vex' := exists_mapsOntoConjugate_vertex (φ := φ.symm) hR' hv' hv
  obtain ⟨σ, hσ⟩ := exists_equiv_of_rel_total_unique (fun (v : Fin (G.r + 1)) (w : Fin (G'.r + 1)) => ∃ f : F', mapsOntoConjugate φ f (G.D v) (G'.D w))
    vex (fun w => by
      obtain ⟨v, f, hf⟩ := vex' w
      exact ⟨v, _, mapsOntoConjugate_symm hf⟩)
    (fun v w w' ⟨_, h⟩ ⟨_, h'⟩ => (mapsOntoConjugate_vertex_unique hR' h h').1)
    (fun v v' w ⟨_, h⟩ ⟨_, h'⟩ => (mapsOntoConjugate_vertex_unique hR (mapsOntoConjugate_symm h) (mapsOntoConjugate_symm h')).1)
  choose f hf using hσ
  have leg : ∀ j : Fin n, flagsCorrespond G G' φ (Sum.inr j) (Sum.inr j) := by
    intro j
    obtain ⟨t, ht⟩ := hMk j
    have h1 : ConjCyc (φ (x j)) (x' j) := ⟨t⁻¹, by rw [inv_inv]; exact (cyc_eq_of_padicPower_unit ht).symm⟩
    have h2 : ConjCyc (φ (x j)) (φ (G.y (Sum.inr j))) := ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : F →* F') hφ (hG.1.2.2 j)
    exact R_leg hR' (hy _) (hf _)
      (conjCyc_trans (conjCyc_symm₂ (conjCyc_trans h1 (hG'.1.2.2 j))) h2)
  have edge : ∀ e : Fin k, ∃ e' : Fin k', ∀ s : Bool, ∃ s' : Bool,
      flagsCorrespond G G' φ (Sum.inl (e, s)) (Sum.inl (e', s')) := by
    intro e
    obtain ⟨e', h⟩ := he e
    refine ⟨e', fun s => R_edge hG'.1 hR' (hy _) (hf _) (conjCyc_trans h ?_)⟩
    exact ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : F →* F') hφ (cc_edge hG.1 e s)
  have uq : ∀ (b : GraphFlag k n) (b₁ b₂ : GraphFlag k' n), flagsCorrespond G G' φ b b₁ → flagsCorrespond G G' φ b b₂ → b₁ = b₂ :=
    fun _ _ _ h h' => flagsCorrespond_unique_atEveryPrime hp hP' hG'.1 hR' h h'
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
          ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ.symm : F' →* F) hs (conjCyc_trans (conjCyc_symm₂ h) (cc_edge hG'.1 e' s'))
        rw [MulEquiv.symm_apply_apply] at h1
        obtain ⟨s, h2⟩ := R_edge hG.1 hR (hy' _) ht h1
        exact ⟨_, flagsCorrespond_symm (φ := φ.symm) hφ h2⟩
      · exact ⟨_, leg j⟩)
    uq (fun _ _ _ h h' => flagsCorrespond_unique_atEveryPrime hp hP hG.1 hR (flagsCorrespond_symm hs h) (flagsCorrespond_symm hs h'))
  have hvx : ∀ b : GraphFlag k n, G'.vx (τ b) = σ (G.vx b) := fun b => by
    obtain ⟨t, ht, -⟩ := hτ b
    exact (mapsOntoConjugate_vertex_unique hR' ht (hf _)).1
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
  · have h2 := (mapsOntoConjugate_vertex_unique hR' (hf _) ht).2
    rwa [hvx] at h2
  · rw [mul_inv_cancel_left]
    exact h1

end

end AbsoluteGrothendieck.MarkedGraphOfGroups
