import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.EdgeMeasure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.FixedOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.OpenNormalLimits

namespace AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms MulAction
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem tr_sep_ne {F X : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [TopologicalSpace X] [T2Space X] [MulAction F X]
    [ContinuousSMul F X] (x y : X) (hxy : x ≠ y) :
    ∃ W : Subgroup F, W.Normal ∧ IsOpen (W : Set F) ∧ ∀ w ∈ W, w • x ≠ y := by
  by_contra h
  push Not at h
  exact hxy (tr_sep x y h).symm

theorem tr_star_main : FixesTwoVerticesFixesEdge p := by
  intro F _ _ _ _ _ _ k c V _ _ _ _ _ _ o t hP hT Γ v v' _ hne hfix
  have := finite_vertex_orbits_of_tree p c o t hT
  have := tr_E_orb c
  have := bi_cs c
  have := bi_t2E c
  have := bi_cpE c
  obtain ⟨W0, hW0n, hW0o, hW0⟩ := tr_sep_ne (F := F) v v' hne
  let K : Subgroup F → Set (procyclicCosetSpace c) := fun W => {e | (∀ g ∈ Γ, ∃ w ∈ W, w • e = g • e) ∧
    ((∃ w ∈ W, w • v = o e) ∨ (∃ w ∈ W, w • v = t e))}
  have hmono : ∀ W W' : Subgroup F, W ≤ W' → K W ⊆ K W' := by
    rintro W W' h e ⟨h1, h2⟩
    refine ⟨fun g hg => ?_, ?_⟩
    · obtain ⟨w, hw, e1⟩ := h1 g hg
      exact ⟨w, h hw, e1⟩
    · rcases h2 with ⟨w, hw, e1⟩ | ⟨w, hw, e1⟩
      · exact Or.inl ⟨w, h hw, e1⟩
      · exact Or.inr ⟨w, h hw, e1⟩
  have hK : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → IsClosed (K W) := by
    intro W _ hWo
    have hWc := Subgroup.isClosed_of_isOpen W hWo
    have hV := tr_closed W hWc (fun _ : V => v) id continuous_const continuous_id
    have e : K W = (⋂ g : Γ, {x | ∃ w ∈ W, w • id x = (g : F) • x}) ∩
        (o ⁻¹' {y | ∃ w ∈ W, w • (fun _ : V => v) y = id y} ∪
          t ⁻¹' {y | ∃ w ∈ W, w • (fun _ : V => v) y = id y}) := by
      ext x
      simp [K]
    rw [e]
    exact (isClosed_iInter fun g => tr_closed W hWc id _ continuous_id (continuous_const_smul _)).inter
      ((hV.preimage hT.1).union (hV.preimage hT.2.1))
  have hne : ∀ W : Subgroup F, W.Normal → IsOpen (W : Set F) → (K W).Nonempty := by
    intro W hW hWo
    suffices h : (K (W ⊓ W0)).Nonempty from h.mono (hmono _ _ inf_le_left)
    have hW1o : IsOpen ((W ⊓ W0 : Subgroup F) : Set F) := by
      rw [Subgroup.coe_inf]
      exact hWo.inter hW0o
    let A : locallyConstantModP p V := tr_ind p (W ⊓ W0) hW1o (tr_q (W ⊓ W0) v)
    let φ := edgeJumps p hT.1 hT.2.1 A
    have hAv : A v = 1 := by simp [A, tr_ind_apply]
    have hq : tr_q (W ⊓ W0) v' ≠ tr_q (W ⊓ W0) v := by
      rw [Ne, tr_q_eq]
      rintro ⟨w, hw, e⟩
      exact hW0 w (Subgroup.mem_inf.1 hw).2 e
    have hAv' : A v' = 0 := by simp [A, tr_ind_apply, hq]
    have hAinv : ∀ g ∈ Γ, ∀ x, A (g • x) = A x := by
      intro g hg x
      have h1 : tr_q (W ⊓ W0) (g • x) = tr_q (W ⊓ W0) v ↔
          g • tr_q (W ⊓ W0) x = g • tr_q (W ⊓ W0) v := by
        rw [tr_q_smul, tr_q_smul, (hfix g hg).1]
      rw [smul_left_cancel_iff] at h1
      simp only [A, tr_ind_apply]
      split_ifs with h2 h3 h3
      · rfl
      · exact absurd (h1.1 h2) h3
      · exact absurd (h1.2 h3) h2
      · rfl
    have hφinv : ∀ g ∈ Γ, ∀ e, φ (g • e) = φ e := by
      intro g hg e
      simp only [φ, edgeJumps_apply, hT.2.2.2.1 g e, hT.2.2.1 g e, hAinv g hg]
    have hval : tr_ev p hT v' v φ = -1 := by
      rw [tr_ev_spec p hT v' v φ A (fun e => rfl), hAv, hAv']
      ring
    obtain ⟨e, he, hek⟩ := tr_fp p hP (W ⊓ W0) hW1o Γ (tr_ev p hT v' v)
      (fun g hg f => tr_ev_inv p hT v' v g (hfix g hg).2 (hfix g hg).1 f) φ hφinv
      (by rw [hval]; exact neg_ne_zero.2 one_ne_zero)
    have hA1 : ∀ x, A x ≠ 0 → ∃ w ∈ W ⊓ W0, w • v = x := by
      intro x hx
      rw [← tr_q_eq]
      by_contra hq'
      apply hx
      simp [A, tr_ind_apply, hq']
    refine ⟨e, hek, ?_⟩
    by_cases ht : A (t e) = 0
    · left
      refine hA1 _ (fun h0 => he ?_)
      show A (t e) - A (o e) = 0
      rw [ht, h0, sub_zero]
    · exact Or.inr (hA1 _ ht)
  obtain ⟨e, he⟩ := tr_lim K hK hne hmono
  refine ⟨e, ?_, fun g hg => tr_sep e (g • e) (fun W hW hWo => (he W hW hWo).1 g hg)⟩
  by_contra hno
  push Not at hno
  obtain ⟨W1, h1n, h1o, h1⟩ := tr_sep_ne (F := F) v (o e) (Ne.symm hno.1)
  obtain ⟨W2, h2n, h2o, h2⟩ := tr_sep_ne (F := F) v (t e) (Ne.symm hno.2)
  have hmem := he (W1 ⊓ W2) inferInstance (by rw [Subgroup.coe_inf]; exact h1o.inter h2o)
  rcases hmem.2 with ⟨w, hw, e1⟩ | ⟨w, hw, e1⟩
  · exact h1 w (Subgroup.mem_inf.1 hw).1 e1
  · exact h2 w (Subgroup.mem_inf.1 hw).2 e1
end
end AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty
