import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.ProPTree.EdgelessGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.ProfiniteTree.TwoFixedVertices

namespace AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.InvariantBilinearForms AbsoluteGrothendieck.ProPTreeDecomposition.EffectiveTreeProperty MulAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {k : ℕ} {c : Fin k → F} {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] [MulAction F V] [ContinuousSMul F V] {o t : procyclicCosetSpace c → V}

theorem fixed_edge_unique_of_no_common_end (hP : ProP p F) (hT : isProfiniteTreeModP p c V o t) (Γ : Subgroup F) (hΓ : IsClosed (Γ : Set F))
    (H : ∀ z z' : procyclicCosetSpace c, (∀ g ∈ Γ, g • z = z) → (∀ g ∈ Γ, g • z' = z') →
      (o z = o z' ∨ t z = t z' ∨ o z = t z' ∨ t z = o z') → z = z')
    (e e' : procyclicCosetSpace c) (he : ∀ g ∈ Γ, g • e = e) (he' : ∀ g ∈ Γ, g • e' = e') : e = e' := by
  classical
  by_contra hne
  have := finite_vertex_orbits_of_tree p c o t hT
  have := tr_E_orb c
  have := bi_cs c
  have := bi_t2E c
  have := bi_cpE c
  have : TotallyDisconnectedSpace (procyclicCosetSpace c) := MarkedGraphOfGroups.Pt.totallyDisconnectedSpace_sigma_quotient _ fun _ => Subgroup.isClosed_topologicalClosure _
  obtain ⟨U, hU, hU1, hU2⟩ := exists_clopen_of_closed_subset_open (isClosed_singleton (x := e))
    (isOpen_compl_singleton (x := e')) (by simpa using Ne.symm hne)
  let X : Set (procyclicCosetSpace c) := {z | ∀ g ∈ Γ, g • z = z}
  have hX : IsClosed X := by
    have : X = ⋂ g : Γ, {z | (g : F) • z = z} := by ext z; simp [X]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (continuous_const_smul _) continuous_id
  have hZ : ∀ Y : Set (procyclicCosetSpace c), IsClosed Y → IsClosed (o '' Y ∪ t '' Y) := fun Y hY =>
    (hY.isCompact.image hT.1).isClosed.union (hY.isCompact.image hT.2.1).isClosed
  obtain ⟨B, hB, hB1, hB2⟩ := exists_clopen_of_closed_subset_open (hZ _ (hX.inter hU.1))
    (hZ _ (hX.inter hU.2.isClosed_compl)).isOpen_compl (by
      rintro a ha hb
      obtain ⟨z, z', hz, hz', h⟩ : ∃ z z', z ∈ X ∩ U ∧ z' ∈ X ∩ (U : Set _)ᶜ ∧
          (o z = o z' ∨ t z = t z' ∨ o z = t z' ∨ t z = o z') := by
        rcases ha with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ <;> rcases hb with ⟨z', hz', h⟩ | ⟨z', hz', h⟩ <;>
          exact ⟨z, z', hz, hz', by simp [h]⟩
      exact hz'.2 (H z z' hz.1 hz'.1 h ▸ hz.2))
  let B' : Set V := {a | ∀ g ∈ Γ, g • a ∈ (B : Set V)}
  have hB' : IsClopen B' := by
    constructor
    · have : B' = ⋂ g : Γ, (fun a => (g : F) • a) ⁻¹' (B : Set V) := by ext a; simp [B']
      rw [this]
      exact isClosed_iInter fun g => hB.1.preimage (continuous_const_smul _)
    · have h1 : IsClosed {q : F × V | q.1 ∈ Γ ∧ q.1 • q.2 ∈ (B : Set V)ᶜ} :=
        (hΓ.preimage continuous_fst).inter (hB.2.isClosed_compl.preimage continuous_smul)
      have h2 := (isClosedMap_snd_of_compactSpace _ h1).isOpen_compl
      convert h2 using 1
      ext a
      simp [B']
  let A : locallyConstantModP p V := LocallyConstant.charFn (ZMod p) hB'
  have hAinv : ∀ g ∈ Γ, ∀ a, A (g • a) = A a := by
    intro g hg a
    have h : g • a ∈ B' ↔ a ∈ B' := ⟨fun h u hu => by
      have := h (u * g⁻¹) (Γ.mul_mem hu (Γ.inv_mem hg))
      rwa [mul_smul, inv_smul_smul] at this, fun h u hu => by
      rw [← mul_smul]
      exact h _ (Γ.mul_mem hu hg)⟩
    by_cases ha : a ∈ B'
    · rw [(LocallyConstant.charFn_eq_one _ _ _).2 ha, (LocallyConstant.charFn_eq_one _ _ _).2 (h.2 ha)]
    · rw [(LocallyConstant.charFn_eq_zero _ _ _).2 ha, (LocallyConstant.charFn_eq_zero _ _ _).2 (mt h.1 ha)]
  have hA1 : ∀ z ∈ X, z ∈ (U : Set _) → A (o z) = 1 ∧ A (t z) = 1 := fun z hz hzU =>
    ⟨(LocallyConstant.charFn_eq_one _ _ _).2 fun g hg => by
      rw [← hT.2.2.1, hz g hg]
      exact hB1 (Or.inl ⟨z, ⟨hz, hzU⟩, rfl⟩), (LocallyConstant.charFn_eq_one _ _ _).2 fun g hg => by
      rw [← hT.2.2.2.1, hz g hg]
      exact hB1 (Or.inr ⟨z, ⟨hz, hzU⟩, rfl⟩)⟩
  have hBB : ∀ a ∈ B', a ∈ (B : Set V) := fun a ha => by simpa using ha 1 Γ.one_mem
  have hA0 : ∀ z ∈ X, z ∉ (U : Set _) → A (o z) = 0 ∧ A (t z) = 0 := fun z hz hzU =>
    ⟨(LocallyConstant.charFn_eq_zero _ _ _).2 fun h => hB2 (hBB _ h) (Or.inl ⟨z, ⟨hz, hzU⟩, rfl⟩),
      (LocallyConstant.charFn_eq_zero _ _ _).2 fun h => hB2 (hBB _ h) (Or.inr ⟨z, ⟨hz, hzU⟩, rfl⟩)⟩
  let φ := edgeJumps p hT.1 hT.2.1 A
  have hφinv : ∀ g ∈ Γ, ∀ z, φ (g • z) = φ z := by
    intro g hg z
    simp only [φ, edgeJumps_apply, hT.2.2.2.1 g z, hT.2.2.1 g z, hAinv g hg]
  have hval : tr_ev p hT (o e) (o e') φ = 1 := by
    rw [tr_ev_spec p hT _ _ φ A (fun e => rfl), (hA1 e he (hU1 rfl)).1, (hA0 e' he' fun h => hU2 h rfl).1, sub_zero]
  let K : Subgroup F → Set (procyclicCosetSpace c) := fun W => {z | φ z ≠ 0 ∧ ∀ g ∈ Γ, ∃ w ∈ W, w • z = g • z}
  obtain ⟨z, hz⟩ := tr_lim K (fun W _ hWo => by
      have e1 : K W = φ ⁻¹' {0}ᶜ ∩ ⋂ g : Γ, {x | ∃ w ∈ W, w • id x = (g : F) • x} := by
        ext x
        simp [K]
      rw [e1]
      exact (φ.isLocallyConstant.isClopen_fiber 0).compl.1.inter (isClosed_iInter fun g =>
        tr_closed W (Subgroup.isClosed_of_isOpen W hWo) id _ continuous_id (continuous_const_smul _)))
    (fun W hW hWo => tr_fp p hP W hWo Γ (tr_ev p hT (o e) (o e'))
      (fun g hg f => tr_ev_inv p hT _ _ g (by rw [← hT.2.2.1, he g hg]) (by rw [← hT.2.2.1, he' g hg]) f) φ hφinv
      (by rw [hval]; exact one_ne_zero))
    (fun W W' h z hz => ⟨hz.1, fun g hg => (hz.2 g hg).imp fun w hw => ⟨h hw.1, hw.2⟩⟩)
  have hzX : z ∈ X := fun g hg => tr_sep z (g • z) fun W hW hWo => (hz W hW hWo).2 g hg
  refine (hz ⊤ inferInstance (by simp)).1 ?_
  show A (t z) - A (o z) = 0
  by_cases h : z ∈ (U : Set _)
  · rw [(hA1 z hzX h).1, (hA1 z hzX h).2, sub_self]
  · rw [(hA0 z hzX h).1, (hA0 z hzX h).2, sub_self]

end
end AbsoluteGrothendieck.NodalDataConverse.VertexGroupInjectivity
