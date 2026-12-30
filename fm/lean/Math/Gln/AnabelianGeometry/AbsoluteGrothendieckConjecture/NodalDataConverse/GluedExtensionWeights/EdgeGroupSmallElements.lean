import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main

namespace AbsoluteGrothendieck.NodalDataConverse
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime] {Γ : Subgroup (padicAbsGaloisGroup p)}

theorem exists_open_small_edge_elements {E1 E2 : Type} [Group E1] [TopologicalSpace E1] [IsTopologicalGroup E1] [CompactSpace E1] [Group E2]
    [TopologicalSpace E2] [IsTopologicalGroup E2] [CompactSpace E2] {pr1 : E1 →* Γ} {pr2 : E2 →* Γ} {y1 : pr1.ker}
    {y2 : pr2.ker} {Q : Subgroup (E1 × E2)} (h : IsEdgeExtension pr1 pr2 y1 y2 Q) (hc : Continuous pr1) (W : Subgroup E1)
    (hW : IsOpen (W : Set E1)) : ∃ G : Subgroup Γ, IsOpen (G : Set Γ) ∧
      ∀ σ ∈ G, ∃ η ∈ Q, pr1 η.1 = σ ∧ pr2 η.2 = σ ∧ η.1 ∈ W := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have : CompactSpace Q := isCompact_iff_compactSpace.1 h1.isCompact
  let a : Q →* E1 := (MonoidHom.fst E1 E2).comp Q.subtype
  have ha : Continuous a := continuous_fst.comp continuous_subtype_val
  have hWo : IsOpen ((W.comap a : Subgroup Q) : Set Q) := hW.preimage ha
  have := (W.comap a).quotient_finite_of_isOpen hWo
  have : (W.comap a).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hs : Function.Surjective (pr1.comp a) := fun σ => by
    obtain ⟨η, hη, e⟩ := h3 σ
    exact ⟨⟨η, hη⟩, e⟩
  have : ((W.comap a).map (pr1.comp a)).FiniteIndex :=
    ⟨ne_zero_of_dvd_ne_zero Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd _ hs)⟩
  refine ⟨(W.comap a).map (pr1.comp a), Subgroup.isOpen_of_isClosed_of_finiteIndex _ ?_, ?_⟩
  · rw [Subgroup.coe_map]
    exact (((W.comap a).isClosed_of_isOpen hWo).isCompact.image (hc.comp ha)).isClosed
  · rintro _ ⟨η, hη, rfl⟩
    exact ⟨η, η.2, rfl, (h2 η η.2).symm, hη⟩

theorem character_eq_zero_of_kills_normal_set {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] (V : Subgroup F)
    (hV : IsOpen (V : Set F)) (l : V → ℤ_[p]) (hl : IsHom p ⊤ l) (T : Set F)
    (hT : ∀ x ∈ T, ∀ f : F, ∃ h : f * x * f⁻¹ ∈ V, l ⟨_, h⟩ = 0) (u : V)
    (hu : ∀ N : Subgroup F, N.Normal → IsOpen (N : Set F) → T ⊆ N → (u : F) ∈ N) : l u = 0 := by
  have hm : ∀ a b, l (a * b) = l a + l b := fun a b => hl.2 a trivial b trivial
  have h1 : l 1 = 0 := by simpa using hm 1 1
  by_contra h0
  let L : Subgroup V :=
    { carrier := {v | ‖l v‖ < ‖l u‖}
      one_mem' := by
        show ‖l 1‖ < _
        rw [h1, norm_zero]
        exact norm_pos_iff.2 h0
      mul_mem' := fun {a b} ha hb => by
        show ‖l (a * b)‖ < _
        rw [hm]
        exact (PadicInt.nonarchimedean _ _).trans_lt (max_lt ha hb)
      inv_mem' := fun {a} ha => by
        show ‖l a⁻¹‖ < _
        have := hm a a⁻¹
        rw [mul_inv_cancel, h1] at this
        rw [eq_neg_of_add_eq_zero_right this.symm, norm_neg]
        exact ha }
  have hlc : Continuous l := continuousOn_univ.1 hl.1
  have hLo := GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.isOpen_map_subtype_of_isOpen₂ hV L (isOpen_lt hlc.norm continuous_const)
  have := (L.map V.subtype).quotient_finite_of_isOpen hLo
  have : (L.map V.subtype).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hNo : IsOpen ((L.map V.subtype).normalCore : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      ((L.map V.subtype).normalCore_isClosed ((L.map V.subtype).isClosed_of_isOpen hLo))
  have h2 := (L.map V.subtype).normalCore_le (hu _ inferInstance hNo fun x hx f => by
    obtain ⟨h, e⟩ := hT x hx f
    refine ⟨⟨_, h⟩, ?_, rfl⟩
    show ‖l _‖ < _
    rw [e, norm_zero]
    exact norm_pos_iff.2 h0)
  have h3 : ‖l u‖ < ‖l u‖ := (Subgroup.mem_map_iff_mem (K := L) V.subtype_injective).1 h2
  exact lt_irrefl _ h3

end
end AbsoluteGrothendieck.NodalDataConverse
