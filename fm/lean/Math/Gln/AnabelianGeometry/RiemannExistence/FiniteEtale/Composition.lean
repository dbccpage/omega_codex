import Gln.AnabelianGeometry.RiemannExistence.PrimitiveElementStatements

namespace NonPolarizableAndCovers

namespace CoveringComposition

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

theorem evenly_of_sections {f : E → X} (hf : Continuous f) {x : X} {W : Set X} (hW : IsOpen W)
    (hx : x ∈ W) (I : Type*) [TopologicalSpace I] [DiscreteTopology I] (σ : I → W → E)
    (hσ : ∀ i, Continuous (σ i)) (hsec : ∀ i w, f (σ i w) = w)
    (hopen : ∀ i, IsOpen (Set.range (σ i))) (hdisj : ∀ i j w w', σ i w = σ j w' → i = j)
    (hcov : ∀ e, f e ∈ W → ∃ i w, σ i w = e) : IsEvenlyCovered f x I := by
  classical
  have hcov' : ∀ e : f ⁻¹' W, ∃ i, e.1 ∈ Set.range (σ i) := fun e => by
    obtain ⟨i, w, h⟩ := hcov e.1 e.2
    exact ⟨i, w, h⟩
  choose idx hidx using hcov'
  have hidx_eq : ∀ (e : f ⁻¹' W) (i : I), e.1 ∈ Set.range (σ i) → idx e = i := by
    intro e i hi
    obtain ⟨w, hw⟩ := hi
    obtain ⟨w', hw'⟩ := hidx e
    exact hdisj _ _ _ _ (hw'.trans hw.symm)
  have hidx_cont : Continuous idx := by
    refine continuous_discrete_rng.2 fun i => ?_
    have : idx ⁻¹' {i} = Subtype.val ⁻¹' Set.range (σ i) := by
      ext e
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun h => h ▸ hidx e, hidx_eq e i⟩
    rw [this]
    exact (hopen i).preimage continuous_subtype_val
  have hval : ∀ e : f ⁻¹' W, σ (idx e) ⟨f e.1, e.2⟩ = e.1 := by
    intro e
    obtain ⟨w, hw⟩ := hidx e
    have : w = ⟨f e.1, e.2⟩ := Subtype.ext ((hsec (idx e) w).symm.trans (congrArg f hw))
    rw [← this]
    exact hw
  have hmem : ∀ p : W × I, σ p.2 p.1 ∈ f ⁻¹' W := fun p => by
    rw [Set.mem_preimage, hsec]
    exact p.1.2
  refine ⟨inferInstance, W, hx, hW, hW.preimage hf,
    ⟨{ toFun := fun e => (⟨f e.1, e.2⟩, idx e)
       invFun := fun p => ⟨σ p.2 p.1, hmem p⟩
       left_inv := fun e => Subtype.ext (hval e)
       right_inv := fun p => Prod.ext (Subtype.ext (hsec p.2 p.1)) (hidx_eq _ _ ⟨p.1, rfl⟩) }, ?_, ?_⟩,
    fun e => rfl⟩
  · exact ((hf.comp continuous_subtype_val).subtype_mk _).prodMk hidx_cont
  · exact (continuous_prod_of_discrete_right.2 fun i => hσ i).subtype_mk _

theorem sections_of_evenly {f : E → X} {x : X} {I : Type*} [TopologicalSpace I]
    (h : IsEvenlyCovered f x I) : ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ ∃ σ : I → W → E,
    (∀ i, Continuous (σ i)) ∧ (∀ i w, f (σ i w) = w) ∧ (∀ i, IsOpen (Set.range (σ i))) ∧
    (∀ i j w w', σ i w = σ j w' → i = j) ∧ (∀ e, f e ∈ W → ∃ i w, σ i w = e) := by
  obtain ⟨hI, U, hxU, hU, hfU, H, hH⟩ := h
  have := hI
  refine ⟨U, hU, hxU, fun i w => (H.symm (w, i)).1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact continuous_subtype_val.comp (H.symm.continuous.comp (continuous_id.prodMk continuous_const))
  · intro i w
    have := hH (H.symm (w, i))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  · intro i
    have : Set.range (fun w => (H.symm (w, i)).1) = Subtype.val '' (H ⁻¹' (Set.univ ×ˢ {i})) := by
      ext e
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨H.symm (w, i), by simp, rfl⟩
      · rintro ⟨e', he', rfl⟩
        refine ⟨(H e').1, ?_⟩
        show (H.symm ((H e').1, i)).1 = e'.1
        have h2 : H e' = ((H e').1, i) := Prod.ext rfl (by simpa using he')
        rw [← h2, H.symm_apply_apply]
    rw [this]
    exact hfU.isOpenMap_subtype_val _ ((isOpen_univ.prod (isOpen_discrete _)).preimage H.continuous)
  · intro i j w w' hij
    exact congrArg Prod.snd (H.symm.injective (Subtype.ext hij))
  · intro e he
    exact ⟨(H ⟨e, he⟩).2, (H ⟨e, he⟩).1, by simp⟩

theorem comp_evenly {Z : Type*} [TopologicalSpace Z] {f : E → Z} {g : Z → X}
    (hf : IsCoveringMap f) (hg : IsCoveringMap g) (x : X) (hfin : Finite (g ⁻¹' {x})) :
    IsEvenlyCovered (g ∘ f) x ((g ∘ f) ⁻¹' {x}) := by
  classical
  have : Finite (g ⁻¹' {x}) := hfin
  obtain ⟨W, hW, hxW, τ, hτc, hτs, hτo, hτd, hτv⟩ := sections_of_evenly (hg x)
  have hfy : ∀ j : g ⁻¹' {x}, ∃ V : Set Z, IsOpen V ∧ τ j ⟨x, hxW⟩ ∈ V ∧
      ∃ σ : f ⁻¹' {τ j ⟨x, hxW⟩} → V → E, (∀ k, Continuous (σ k)) ∧ (∀ k v, f (σ k v) = v) ∧
      (∀ k, IsOpen (Set.range (σ k))) ∧ (∀ k k' v v', σ k v = σ k' v' → k = k') ∧
      (∀ e, f e ∈ V → ∃ k v, σ k v = e) := fun j => sections_of_evenly (hf _)
  choose V hVo hxV σ hσc hσs hσo hσd hσv using hfy
  have key : ∃ W' : Set X, IsOpen W' ∧ x ∈ W' ∧ ∃ hsub : W' ⊆ W,
      ∀ w (hw : w ∈ W'), ∀ j, τ j ⟨w, hsub hw⟩ ∈ V j := by
    refine ⟨W ∩ ⋂ j, Subtype.val '' (τ j ⁻¹' V j),
      hW.inter (isOpen_iInter_of_finite fun j => hW.isOpenMap_subtype_val _ ((hVo j).preimage (hτc j))),
      ⟨hxW, Set.mem_iInter.2 fun j => ⟨⟨x, hxW⟩, hxV j, rfl⟩⟩, Set.inter_subset_left, ?_⟩
    intro w hw j
    obtain ⟨w0, hw0, hw0e⟩ := Set.mem_iInter.1 hw.2 j
    have : w0 = ⟨w, Set.inter_subset_left hw⟩ := Subtype.ext hw0e
    rw [← this]
    exact hw0
  obtain ⟨W', hW'o, hxW', hsub, hW'mem⟩ := key
  have : ∀ j : g ⁻¹' {x}, DiscreteTopology (f ⁻¹' {τ j ⟨x, hxW⟩}) := fun j => (hf _).1
  refine (evenly_of_sections (hg.continuous.comp hf.continuous) hW'o hxW'
    (Σ j : g ⁻¹' {x}, f ⁻¹' {τ j ⟨x, hxW⟩})
    (fun i w => σ i.1 i.2 ⟨τ i.1 ⟨w.1, hsub w.2⟩, hW'mem w.1 w.2 i.1⟩) ?_ ?_ ?_ ?_ ?_).to_isEvenlyCovered_preimage
  · rintro ⟨j, k⟩
    exact (hσc j k).comp (((hτc j).comp (continuous_subtype_val.subtype_mk _)).subtype_mk _)
  · rintro ⟨j, k⟩ w
    show g (f (σ j k _)) = w.1
    rw [hσs]
    exact hτs j _
  · rintro ⟨j, k⟩
    have : Set.range (fun w : W' => σ j k ⟨τ j ⟨w.1, hsub w.2⟩, hW'mem w.1 w.2 j⟩) =
        (Set.range (σ j k) ∩ f ⁻¹' Set.range (τ j)) ∩ (g ∘ f) ⁻¹' W' := by
      ext e
      constructor
      · rintro ⟨w, rfl⟩
        refine ⟨⟨⟨_, rfl⟩, ?_⟩, ?_⟩
        · rw [Set.mem_preimage, hσs]
          exact ⟨_, rfl⟩
        · show g (f (σ j k _)) ∈ W'
          rw [hσs]
          rw [hτs j]
          exact w.2
      · rintro ⟨⟨⟨v, rfl⟩, ⟨w0, hw0⟩⟩, hW'e⟩
        have hv : τ j w0 = v.1 := hw0.trans (hσs j k v)
        have hw0W' : w0.1 ∈ W' := by
          have h3 : g (f (σ j k v)) ∈ W' := hW'e
          rw [hσs, ← hv, hτs] at h3
          exact h3
        refine ⟨⟨w0.1, hw0W'⟩, ?_⟩
        exact congrArg (σ j k) (Subtype.ext hv)
    rw [this]
    exact ((hσo j k).inter ((hτo j).preimage hf.continuous)).inter
      (hW'o.preimage (hg.continuous.comp hf.continuous))
  · rintro ⟨j, k⟩ ⟨j', k'⟩ w w' h
    have h1 : τ j ⟨w.1, hsub w.2⟩ = τ j' ⟨w'.1, hsub w'.2⟩ :=
      (hσs j k _).symm.trans ((congrArg f h).trans (hσs j' k' _))
    obtain rfl := hτd j j' _ _ h1
    obtain rfl := hσd j k k' _ _ h
    rfl
  · intro e he
    obtain ⟨j, w0, hw0⟩ := hτv (f e) (hsub he)
    have hgw : (⟨g (f e), hsub he⟩ : W) = w0 := Subtype.ext (by
      show g (f e) = w0.1
      rw [← hw0, hτs])
    have hfeV : f e ∈ V j := by
      have := hW'mem (g (f e)) he j
      rw [hgw, hw0] at this
      exact this
    obtain ⟨k, v, hv⟩ := hσv j e hfeV
    refine ⟨⟨j, k⟩, ⟨g (f e), he⟩, ?_⟩
    have hvv : (⟨τ j ⟨g (f e), hsub he⟩, hW'mem _ he j⟩ : V j) = v := Subtype.ext (by
      show τ j ⟨g (f e), hsub he⟩ = v.1
      rw [hgw, hw0, ← hv, hσs])
    exact (congrArg (σ j k) hvv).trans hv

theorem cover_comp {Z : Type*} [TopologicalSpace Z] {f : E → Z} {g : Z → X}
    (hf : IsCoveringMap f) (hg : IsCoveringMap g) (hfin : ∀ x, Finite (g ⁻¹' {x})) :
    IsCoveringMap (g ∘ f) := fun x => comp_evenly hf hg x (hfin x)

omit [TopologicalSpace E] [TopologicalSpace X] in
theorem finite_fibre_comp {Z : Type*} {f : E → Z} {g : Z → X}
    (hffin : ∀ z, Finite (f ⁻¹' {z})) (hgfin : ∀ x, Finite (g ⁻¹' {x})) (x : X) :
    Finite ((g ∘ f) ⁻¹' {x}) := by
  rw [Set.preimage_comp]
  have := hgfin x
  exact (Set.Finite.preimage' (Set.toFinite _) fun z _ => @Set.toFinite _ _ (hffin z)).to_subtype

end CoveringComposition

theorem compositionOfConverse_proof : CompositionOfConverse := by
  intro hconv R A _ _ _ _ _ _ _ hE hF Y _ p hp hpfin
  obtain ⟨hres, hresfin⟩ := hconv R A hE hF
  exact ⟨CoveringComposition.cover_comp hp hres hresfin, fun x => CoveringComposition.finite_fibre_comp hpfin hresfin x⟩

end NonPolarizableAndCovers
