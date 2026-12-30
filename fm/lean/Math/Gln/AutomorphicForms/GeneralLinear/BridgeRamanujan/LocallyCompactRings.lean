import Gln.AutomorphicForms.GeneralLinear.BridgeRamanujan.Lemmas

open Filter Topology

noncomputable section
namespace GeneralLinearForms.RamanujanBridge.DenseSubringUniqueness

theorem ext {D T T' : Type} [CommRing D] [CommRing T] [CommRing T'] [TopologicalSpace T] [TopologicalSpace T'] (j : D →+* T) (j' : D →+* T')
    (h : IsTop T) (h' : IsTop T') (d : DenseRange j) (e : comap j (𝓝 0) = comap j' (𝓝 0)) : ∃ f : T →+* T', Continuous f ∧ ∀ x, f (j x) = j' x := by
  have := h.ring
  have := h'.ring
  have := h'.t2
  have := h'.lc
  let _ : UniformSpace T := IsTopologicalAddGroup.rightUniformSpace T
  let _ : UniformSpace T' := IsTopologicalAddGroup.rightUniformSpace T'
  have : IsUniformAddGroup T := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup T' := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace T' := by
    first
    | exact IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace
    | exact IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace T'
  let _ : UniformSpace D := UniformSpace.comap j inferInstance
  have ui : IsUniformInducing j := ⟨rfl⟩
  have : IsUniformAddGroup D := ui.isUniformAddGroup j
  have hc : UniformContinuous j' := uniformContinuous_of_tendsto_zero (by
    rw [ui.isInducing.nhds_eq_comap, map_zero, e]; exact tendsto_comap)
  exact ⟨IsDenseInducing.extendRingHom ui d hc, (uniformContinuous_uniformly_extend ui d hc).continuous,
    fun x => (ui.isDenseInducing d).extend_eq hc.continuous x⟩

theorem core : RamanujanBridge.St_uniq := by
  intro D T T' _ _ _ _ _ j j' h h' d d' e
  obtain ⟨f, cf, hf⟩ := ext j j' h h' d e
  obtain ⟨g, cg, hg⟩ := ext j' j h' h d' e.symm
  have := h.t2
  have := h'.t2
  have l : ∀ x, g (f x) = x := congrFun (d.equalizer (cg.comp cf) continuous_id (funext fun x => by simp [hf, hg]))
  have r : ∀ x, f (g x) = x := congrFun (d'.equalizer (cf.comp cg) continuous_id (funext fun x => by simp [hf, hg]))
  exact ⟨{ toFun := f, invFun := g, left_inv := l, right_inv := r, map_mul' := f.map_mul, map_add' := f.map_add }, ⟨cf, cg⟩, hf⟩

theorem main : RamanujanBridge.St_uniq := core

end GeneralLinearForms.RamanujanBridge.DenseSubringUniqueness
