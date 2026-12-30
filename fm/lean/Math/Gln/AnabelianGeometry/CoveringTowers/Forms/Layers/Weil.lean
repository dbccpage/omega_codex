import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Abelian
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.OpenSubgroupBasis
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Descent
import Gln.AnabelianGeometry.ReciprocityLaw.GaloisRepresentations.Subquotient
import Gln.AnabelianGeometry.CoveringTowers.Forms.Families
import Gln.AnabelianGeometry.CoveringTowers.Forms.Germs
import Gln.AnabelianGeometry.CoveringTowers.Forms.Layers.Homology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Layers

open Filter Topology AnabelianReciprocityLaw.Galois

variable {K : Type} [Field K] [NumberField K] {p g : ℕ} [Fact p.Prime] {Δ : Type} [Group Δ]
  [TopologicalSpace Δ] {Φ : Extension Δ (galoisGroup K)}

instance isTopologicallyFG_geometric {Φ : GaloisAction K p g} : IsTopologicallyFG Φ.toLaw.Δ := by
  obtain ⟨e⟩ := Φ.nonempty_equiv
  exact .of_range ((SurfaceGroup.topologicallyGenerates p g).range_comp
    (e.symm : SurfaceGroup p g →ₜ* Φ.kernel) e.symm.surjective)

theorem exists_level_geom_eq {N : Subgroup Φ.group} (hN : IsOpenIn N Φ.kernel) :
    ∃ Y : Φ.toLaw.Level, Y.geom = N := by
  obtain ⟨Y, hY⟩ := Φ.toLaw.exists_level_geom ⟨N.subgroupOf Φ.kernel, hN.isOpen⟩
  exact ⟨Y, Subgroup.ext fun x =>
    ⟨fun h => (hY ⟨x, h.2⟩).1 h.1, fun h => ⟨(hY ⟨x, hN.le h⟩).2 h, hN.le h⟩⟩⟩

variable [IsTopologicallyFG Φ.toLaw.Δ]

theorem hasWeilGerm_iff (hG : GermStep K p) {Y : Φ.toLaw.Level} (V : Y.Layer p)
    {N : Subgroup Φ.group} [N.Normal] (hY : Y.geom = N) :
    HasWeilGerm Φ (homologyTrace p N) ↔ IsAbelianRep (extend V.ρ) := by
  have key (t) := hG.abelian Y.L Y.τ.toRingEquiv ⟨Y.restrict, Y.isOpenEmbedding_restrict.continuous⟩ _
    (extend V.ρ) t Y.restrict_apply
  have htr := homologyTrace_eq_trace (X := Φ.toLaw) rfl V hY
  constructor
  · rintro ⟨t, ht, h⟩
    refine (key t ?_).1 ht
    rw [← map_one Y.proj]
    refine Y.isOpenMap_proj.nhds_le 1 (mem_map.2 ?_)
    filter_upwards [(continuous_subtype_val.tendsto (1 : Y.R)).eventually h] with r hr
    exact ((congrArg t (Y.restrict_proj r)).trans hr.symm).trans (htr r)
  · intro h
    have ht := Y.restrict_injective.extend_apply (fun σ => (extend V.ρ σ).val.trace) 0
    refine ⟨_, (key _ (.of_forall ht)).2 h, ?_⟩
    filter_upwards [Y.R.mem_nhds_one] with e he
    have := ht (Y.proj ⟨e, he⟩)
    rw [Y.restrict_proj] at this
    exact (htr ⟨e, he⟩).trans this.symm

theorem forall_hasWeilNumbers_iff (h14 : AbelianCuspForms.WeightsZeroOneIffAbelianVarieties) (hG : GermStep K p) (M : Subgroup Φ.group)
    [M.Normal] (hM : M ≤ Φ.kernel) :
    (∀ (Y : Φ.toLaw.Level) (V : Y.Layer p), M ≤ Y.R.toSubgroup → AnabelianReciprocityLaw.HasWeilNumbers V.ρ) ↔
      ∀ (N : Subgroup Φ.group) [N.Normal], IsOpenIn N Φ.kernel → M ≤ N →
        HasWeilGerm Φ (homologyTrace p N) := by
  have hW := abelianIffWeil h14.1
  have hS := abelianSubquotient jordanHolder
  constructor
  · intro h N _ hN hMN
    obtain ⟨Y, hY⟩ := exists_level_geom_eq hN
    obtain ⟨V⟩ := nonempty_layer (p := p) rfl Y
    exact (hasWeilGerm_iff hG V hY).2 ((hW _ _ _ _).1.2 (h Y V fun x hx => (hY.ge (hMN hx)).1))
  · intro h Y V hMY
    have ho := Profinite.isOpen_normalCore (U := Y.R.toSubgroup) Y.R.isOpen
    obtain ⟨Y', hY'⟩ := Φ.toLaw.exists_level ⟨_, ho⟩
    obtain ⟨V'⟩ := nonempty_layer (p := p) rfl Y'
    refine (hW _ _ _ (extend V.ρ)).1.1 (isAbelian_layer_of_le hS (abelianDescent hW hS) V V'
      (hY'.trans_le Y.R.toSubgroup.normalCore_le) ?_)
    exact (hasWeilGerm_iff hG V' (N := Y.R.toSubgroup.normalCore ⊓ Φ.kernel)
      (by rw [AnabelianReciprocityLaw.Extension.Level.geom, hY'])).1
        (h _ (.of_isOpen ho _) (le_inf (Subgroup.normal_le_normalCore.2 hMY) hM))

end MainClauses.AnabelianReciprocity.Tower.Forms.Layers
