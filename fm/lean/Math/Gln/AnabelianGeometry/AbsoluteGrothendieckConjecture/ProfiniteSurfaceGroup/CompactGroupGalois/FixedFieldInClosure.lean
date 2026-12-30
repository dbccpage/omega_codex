import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.ValuationSubringExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

variable {M KK G : Type} [Field M] [Field KK] [Algebra M KK] [Group G] {af : G →* RingAut KK}
  {ι : KK →ₐ[M] AlgebraicClosure M} {ρ : GaM M →* G}

def isEquivariantClosureEmbedding (af : G →* RingAut KK) (ι : KK →ₐ[M] AlgebraicClosure M) (ρ : GaM M →* G) : Prop :=
  (∀ γ : GaM M, ∃ f : G, ∀ z : KK, ι (af f z) = γ (ι z)) ∧
  (∀ f : G, ∃ γ : GaM M, ∀ z : KK, ι (af f z) = γ (ι z)) ∧
  (∀ (γ : GaM M) (f : G), (∀ z : KK, ι (af f z) = γ (ι z)) → ρ γ = f) ∧
  ∀ w : AlgebraicClosure M, (∀ γ : GaM M, (∀ z : KK, γ (ι z) = ι z) → γ w = w) → ∃ z : KK, ι z = w

theorem equivariantClosureEmbedding_apply_action (h : isEquivariantClosureEmbedding af ι ρ) (γ : GaM M) (z : KK) : ι (af (ρ γ) z) = γ (ι z) := by
  obtain ⟨f, hf⟩ := h.1 γ
  rw [h.2.2.1 γ f hf]; exact hf z

theorem equivariantClosureEmbedding_map_eq_one_iff (h : isEquivariantClosureEmbedding af ι ρ) (γ : GaM M) : ρ γ = 1 ↔ ∀ z : KK, γ (ι z) = ι z := by
  constructor
  · intro h1 z
    have := equivariantClosureEmbedding_apply_action h γ z
    rw [h1, ringAutAction_one_apply] at this
    exact this.symm
  · intro h1
    exact h.2.2.1 γ 1 fun z => by rw [ringAutAction_one_apply]; exact (h1 z).symm

theorem mem_fixedField_iff_exists_embedding_eq (h : isEquivariantClosureEmbedding af ι ρ) (w : AlgebraicClosure M) : w ∈ CrossedProductExtension.Fx ρ ↔ ∃ z : KK, ι z = w := by
  rw [IntermediateField.mem_fixedField_iff]
  constructor
  · intro hw
    exact h.2.2.2 w fun γ hγ => hw γ ((equivariantClosureEmbedding_map_eq_one_iff h γ).2 hγ)
  · rintro ⟨z, rfl⟩ γ hγ
    exact (equivariantClosureEmbedding_map_eq_one_iff h γ).1 hγ z

def equivFixedFieldOfKer (h : isEquivariantClosureEmbedding af ι ρ) : KK ≃+* CrossedProductExtension.Fx ρ :=
  RingEquiv.ofBijective ((ι : KK →+* AlgebraicClosure M).codRestrict (CrossedProductExtension.Fx ρ) fun z => (mem_fixedField_iff_exists_embedding_eq h _).2 ⟨z, rfl⟩)
    ⟨fun a b e => ι.injective (congrArg Subtype.val e), fun w => by
      obtain ⟨z, hz⟩ := (mem_fixedField_iff_exists_embedding_eq h w).1 w.2
      exact ⟨z, Subtype.ext hz⟩⟩

theorem coe_equivFixedFieldOfKer_apply (h : isEquivariantClosureEmbedding af ι ρ) (z : KK) :
    ((equivFixedFieldOfKer h z : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = ι z := rfl

theorem stab_mv (h : isEquivariantClosureEmbedding af ι ρ) {O' : ValuationSubring (AlgebraicClosure M)} {γ : GaM M}
    (hγ : ∀ w, w ∈ O' ↔ γ w ∈ O') (z : KK) :
    z ∈ O'.comap (ι : KK →+* AlgebraicClosure M) ↔ af (ρ γ) z ∈ O'.comap (ι : KK →+* AlgebraicClosure M) := by
  show ι z ∈ O' ↔ ι (af (ρ γ) z) ∈ O'
  rw [equivariantClosureEmbedding_apply_action h]
  exact hγ _

theorem map_eq_one_of_inertia_trivial_outside [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {k : Type} [Field k] [Algebra k M] (S : Finset (Place k M)) (hc : Continuous ρ)
    (h10 : ∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
      CurveSurfaceGroup.Ine V O' δ → ρ δ = 1) (γ : GaM M) (hγ : InAll S γ) : ρ γ = 1 := by
  by_contra h1
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := ρ γ)) (fun h => h1 (Set.mem_singleton_iff.1 h).symm)
  have := hγ (U.toSubgroup.comap ρ) (U.isNormal'.comap ρ) (U.isOpen'.preimage hc) fun V O δ hV hI => by
    show ρ δ ∈ U.toSubgroup
    rw [h10 V O δ hV hI]
    exact one_mem _
  exact hU this rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.CompactGroupGalois
