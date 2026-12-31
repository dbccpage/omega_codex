import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.SubgroupGraphs

namespace AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
open AbsoluteGrothendieck.VertexKernelTriviality AbsoluteGrothendieck.ProcyclicUniformWeights
open AbsoluteGrothendieck.LevelTreeComparison (cj Im CentralisesModProPResidual CentraliserModProPResidual₂ HasCharacterRank IsConjugacyRepresentatives)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  (N0 : OpenSubgroup F)

abbrev up (X : Subgroup (N0 : Subgroup F)) : Subgroup F := X.map (N0 : Subgroup F).subtype
def upO (X : OpenSubgroup (N0 : Subgroup F)) : OpenSubgroup F :=
  ⟨up N0 X, by
    show IsOpen (Subtype.val '' (X : Set (N0 : Subgroup F)))
    exact N0.isOpen.isOpenMap_subtype_val _ X.isOpen⟩
variable {N0}
omit [IsTopologicalGroup F] in
theorem coe_mem_up_iff {X : Subgroup (N0 : Subgroup F)} {y : (N0 : Subgroup F)} : (y : F) ∈ up N0 X ↔ y ∈ X :=
  ⟨fun ⟨_, h, e⟩ => Subtype.ext e ▸ h, fun h => ⟨y, h, rfl⟩⟩
omit [IsTopologicalGroup F] in
theorem up_le_openSubgroup (X : Subgroup (N0 : Subgroup F)) : up N0 X ≤ N0 := Subgroup.map_subtype_le X
omit [IsTopologicalGroup F] in
theorem up_eq_up_iff {X Y : Subgroup (N0 : Subgroup F)} : up N0 X = up N0 Y ↔ X = Y :=
  (Subgroup.map_injective (N0 : Subgroup F).subtype_injective).eq_iff
omit [IsTopologicalGroup F] in
theorem up_le_up_iff {X Y : Subgroup (N0 : Subgroup F)} : up N0 X ≤ up N0 Y ↔ X ≤ Y :=
  Subgroup.map_le_map_iff_of_injective (N0 : Subgroup F).subtype_injective
omit [IsTopologicalGroup F] in
theorem exists_up_eq_of_le {X : Subgroup F} (h : X ≤ N0) : ∃ Y : Subgroup (N0 : Subgroup F), up N0 Y = X :=
  ⟨X.subgroupOf N0, Subgroup.map_subgroupOf_eq_of_le h⟩
omit [IsTopologicalGroup F] in
theorem up_conj₂ (h : (N0 : Subgroup F)) (X : Subgroup (N0 : Subgroup F)) : up N0 (cj h X) = cj (h : F) (up N0 X) := by
  unfold cj up
  rw [Subgroup.map_map, Subgroup.map_map]
  rfl
theorem coe_mem_normalizer_up_iff {h : (N0 : Subgroup F)} {X : Subgroup (N0 : Subgroup F)} : (h : F) ∈ SubgroupNormaliser (up N0 X) ↔ h ∈ SubgroupNormaliser X := by
  rw [mem_Nm_iff_cj_eq, mem_Nm_iff_cj_eq, ← up_conj₂, up_eq_up_iff]
theorem up_inf_normalizer (N X : Subgroup (N0 : Subgroup F)) : up N0 (N ⊓ SubgroupNormaliser X) = up N0 N ⊓ SubgroupNormaliser (up N0 X) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨coe_mem_up_iff.2 hz.1, coe_mem_normalizer_up_iff.2 hz.2⟩
  · rintro ⟨⟨z, hz, rfl⟩, h⟩
    exact ⟨z, ⟨hz, coe_mem_normalizer_up_iff.1 h⟩, rfl⟩
def eqv (X : Subgroup (N0 : Subgroup F)) : X ≃* up N0 X :=
  Subgroup.equivMapOfInjective X _ (N0 : Subgroup F).subtype_injective
omit [IsTopologicalGroup F] in
theorem coe_upEquiv_apply (X : Subgroup (N0 : Subgroup F)) (y : X) : (eqv X y : F) = ((y : (N0 : Subgroup F)) : F) := rfl
omit [IsTopologicalGroup F] in
theorem coe_upEquiv_symm_apply (X : Subgroup (N0 : Subgroup F)) (y : up N0 X) :
    ((((eqv X).symm y : X) : (N0 : Subgroup F)) : F) = y := by
  rw [← coe_upEquiv_apply, MulEquiv.apply_symm_apply]
omit [IsTopologicalGroup F] in
theorem continuous_upEquiv (X : Subgroup (N0 : Subgroup F)) : Continuous (eqv X) :=
  Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
omit [IsTopologicalGroup F] in
theorem continuous_upEquiv_symm (X : Subgroup (N0 : Subgroup F)) : Continuous (eqv X).symm := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
  exact continuous_subtype_val.congr fun y => (coe_upEquiv_symm_apply X y).symm
theorem up_op_eq_op_up (N : Subgroup (N0 : Subgroup F)) : up N0 (LevelTreeComparison.Op p N) = LevelTreeComparison.Op p (up N0 N) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := mem_memProPResidual_iff.1 hz
    refine mem_memProPResidual_iff.2 ⟨coe_mem_up_iff.2 h1, fun V a b ⟨c, hc⟩ => ?_⟩
    exact h2 (V.comap (eqv N).toMonoidHom) (a.comap _) (b.preimage (continuous_upEquiv N))
      ⟨c, by rw [Subgroup.index_comap_of_surjective _ (eqv N).surjective, hc]⟩
  · intro hy
    obtain ⟨⟨z, hz, rfl⟩, h2⟩ := mem_memProPResidual_iff.1 hy
    refine ⟨z, mem_memProPResidual_iff.2 ⟨hz, fun V a b ⟨c, hc⟩ => ?_⟩, rfl⟩
    have := h2 (V.comap (eqv N).symm.toMonoidHom) (a.comap _) (b.preimage (continuous_upEquiv_symm N))
      ⟨c, by rw [Subgroup.index_comap_of_surjective _ (eqv N).symm.surjective, hc]⟩
    have e : (eqv N).symm (eqv N ⟨z, hz⟩) = ⟨z, hz⟩ := MulEquiv.symm_apply_apply _ _
    exact e ▸ this
theorem up_im_eq_im_up (N X : Subgroup (N0 : Subgroup F)) : up N0 (Im p N X) = Im p (up N0 N) (up N0 X) := by
  unfold Im
  rw [← up_op_eq_op_up, ← up_inf_normalizer]
  exact Subgroup.map_sup _ _ _
variable (N0) in
theorem kc_up_iff (N V : Subgroup (N0 : Subgroup F)) (k : (N0 : Subgroup F)) :
    CentralisesModProPResidual p (up N0 N) (up N0 V) (k : F) ↔ CentralisesModProPResidual p N V k := by
  unfold CentralisesModProPResidual
  rw [← up_op_eq_op_up]
  refine and_congr coe_mem_normalizer_up_iff ⟨fun h d hd => coe_mem_up_iff.1 (h d (coe_mem_up_iff.2 hd)), ?_⟩
  rintro h _ ⟨d, hd, rfl⟩
  exact coe_mem_up_iff.2 (h d hd)
omit [IsTopologicalGroup F] in
theorem rank_up_iff (O V : Subgroup (N0 : Subgroup F)) (m : ℕ) : HasCharacterRank p (up N0 O) (up N0 V) m ↔ HasCharacterRank p O V m := by
  unfold HasCharacterRank
  refine Eq.congr_left (Nat.card_congr
    { toFun := fun χ => ⟨χ.1.comp (eqv V).toMonoidHom, χ.2.1.comp_continuous (continuous_upEquiv V), fun d hd =>
        χ.2.2 _ (coe_mem_up_iff.2 hd)⟩
      invFun := fun χ => ⟨χ.1.comp (eqv V).symm.toMonoidHom, χ.2.1.comp_continuous (continuous_upEquiv_symm V), fun d hd =>
        χ.2.2 _ (coe_mem_up_iff.1 (by
          show ((((eqv V).symm d : V) : (N0 : Subgroup F)) : F) ∈ _
          rwa [coe_upEquiv_symm_apply]))⟩
      left_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 ((eqv V).apply_symm_apply d))
      right_inv := fun χ => Subtype.ext (MonoidHom.ext fun d => congrArg χ.1 ((eqv V).symm_apply_apply d)) })
omit [IsTopologicalGroup F] in
theorem res_ends_iff_up (T : SubgroupTreeData F) {N C V1 V2 : Subgroup (N0 : Subgroup F)} :
    (res T N0).AreEndsOfEdge N C V1 V2 ↔ T.AreEndsOfEdge (up N0 N) (up N0 C) (up N0 V1) (up N0 V2) :=
  and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (not_congr up_eq_up_iff.symm)
    (and_congr up_le_up_iff.symm up_le_up_iff.symm))))
omit [IsTopologicalGroup F] in
theorem exists_conj_up_iff {A X Y : Subgroup (N0 : Subgroup F)} :
    (∃ u ∈ up N0 A, up N0 Y = cj u (up N0 X)) ↔ ∃ u ∈ A, Y = cj u X := by
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩
    exact ⟨u, hu, up_eq_up_iff.1 (e.trans (up_conj₂ u X).symm)⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, coe_mem_up_iff.2 hu, up_conj₂ u X⟩
omit [IsTopologicalGroup F] in
theorem index_up_eq_mul (N : Subgroup (N0 : Subgroup F)) : (up N0 N).index = N.index * (N0 : Subgroup F).index :=
  Subgroup.index_map_subtype N

end
end AbsoluteGrothendieck.LeglessGraphSystems.OpenSubgroupRestriction
