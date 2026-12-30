import Gln.AlgebraicGeometry.Flattening.NagataStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace FlatteningTheory

lemma dom_toImage {X P : Scheme.{u}} (j : X ⟶ P) [QuasiCompact j] :
    IsSchemeTheoreticallyDominant j.toImage := by
  refine ⟨Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : P.affineOpens => ⟨j.imageι ⁻¹ᵁ U.1, U.2.preimage _⟩) ?_ fun U => ?_⟩
  · exact j.imageι.iSup_preimage_eq_top (iSup_affineOpens_eq_top P)
  · refine le_bot_iff.1 ((j.toImage.ideal_ker_le _).trans ?_)
    exact ((RingHom.injective_iff_ker_eq_bot _).1 (j.toImage_app_injective U)).le

lemma cpt_of_immersion {S X P : Scheme.{u}} [QuasiSeparatedSpace S] {f : X ⟶ S} {V : X.Opens}
    (hV : IsCompact (V : Set X)) (j : V.toScheme ⟶ P) (g : P ⟶ S) [IsImmersion j] [IsProper g]
    (w : j ≫ g = V.ι ≫ f) : Nonempty (Cpt f V) := by
  have : CompactSpace V.toScheme := isCompact_iff_compactSpace.1 hV
  have : QuasiSeparatedSpace P := quasiSeparatedSpace_of_quasiSeparated g
  have : QuasiCompact j := inferInstance
  have := dom_toImage j
  exact ⟨{ P := j.image, j := j.toImage, g := j.imageι ≫ g, w := by simpa using w }⟩

theorem headNagata (hA : RowAff.{u}) (hS : RowSep.{u}) (h1 : RowOpen1.{u}) (h2 : RowOpen2.{u})
    (hJ : RowJoin.{u}) : HeadNagata.{u} := by
  intro S X _ _ f _ _ _
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have key : ∃ V : X.Opens, Set.univ ⊆ (V : Set X) ∧ IsCompact (V : Set X) ∧
      Nonempty (Cpt f V) := by
    refine isCompact_univ.induction_on (p := fun K => ∃ V : X.Opens, K ⊆ (V : Set X) ∧
      IsCompact (V : Set X) ∧ Nonempty (Cpt f V)) ?_ ?_ ?_ ?_
    · exact ⟨⊥, by simp, by simp,
        hA S X f ⟨⊥, isAffineOpen_bot S⟩ ⟨⊥, isAffineOpen_bot X⟩ bot_le⟩
    · rintro s t hst ⟨V, h, h'⟩
      exact ⟨V, hst.trans h, h'⟩
    · rintro s t ⟨U₁, s₁, k₁, ⟨c₁⟩⟩ ⟨U₂, s₂, k₂, ⟨c₂⟩⟩
      obtain ⟨c₁, c₂, O₁, O₂, h⟩ := hS S X f U₁ U₂ k₁ k₂ c₁ c₂
      obtain ⟨c₁, c₂, O₁, O₂, h, o₁⟩ := h1 S X f U₁ U₂ k₁ k₂ c₁ c₂ O₁ O₂ h
      obtain ⟨c₁, c₂, O₁, O₂, h, o₁, o₂⟩ := h2 S X f U₁ U₂ k₁ k₂ c₁ c₂ O₁ O₂ h o₁
      obtain ⟨P, j, g, _, _, w⟩ := hJ S X f U₁ U₂ k₁ k₂ c₁ c₂ O₁ O₂ h o₁ o₂
      have k : IsCompact ((U₁ ⊔ U₂ : X.Opens) : Set X) := k₁.union k₂
      exact ⟨U₁ ⊔ U₂, Set.union_subset_union s₁ s₂, k, cpt_of_immersion k j g w⟩
    · intro x _
      obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (f x)) isOpen_univ
      obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (f ⁻¹ᵁ V : X.Opens) from hxV) (f ⁻¹ᵁ V).2
      exact ⟨W, mem_nhdsWithin_of_mem_nhds (W.2.mem_nhds hxW), W, subset_rfl,
        IsAffineOpen.isCompact hW, hA S X f ⟨V, hV⟩ ⟨W, hW⟩ hle⟩
  obtain ⟨V, hV, -, ⟨c⟩⟩ := key
  obtain rfl : V = ⊤ := top_le_iff.1 hV
  exact ⟨c.P, X.topIso.inv ≫ c.j, c.g, inferInstance, c.pr, by
    rw [Category.assoc, c.w]; exact X.topIso.inv_hom_id_assoc f⟩

end FlatteningTheory
