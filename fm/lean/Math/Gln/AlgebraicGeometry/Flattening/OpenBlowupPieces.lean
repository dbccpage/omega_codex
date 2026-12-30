import Gln.AlgebraicGeometry.Flattening.BlowupStatements

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory.PieceOpen

variable {S T T' Y Z : Scheme.{u}}

lemma isCartier_comap_comp_of_isOpenImmersion (hC : CartierLocalCriterion.{u}) {I : S.IdealSheafData} {g : Y ⟶ S} (h : IsCartier (I.comap g))
    (j : Z ⟶ Y) [IsOpenImmersion j] : IsCartier (I.comap (j ≫ g)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact (hC Y _).2.1 Z j h

lemma isIso_restrict (h : T' ⟶ T) (W : T.Opens) (s : W.toScheme ⟶ T') (e1 : s ≫ h = W.ι)
    (e2 : h ∣_ W ≫ s = (h ⁻¹ᵁ W).ι) : IsIso (h ∣_ W) := by
  have hr : Set.range s ⊆ Set.range (h ⁻¹ᵁ W).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change h (s x) ∈ W
    rw [← Scheme.Hom.comp_apply, e1]
    exact x.2
  refine ⟨IsOpenImmersion.lift (h ⁻¹ᵁ W).ι s hr, ?_, ?_⟩
  · rw [← cancel_mono (h ⁻¹ᵁ W).ι, Category.assoc, IsOpenImmersion.lift_fac, e2, Category.id_comp]
  · rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, e1,
      Category.id_comp]

lemma isIso_of_sec (hC : CartierLocalCriterion.{u}) {I : S.IdealSheafData} {t : T ⟶ S} {h : T' ⟶ T}
    (p' : Piece I (h ≫ t)) (W : T.Opens) (s : W.toScheme ⟶ T') (e1 : s ≫ h = W.ι) :
    IsIso (h ∣_ W) := by
  refine isIso_restrict h W s e1 (p'.uniq _ _ _ (isCartier_comap_comp_of_isOpenImmersion hC p'.cartier _) ?_).symm
  rw [Category.assoc, reassoc_of% e1, morphismRestrict_ι_assoc]

lemma piece_comp (hC : CartierLocalCriterion.{u}) {I : S.IdealSheafData} {t : T ⟶ S} (p : Piece I t)
    (h : T' ⟶ T) [IsOpenImmersion h] : Piece I (h ≫ t) := by
  refine ⟨isCartier_comap_comp_of_isOpenImmersion hC p.cartier h, fun Y a a' hc e => ?_, fun Y Z g k a hg hk e z => ?_⟩
  · rw [← cancel_mono h]
    exact p.uniq _ _ _ (by rwa [Category.assoc]) (by rwa [Category.assoc, Category.assoc])
  · obtain ⟨W, hW, h', e'⟩ := p.near Y Z g k (a ≫ h) hg hk (by rwa [Category.assoc]) z
    have e1 : (k ∣_ W ≫ h') ≫ t = (k ⁻¹ᵁ W).ι ≫ k ≫ g := by
      rw [Category.assoc, e', morphismRestrict_ι_assoc]
    have e2 : k ∣_ W ≫ h' = ((k ⁻¹ᵁ W).ι ≫ a) ≫ h :=
      p.uniq _ _ _ (e1 ▸ isCartier_comap_comp_of_isOpenImmersion hC hk _) (by rw [e1, ← e]; simp)
    obtain ⟨z', hz'⟩ : ∃ z' : (k ⁻¹ᵁ W).toScheme, (k ⁻¹ᵁ W).ι z' = z := ⟨⟨z, hW⟩, rfl⟩
    refine ⟨(pullback.fst h' h ≫ W.ι).opensRange, ⟨pullback.lift _ _ e2 z', ?_⟩,
      (pullback.fst h' h ≫ W.ι).isoOpensRange.inv ≫ pullback.snd h' h, ?_⟩
    · rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc, morphismRestrict_ι,
        Scheme.Hom.comp_apply, hz']
    · rw [Category.assoc, ← pullback.condition_assoc, e',
        ← Scheme.Hom.isoOpensRange_inv_comp (pullback.fst h' h ≫ W.ι)]
      simp only [Category.assoc]

end FlatteningTheory.PieceOpen

namespace FlatteningTheory

theorem rowPieceOpen (hC : CartierLocalCriterion.{u}) : RowPieceOpen.{u} := by
  intro S T T' I t h p
  refine ⟨fun p' => ?_, fun _ => PieceOpen.piece_comp hC p h⟩
  choose W hW s hs using p'.near T T' t h (𝟙 _) p.cartier p'.cartier (Category.id_comp _)
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion) W ?_ fun z => ?_
  · rintro _ ⟨z, rfl⟩
    exact Opens.mem_iSup.2 ⟨z, hW z⟩
  · have := PieceOpen.isIso_of_sec hC p' (W z) (s z)
      (p.uniq _ _ _ (PieceOpen.isCartier_comap_comp_of_isOpenImmersion hC p.cartier _) (by rw [Category.assoc, hs])).symm
    infer_instance

end FlatteningTheory
