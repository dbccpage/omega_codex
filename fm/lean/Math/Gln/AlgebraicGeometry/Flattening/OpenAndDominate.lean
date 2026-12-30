import Gln.AlgebraicGeometry.Flattening.Monomorphism

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory.IsDominatedProduct

lemma supp {S S' : Scheme.{u}} {I : S.IdealSheafData} {U : S.Opens} (b : S' ⟶ S)
    (h : (I.support : Set S) = (U : Set S)ᶜ) :
    ((I.comap b).support : Set S') = ((b ⁻¹ᵁ U : S'.Opens) : Set S')ᶜ := by
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, h]
  rfl

lemma mono {S S' X : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (U : S.Opens) [Mono (f ∣_ U)] :
    Mono (strictTransform f b U ∣_ b ⁻¹ᵁ U) := by
  refine ⟨fun p q h => ?_⟩
  have w : ∀ r : _ ⟶ (strictTransform f b U ⁻¹ᵁ b ⁻¹ᵁ U).toScheme,
      r ≫ (strictTransform f b U ∣_ b ⁻¹ᵁ U) = q ≫ (strictTransform f b U ∣_ b ⁻¹ᵁ U) →
      (q ≫ (strictTransform f b U ∣_ b ⁻¹ᵁ U)) ≫ (b ⁻¹ᵁ U).ι =
      ((r ≫ Scheme.Opens.ι _) ≫ (overPart f b U).ι.imageι) ≫ pullback.snd f b := by
    intro r hr
    rw [← hr, Category.assoc, morphismRestrict_ι, Category.assoc, Category.assoc]
    rfl
  rw [← cancel_mono (Scheme.Opens.ι _), ← cancel_mono (overPart f b U).ι.imageι]
  apply pullback.hom_ext
  · refine Mono.ext_over f U ((q ≫ (strictTransform f b U ∣_ b ⁻¹ᵁ U)) ≫ b ∣_ U) ?_ ?_
    · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, w p h, Category.assoc,
        ← pullback.condition, ← Category.assoc]
    · rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, w q rfl, Category.assoc,
        ← pullback.condition, ← Category.assoc]
  · rw [← w p h, ← w q rfl]

end FlatteningTheory.IsDominatedProduct

namespace FlatteningTheory

theorem headFlatten (hF : RowFlatten.{u}) (hB : HeadBlowup.{u}) : HeadFlatten.{u} := by
  intro S X _ _ U f _ _ _ hU h1 h2
  obtain ⟨I, hI, hs, H⟩ := hF S X U f hU h1 h2
  obtain ⟨S', b, hb⟩ := (hB S I).1
  refine ⟨S', b, ⟨I, hI, hs, hb⟩, (H S' b hb.cartier).1, (H S' b hb.cartier).2, ?_, ?_⟩ <;>
    unfold strictTransform <;> infer_instance

theorem headOpen (hF : RowFlatten.{u}) (hB : HeadBlowup.{u}) : HeadOpen.{u} := by
  intro S X _ _ U f _ _ _ hU h1
  obtain ⟨S', b, ⟨I, hI, hs, hb⟩, h2, h3, -⟩ :=
    headFlatten hF hB S X U f hU inferInstance inferInstance
  have : IsSeparated (strictTransform f b U) := by unfold strictTransform; infer_instance
  have := rowMono _ _ _ _ (strictTransform f b U) hb.cartier (IsDominatedProduct.supp b hs) (IsDominatedProduct.mono f b U)
  exact ⟨S', b, ⟨I, hI, hs, hb⟩, IsOpenImmersion.of_flat_of_mono _⟩

theorem headDominate (hF : RowFlatten.{u}) (hB : HeadBlowup.{u}) : AdmissibleBlowupDomination.{u} := by
  intro S X _ _ U f _ hU h1
  obtain ⟨S', b, ⟨I, hI, hs, hb⟩, h2⟩ := headOpen hF hB S X U f hU inferInstance
  obtain ⟨h3, h4⟩ := Mono.cart hb.cartier (IsDominatedProduct.supp b hs)
  have w : (b ∣_ U ≫ inv (f ∣_ U) ≫ (f ⁻¹ᵁ U).ι) ≫ f = (b ⁻¹ᵁ U).ι ≫ b := by
    rw [Category.assoc, Category.assoc, ← morphismRestrict_ι f, IsIso.inv_hom_id_assoc,
      morphismRestrict_ι]
  have P := isPullback_morphismRestrict (pullback.snd f b ≫ b) U
  have w' : b ∣_ U ≫ U.ι = pullback.lift _ _ w ≫ pullback.snd f b ≫ b := by
    rw [pullback.lift_snd_assoc, morphismRestrict_ι]
  obtain ⟨s, hs'⟩ : ∃ s : _ ⟶ (overPart f b U).toScheme,
      s ≫ (overPart f b U).ι = pullback.lift _ _ w := ⟨P.lift _ _ w', P.lift_snd _ _ w'⟩
  have e : (s ≫ (overPart f b U).ι.toImage) ≫ strictTransform f b U = (b ⁻¹ᵁ U).ι := by
    unfold strictTransform
    rw [Category.assoc, Scheme.Hom.toImage_imageι_assoc, ← Category.assoc, hs', pullback.lift_snd]
  have : IsDominant ((s ≫ (overPart f b U).ι.toImage) ≫ strictTransform f b U) := by
    rw [e]; infer_instance
  have := IsDominant.of_comp (s ≫ (overPart f b U).ι.toImage) (strictTransform f b U)
  have : UniversallyClosed (strictTransform f b U) := by unfold strictTransform; infer_instance
  have : IsIso (strictTransform f b U) := (isIso_iff_isOpenImmersion_and_surjective _).2
    ⟨h2, Surjective.of_universallyClosed_of_isDominant _⟩
  refine ⟨S', b, ⟨I, hI, hs, hb⟩,
    inv (strictTransform f b U) ≫ (overPart f b U).ι.imageι ≫ pullback.fst f b, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition, IsIso.inv_comp_eq]
  unfold strictTransform
  rw [Category.assoc]

end FlatteningTheory
