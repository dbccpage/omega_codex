import Gln.AlgebraicGeometry.Flattening.NagataStatements
import Gln.AlgebraicGeometry.Flattening.Monomorphism

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped nonZeroDivisors

universe u

namespace FlatteningTheory

namespace Strict

lemma blow {Y Y' W Z : Scheme.{u}} {J : Y.IdealSheafData} {b : Y' ⟶ Y} (h : W ⟶ Y)
    (hb : IsBlowup J b) (ι : Z ⟶ pullback h b) [Mono ι]
    (hc : IsCartier ((J.comap b).comap (ι ≫ pullback.snd h b)))
    (hl : ∀ (T : Scheme.{u}) (t : T ⟶ pullback h b),
      IsCartier (J.comap (t ≫ pullback.snd h b ≫ b)) → ∃ k : T ⟶ Z, k ≫ ι = t) :
    IsBlowup (J.comap h) (ι ≫ pullback.fst h b) := by
  refine ⟨?_, fun T g hg => ?_⟩
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc] at hc ⊢
    rwa [pullback.condition]
  · rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨k0, hk0, huniq⟩ := hb.univ T _ hg
    obtain ⟨k, hk⟩ := hl T (pullback.lift g k0 hk0.symm)
      (by rwa [pullback.lift_snd_assoc, hk0])
    refine ⟨k, ?_, fun k' hk' => ?_⟩
    · show k ≫ ι ≫ pullback.fst h b = g
      rw [← Category.assoc, hk, pullback.lift_fst]
    · rw [← cancel_mono ι, hk]
      apply pullback.hom_ext
      · rw [pullback.lift_fst, Category.assoc]; exact hk'
      · rw [pullback.lift_snd]
        refine huniq _ ?_
        show ((k' ≫ ι) ≫ pullback.snd h b) ≫ b = g ≫ h
        rw [Category.assoc, ← pullback.condition, ← hk']
        simp only [Category.assoc]

lemma cartier_image (hCo : RowComap.{u}) {Y P O : Scheme.{u}} {K : Y.IdealSheafData}
    (hK : IsCartier K) (γ : O ⟶ P) [QuasiCompact γ] (π : P ⟶ Y)
    (hs : ∀ o, (γ ≫ π) o ∉ K.support) : IsCartier (K.comap (γ.imageι ≫ π)) := by
  intro z
  obtain ⟨V, hV, a, -, ha⟩ := hK ((γ.imageι ≫ π) z)
  obtain ⟨N, hN, hzN, hle⟩ := exists_isAffineOpen_mem_and_subset
    (U := π ⁻¹ᵁ V.1) (x := γ.imageι z) hV
  have e : γ.imageι ⁻¹ᵁ N ≤ (γ.imageι ≫ π) ⁻¹ᵁ V.1 := fun x hx => hle hx
  refine ⟨⟨γ.imageι ⁻¹ᵁ N, hN.preimage γ.imageι⟩, hzN,
    (γ.imageι ≫ π).appLE V.1 (γ.imageι ⁻¹ᵁ N) e a, ?_, ?_⟩
  · refine mem_nonZeroDivisors_of_injective (f := (γ.toImage.app (γ.imageι ⁻¹ᵁ N)).hom)
      (γ.toImage_app_injective ⟨N, hN⟩) (IsUnit.mem_nonZeroDivisors ?_)
    refine O.toRingedSpace.isUnit_of_isUnit_germ _ _ fun x hx => (O.mem_basicOpen _ x hx).1 ?_
    have h0 : (γ.imageι ≫ π) (γ.toImage x) = (γ ≫ π) x := by
      rw [← Scheme.Hom.comp_apply, ← Category.assoc, Scheme.Hom.toImage_imageι]
    have h1 := hs x
    rw [← h0, Scheme.IdealSheafData.mem_support_iff_of_mem (U := V) (e hx), ha,
      Scheme.zeroLocus_span, Scheme.zeroLocus_singleton] at h1
    have h2 : x ∈ γ.toImage ⁻¹ᵁ γ.image.basicOpen
        ((γ.imageι ≫ π).appLE V.1 (γ.imageι ⁻¹ᵁ N) e a) := by
      rw [Scheme.basicOpen_appLE]
      exact ⟨hx, not_not.1 h1⟩
    rwa [Scheme.preimage_basicOpen] at h2
  · rw [hCo Y _ K _ V ⟨γ.imageι ⁻¹ᵁ N, hN.preimage γ.imageι⟩ e, ha, Ideal.map_span,
      Set.image_singleton]

lemma supp {Y T : Scheme.{u}} {J : Y.IdealSheafData} {U : Y.Opens}
    (hU : (J.support : Set Y) = (U : Set Y)ᶜ) (g : T ⟶ Y) :
    ((J.comap g).support : Set T) = ((g ⁻¹ᵁ U : T.Opens) : Set T)ᶜ := by
  rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage, hU]
  rfl

lemma lift_image {P T : Scheme.{u}} (O : P.Opens) (t : T ⟶ P)
    (hd : IsSchemeTheoreticallyDominant (t ⁻¹ᵁ O).ι) : ∃ k : T ⟶ O.ι.image, k ≫ O.ι.imageι = t := by
  have : O.ι.imageι.ker ≤ t.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι, ← Scheme.IdealSheafData.map_bot t, ← hd.1,
      ← Scheme.Hom.ker_comp, ← morphismRestrict_ι]
    exact Scheme.Hom.le_ker_comp _ _
  exact ⟨_, IsClosedImmersion.lift_fac _ t this⟩

end Strict

open Strict in
theorem rowStrict (hCo : RowComap.{u}) (hCa : CartierLocalCriterion.{u}) : RowStrict.{u} := by
  intro Y Y' W J b h hb
  refine ⟨fun _ => ?_, fun U hU => ?_⟩
  · have := blow h hb (𝟙 _) ((hCa Y' _).2.1 _ _ hb.cartier) fun T t _ => ⟨t, Category.comp_id t⟩
    rwa [Category.id_comp] at this
  · have hq : QuasiCompact (pullback.snd h b ⁻¹ᵁ b ⁻¹ᵁ U).ι := by
      first
      | exact MorphismProperty.of_isPullback (P := @QuasiCompact)
          (isPullback_morphismRestrict (pullback.snd h b) (b ⁻¹ᵁ U))
          (Mono.cart hb.cartier (supp hU b)).1
      | exact MorphismProperty.of_isPullback (P := @QuasiCompact)
          (isPullback_morphismRestrict (pullback.snd h b) (b ⁻¹ᵁ U)).flip
          (Mono.cart hb.cartier (supp hU b)).1
    have : QuasiCompact (overPart h b U).ι := hq
    refine blow h hb _ (cartier_image hCo hb.cartier _ _ fun o ho => ?_) fun T t ht =>
      lift_image _ t (Mono.cart ht (supp hU _)).2
    rw [← SetLike.mem_coe, supp hU b] at ho
    exact ho o.2

end FlatteningTheory
