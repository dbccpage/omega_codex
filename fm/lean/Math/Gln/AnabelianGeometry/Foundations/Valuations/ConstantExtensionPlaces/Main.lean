import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.PlaceCount
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtensionGenus.PlacesStatement
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantExtensionPlaces.UniformizerPreserved

noncomputable section

namespace PadicSections
namespace G

open B

theorem constExt_valuationSubring_ne_top {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (V : HPlace ka K) (W : ValuationSubring (ConstantFieldCompositum₃ ka K))
    (hc : W.comap (algebraMap K (ConstantFieldCompositum₃ ka K)) = V.1) : W ≠ ⊤ := by
  intro h
  apply V.2.2
  rw [← hc, h]
  ext x
  simp [ValuationSubring.mem_comap]

theorem placesOverSet_pos {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K]
    (hK : IsFunField ka K) (V : HPlace ka K) :
    letI := PlaceResidueAlgebra V
    letI := ConstantsAlgebra₂ ka K
    0 < Nat.card (IsLocalRing.ResidueField V.1 →ₐ[ka] closureConstantSubfield ka K) := by
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  haveI := placeResidueFieldFinite_holds ka K hK V
  haveI := finiteDimensional_place_residueField V
  rw [card_place_residueField_embeddings, finrank_place_residueField_eq_deg]
  exact Module.finrank_pos

theorem constExtPlacesCard_holds : ConstExtPlacesCard := by
  intro ka K _ _ _ _ S hK
  letI := constantExtensionAlgebra ka K
  classical
  have hKc := hK.2.2
  let β : S → Type := fun V => (letI := PlaceResidueAlgebra V.1; letI := ConstantsAlgebra₂ ka K;
    IsLocalRing.ResidueField V.1.1 →ₐ[ka] closureConstantSubfield ka K)
  haveI hfin : ∀ V : S, Finite (β V) := fun V =>
    Nat.finite_of_card_ne_zero (placesOverSet_pos hK V.1).ne'
  let G : (Σ V : S, β V) → constantExtensionPlacesOver ka K S := fun x =>
    ⟨⟨PlaceOfEmbedding₂ hK x.1.1 x.2, fun c => constantInConstExt_mem_valuationSubring _ c,
      constExt_valuationSubring_ne_top x.1.1 _ (placeOfEmbedding₂_comap hK x.1.1 x.2)⟩,
      x.1.1, x.1.2, placeOfEmbedding₂_comap hK x.1.1 x.2⟩
  have hinj : Function.Injective G := by
    rintro ⟨⟨V, hV⟩, ψ⟩ ⟨⟨V', hV'⟩, ψ'⟩ h
    have hW : PlaceOfEmbedding₂ hK V ψ = PlaceOfEmbedding₂ hK V' ψ' := congrArg (fun w => w.1.1) h
    have hVV : V = V' := Subtype.ext (by
      rw [← placeOfEmbedding₂_comap hK V ψ, ← placeOfEmbedding₂_comap hK V' ψ', hW])
    subst hVV
    letI := PlaceResidueAlgebra V
    letI := ConstantsAlgebra₂ ka K
    have : ψ = ψ' := AlgHom.ext (fun r => by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
      have h1 := placeOfEmbedding₂_res hK V ψ a
      rw [hW] at h1
      exact constant_eq_of_valuation_sub_lt_one _ _ _ _ h1 (placeOfEmbedding₂_res hK V ψ' a))
    subst this
    rfl
  have hsurj : Function.Surjective G := by
    rintro ⟨W, V₀, hV₀, hc⟩
    haveI := placeResidueFieldFinite_holds ka K hK V₀
    refine ⟨⟨⟨V₀, hV₀⟩, ResidueFieldEmbedding V₀ W.1 hc⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    refine valuationSubring_eq_of_constant_congruence hKc V₀ _ _ (placeOfEmbedding₂_comap hK V₀ _) hc (fun a ha c => ?_)
    have e1 := placeOfEmbedding₂_iff hK V₀ (ResidueFieldEmbedding V₀ W.1 hc) ⟨a, ha⟩ c
    have e2 := valuation_sub_lt_one_iff_eq_residueConstant V₀ W.1 hc ⟨a, ha⟩ c
    rw [residueFieldEmbedding_res] at e1
    exact e1.trans e2.symm
  let e := Equiv.ofBijective G ⟨hinj, hsurj⟩
  refine ⟨Set.finite_coe_iff.1 (Finite.of_equiv _ e), ?_⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sigma]
  unfold hcDegS
  push_cast
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl (fun V _ => ?_)
  haveI := placeResidueFieldFinite_holds ka K hK V.1
  exact_mod_cast card_place_residueField_embeddings V.1

end G
end PadicSections

end

noncomputable section

namespace PadicSections
namespace G

open B

theorem constExtPlaceOverUnramified_holds : ConstExtPlaceOverUnramified := by
  intro ka K _ _ _ _ hK V
  letI := constantExtensionAlgebra ka K
  refine ⟨?_, fun t ht W hW => constExtUniformizer_holds ka K hK V W.1 hW t ht⟩
  letI := PlaceResidueAlgebra V
  letI := ConstantsAlgebra₂ ka K
  obtain ⟨ψ⟩ := (Nat.card_pos_iff.1 (placesOverSet_pos hK V)).1
  exact ⟨⟨PlaceOfEmbedding₂ hK V ψ, fun c => constantInConstExt_mem_valuationSubring _ c,
    constExt_valuationSubring_ne_top V _ (placeOfEmbedding₂_comap hK V ψ)⟩, placeOfEmbedding₂_comap hK V ψ⟩

end G
end PadicSections

end
