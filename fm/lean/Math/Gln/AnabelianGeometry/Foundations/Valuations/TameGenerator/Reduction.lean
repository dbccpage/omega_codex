import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.InertiaStatements
import Gln.AnabelianGeometry.Foundations.Valuations.TameGenerator.RootsOfUnits

namespace PadicSections
namespace G

theorem tameInertiaGenerator_of_place_unique_of_conjugate {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A]
    [Algebra ka E] (hS : IsFiniteFunctionFieldSetting p ka E A) (hR : FixesPlaceAndConstantsInInertia p ka E A)
    (hG : ParameterKummerAutExists p ka E A) (hU : PlaceUniqueOverRadicalField p ka E A) (hC : PlacesConjugateOverIntermediate p ka E A) :
    TameInertiaGeneratorOverConstants p E A := by
  have : Fact p.Prime := ⟨hS.1⟩
  have : CharP ka p := hS.2.2.1
  have : CharP A p := charP_of_injective_ringHom
    (f := (algebraMap E A).comp (algebraMap ka E))
    ((algebraMap E A).injective.comp (algebraMap ka E).injective) p
  intro W hW
  refine ⟨?_, ?_⟩
  · intro s t ht hv hpar
    obtain ⟨σ, hσF, hσy⟩ := hG hS W hW s t ht hv hpar
    have hW' : ValuationSubringImage σ W ≠ ⊤ := by
      intro h
      apply hW
      calc W = ValuationSubringImage σ⁻¹ (ValuationSubringImage σ W) := by rw [valuationSubringImage_mul, inv_mul_cancel, valuationSubringImage_one]
        _ = ValuationSubringImage σ⁻¹ ⊤ := by rw [h]
        _ = ⊤ := by ext x; simp [ValuationSubringImage]
    have hagree : ∀ x ∈ ConstantsAdjoinFinset p E A s, x ∈ W ↔ x ∈ ValuationSubringImage σ W := by
      intro x hx
      simp only [ValuationSubringImage, ValuationSubring.mem_comap]
      show x ∈ W ↔ σ.symm x ∈ W
      have : σ.symm x = x := by
        conv_lhs => rw [← hσF x hx]
        exact σ.symm_apply_apply x
      rw [this]
    have hrad := hU hS W (ValuationSubringImage σ W) hW hW' s t ht hv hpar hagree
    obtain ⟨h, hhL, hhW⟩ := hC hS (PrimeToPRadicalField p E A (ConstantsAdjoinFinset p E A s) t) W (ValuationSubringImage σ W) hW hW'
      hrad
    have hsub : ∀ x ∈ ConstantsAdjoinFinset p E A s, x ∈ PrimeToPRadicalField p E A (ConstantsAdjoinFinset p E A s) t := fun x hx =>
      IntermediateField.subset_adjoin E _ (Or.inl hx)
    have hfixF : ∀ x ∈ ConstantsAdjoinFinset p E A s, (h * σ) x = x := by
      intro x hx
      show h (σ x) = x
      rw [hσF x hx, hhL x (hsub x hx)]
    have hfixW : FixesValuationSubring (h * σ) W := by
      unfold FixesValuationSubring
      rw [← valuationSubringImage_mul, hhW]
    refine ⟨h * σ, hR hS W hW _ hfixW fun a ha => hfixF a
      (IntermediateField.subset_adjoin E _ (Or.inl ha)), hfixF, ?_⟩
    intro N hN hpN y hy
    have hσt : σ t = t := hσF t ht
    have hroot : (σ y) ^ N = t := by rw [← map_pow, hy, hσt]
    have hmem : σ y ∈ PrimeToPRadicalField p E A (ConstantsAdjoinFinset p E A s) t :=
      IntermediateField.subset_adjoin E _ (Or.inr ⟨N, hN, hpN, hroot⟩)
    show IsPrimitiveRoot (h (σ y) / y) N
    rw [hhL _ hmem]
    exact hσy N hN hpN y hy
  · intro g hg u hu hu' hu0 hgu N hN hpN y hy
    exact inertia_fixes_root_of_fixed_unit hg hu hu' hu0 hgu hN hpN hy

end G
end PadicSections
