import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPointPairs.ResidueFieldPBasis
import Gln.AnabelianGeometry.Foundations.Curves.GenericPointPairs.FixedElementsPurelyInseparable
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.RadicialEquality
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.CorrespondingPointField
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PurelyInseparableBound
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.CubicThetaCoordinates.PointFieldFinitelyGenerated
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.Curves.CartierOnProduct.PowerExpansion

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace ResidueFieldEquality

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem map_mem {B B' : IntermediateField k Ω} (τ : Ω ≃ₐ[k] Ω) (h : B.map τ.toAlgHom ≤ B') :
    ∀ b ∈ B, τ b ∈ B' := fun b hb => h ⟨b, hb, rfl⟩

theorem sub_eq {B B' : IntermediateField k Ω} (σ : Ω ≃ₐ[k] Ω) (h1 : ∀ b ∈ B, σ b ∈ B')
    (h2 : ∀ b ∈ B', σ⁻¹ b ∈ B) : B.toSubfield.map σ.toRingEquiv.toRingHom = B'.toSubfield := by
  apply le_antisymm
  · rintro _ ⟨b, hb, rfl⟩; exact h1 b hb
  · intro x hx
    refine ⟨σ⁻¹ x, h2 x hx, ?_⟩
    change σ (σ⁻¹ x) = x
    exact σ.apply_symm_apply x

theorem aEq (hCf : CurveWithFormSecondClause) (hGn : PlaceDivisorTowerClause) (hGv : GenericValuesStatement) (hAc : PlaceDivisorThirdStatement) (hC0 : C0) (hDe : DerivationStatement) (hDe2 : DerivationStatementTwo) :
    CorrespondingPointField.GenericPartnerFieldEq := by
  intro p k Ω _ _ _ hp hU C hC hMd h T hT π hπ hI N c hN hc P V' hP hV' hPV σ hσ hσP
  have : Fact p.Prime := ⟨hp⟩
  have : CharP k p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap k Ω).injective p
  have : ExpChar Ω p := ExpChar.prime hp
  have hCl : IsAlgClosedFiniteTrdeg (k0 k k Ω) := (hC0 p k k Ω hp hU).1
  have hsw := GenericPairSwap.swap hp hU hT hπ hI hN hc hP hPV σ hσ hσP
  have hσi : ∀ a ∈ k0 k k Ω, σ⁻¹ a = a := by
    intro a ha
    have := hσ a ha
    apply σ.injective
    change σ (σ.symm a) = σ a
    rw [σ.apply_symm_apply, this]
  have g1 : C.gp σ⁻¹ V' = P := by rw [← hσP]; exact GenericPairSwap.galoisAction_inv_apply₂ hAc hp hU hC σ P
  have g2 : C.gp σ⁻¹ P = V' := by rw [← hsw]; exact GenericPairSwap.galoisAction_inv_apply₂ hAc hp hU hC σ V'
  have i1 := map_mem σ (hσP ▸ map_pointField_le_pointField_galoisPlace hC σ hσ P)
  have i2 := map_mem σ (hsw ▸ map_pointField_le_pointField_galoisPlace hC σ hσ V')
  have i3 := map_mem σ⁻¹ (g1 ▸ map_pointField_le_pointField_galoisPlace hC σ⁻¹ hσi V')
  have i4 := map_mem σ⁻¹ (g2 ▸ map_pointField_le_pointField_galoisPlace hC σ⁻¹ hσi P)
  have h1 := sub_eq σ i1 i3
  have h2 := sub_eq σ i2 i4
  have hPin : ∀ f ∈ C.FunctionSubfieldOver (k0 k k Ω), f ∈ P.1 := fun f hf => FunctionFieldAutomorphism.gen_mem hGv hp hU hC hP hf
  obtain ⟨sP, -, hsP⟩ := exists_finset_pointField_le_adjoin hp hU C hC P hP
  obtain ⟨sV, hsVE, hsV⟩ := exists_finset_pointField_le_adjoin hp hU C hC V' hV'
  have hFtr : Algebra.trdeg k (C.ptF (k0 k k Ω) P) < Cardinal.aleph0 := by
    have h1' := PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono hsP
    have h2' : IntermediateField.adjoin k ((k0 k k Ω : Set Ω) ∪ (sP : Set Ω)) ≤
        k0 k k Ω ⊔ IntermediateField.adjoin k (sP : Set Ω) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro a (ha | ha)
      · exact (le_sup_left : k0 k k Ω ≤ _) ha
      · exact (le_sup_right : IntermediateField.adjoin k (sP : Set Ω) ≤ _)
          (IntermediateField.subset_adjoin k _ ha)
    have h3 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono h2'
    have h4 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le (k0 k k Ω) (IntermediateField.adjoin k (sP : Set Ω))
    have h5 := PadicSections.G.TranscendenceDegreeSupBound.trdeg_adjoin_le (K := k) (sP : Set Ω)
    have h6 : Cardinal.mk (sP : Set Ω) < Cardinal.aleph0 := sP.finite_toSet.lt_aleph0
    exact h1'.trans_lt (h3.trans_lt (h4.trans_lt (Cardinal.add_lt_aleph0 hCl.2 (h5.trans_lt h6))))
  have hE' : C.ptF (k0 k k Ω) V' ≤
      IntermediateField.adjoin k ((C.ptF (k0 k k Ω) P : Set Ω) ∪ (sV : Set Ω)) :=
    hsV.trans (IntermediateField.adjoin.mono _ _ _
      (Set.union_subset_union_left _ (fun a ha => FixedFieldOfPoint.k0_le P ha)))
  have hfix : ∀ τ : Ω ≃ₐ[k] Ω, (∀ a ∈ C.ptF (k0 k k Ω) P, τ a = a) →
      ∀ a ∈ C.ptF (k0 k k Ω) V', τ a = a := fun τ hτ =>
    FixedFieldOfPoint.fix_A' hCf hGn hp hU hC hT hπ hI hN hc hPin hV' hPV τ hτ
  obtain ⟨e, he⟩ := exists_pow_prime_pow_mem_of_fixed hC0 hp hU _ _ hFtr sV hsVE hE' hfix
  obtain ⟨Δ⟩ := hDe p k k Ω hp hU C hC
  have ht₀ : Δ.t₀ ∈ C.FunctionSubfieldOver (k0 k k Ω) := Subfield.subset_closure (Or.inl Δ.h₀)
  set t := C.vl P Δ.t₀ with htdef
  have ht : t ∈ C.ptF (k0 k k Ω) P := placeValue_mem_ptF C _ P _ ht₀ (hPin _ ht₀)
  have htp : ∀ y ∈ C.ptF (k0 k k Ω) P, y ^ p ≠ t := by
    intro y hy hyt
    obtain ⟨g, hg, rfl⟩ := FunctionFieldAutomorphism.ex_of hGv hp hU hC hP hy
    have e1 : C.vl P (g ^ p) = C.vl P g ^ p :=
      map_pow (PlaceValueHomSpan.genericValueRingHom hCf hGn hGv hp hU hC hP) ⟨g, hg⟩ p
    have hgp : g ^ p = Δ.t₀ :=
      eq_of_value_eq_at_genericPoint hGv hp hU hC hP (pow_mem hg p) ht₀ (by rw [e1, hyt])
    have hdr := ((hDe2 p k k Ω hp hU C hC Δ).1 Δ.t₀).2 ⟨g, hgp.symm⟩
    rw [Δ.h₁] at hdr
    exact one_ne_zero hdr
  have hspan := PlaceValueHomSpan.span_t hCf hGn hGv hp hU hC hP Δ.t₀ ht₀
    (fun f hf => exists_pth_power_expansion_coordinate p k k Ω hp hU C hC Δ hCl hf)
  have hrc := FrobeniusPowerClosure.rc p σ.toRingEquiv (C.ptF (k0 k k Ω) P).toSubfield
    (C.ptF (k0 k k Ω) V').toSubfield h1 h2 t ht htp hspan e he
  exact IntermediateField.toSubfield_injective hrc

end ResidueFieldEquality

end PadicSections.G.Mv
