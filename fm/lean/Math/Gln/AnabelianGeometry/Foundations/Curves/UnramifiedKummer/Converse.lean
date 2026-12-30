import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Defs
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.MaximalProPExtension.PlacesAbove
import Gln.AnabelianGeometry.Foundations.Curves.FundamentalGroups.KummerTheory.OrderOfPower
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.DecompositionFieldValues
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.Transitivity
import Gln.AnabelianGeometry.Foundations.WildCovers.LaurentExpansion.ConstantResidue
import Gln.AnabelianGeometry.Foundations.Curves.ReductionOfPlaces.MinimalDivisorPoles

namespace PadicSections
namespace G

open B

private theorem valuation_map_lt_one_of_stabilizes₂ {E : Type} [Field E] {W : ValuationSubring E} {x : E}
    (hx : W.valuation x < 1) (σ : E ≃+* E) (hσ : ∀ a : E, σ a ∈ W ↔ a ∈ W) :
    W.valuation (σ x) < 1 := by
  have hxW : x ∈ W := (W.valuation_le_one_iff x).1 hx.le
  by_contra h
  push Not at h
  have h1 : W.valuation (σ x) = 1 := le_antisymm ((W.valuation_le_one_iff _).2 ((hσ x).2 hxW)) h
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at h1
    exact zero_ne_one h1
  have h2 : (σ x)⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have h3 : x⁻¹ ∈ W := by
    rw [← hσ, map_inv₀]; exact h2
  have h4 : W.valuation x⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 h3
  rw [map_inv₀] at h4
  have h5 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
  have : (1 : _) ≤ W.valuation x := by
    have := mul_le_mul_of_nonneg_right h4 (zero_le (a := W.valuation x))
    rwa [inv_mul_cancel₀ h5, one_mul] at this
  exact absurd hx (not_lt.2 this)

theorem twS1Conv : TwS1Conv := by
  intro k F _ _ _ S g n hH f E _ _ _ _ _ _ y hy _ hI
  obtain ⟨hk, hF, -, hn1, -⟩ := hH
  have := hk
  have hf0 : (f : F) ≠ 0 := f.ne_zero
  obtain ⟨hUF, hDF⟩ := PadicSections.G.K.exists_isUnif_and_exists_isDivOf hF
  obtain ⟨D, hD⟩ := hDF (f : F) hf0
  refine ⟨D, hD, fun V hV => ?_⟩
  obtain ⟨t, ht⟩ := hUF V
  obtain ⟨W0, hW0⟩ := PadicSections.K.PlaceExtensionExistence.ext_exists (K := E) V.1
  have hkW : ∀ c : k, algebraMap k E c ∈ W0 := fun c => by
    rw [IsScalarTower.algebraMap_apply k F E]; exact (hW0 _).2 (V.2.1 c)
  have hWt : W0 ≠ ⊤ := by
    rintro rfl
    apply V.2.2
    rw [eq_top_iff]
    intro a _
    exact (hW0 a).1 (ValuationSubring.mem_top _)
  let W : HPlace k E := ⟨W0, hkW, hWt⟩
  have hnot : ¬ twOverS k F S E W.1 := by
    rintro ⟨V', hV', he⟩
    have hVV : V' = V := by
      apply Subtype.ext
      ext a
      rw [← he, ValuationSubring.mem_comap]
      exact hW0 a
    exact hV (hVV ▸ hV')
  have hI1 := hI W hnot
  have hE : IsFunField k E := PadicSections.G.isFunField_of_finiteDimensional₅ hF
  have hstab : ∀ σ : E ≃ₐ[F] E, (∀ x : E, σ x ∈ W0 ↔ x ∈ W0) → σ = 1 := by
    intro σ hσ
    have hmem : σ ∈ galoisInertiaSet F E W0 := by
      refine ⟨hσ, fun a ha => ?_⟩
      obtain ⟨c, hc⟩ := PadicSections.Y.exists_const_valuation_sub_lt_one₅ hE W ((W0.valuation_le_one_iff a).2 ha)
      have hσc : σ (algebraMap k E c) = algebraMap k E c := by
        rw [IsScalarTower.algebraMap_apply k F E]; exact σ.commutes _
      have he : σ a - a = σ (a - algebraMap k E c) - (a - algebraMap k E c) := by
        rw [map_sub, hσc]; ring
      have h1 := valuation_map_lt_one_of_stabilizes₂ (W := W0) hc σ.toRingEquiv hσ
      rw [he]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hc)
    rw [hI1] at hmem
    exact hmem
  have hval : ∀ c : F, c ≠ 0 → ∃ z : ℤ, V.1.valuation c = V.1.valuation t ^ z := by
    intro c hc
    obtain ⟨Dc, hDc⟩ := hDF c hc
    exact ⟨Dc V, hDc V t ht⟩
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have hA := PadicSections.K.ArchimedeanValueGroup.arch V.1 W0 hW0 t hval
  have hram : ∀ a : E, ∃ b : F, W0.valuation a = W0.valuation (algebraMap F E b) := fun a =>
    PadicSections.K.S3ValI.arch PadicSections.K.valuationSubringsConjugate_holds₂ F E inferInstance W0 a hA (fun σ hσ => by
      rw [hstab σ hσ]; rfl)
  exact PadicSections.K.OrderOfKummerPower.dvd_ord n (by omega) (f : F) y hy hf0 V W0 hW0 hram
    hDF D hD t ht

end G
end PadicSections
