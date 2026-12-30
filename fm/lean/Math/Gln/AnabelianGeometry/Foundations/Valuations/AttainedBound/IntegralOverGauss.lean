import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.AttainedBound.CharpolyIntegral
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ReductionDefs
import Gln.AnabelianGeometry.Foundations.TraceFormula.TraceDifference.ResidueFieldDescent

noncomputable section

namespace PadicSections
namespace G

open Polynomial IsLocalRing

theorem grdNineACharB_int {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L]
    (O : ValuationSubring k₁) (z : L) (W₀ : ValuationSubring L) (hW₀ : GrdGauss O z W₀)
    (R : ValuationSubring (IntermediateField.adjoin k₁ {z}))
    (hR : W₀.comap (algebraMap (IntermediateField.adjoin k₁ {z}) L) = R)
    [Algebra R L] [IsScalarTower R (IntermediateField.adjoin k₁ {z}) L]
    (y : L) (hy : y ∈ gaussIntegralFunctions O z) : IsIntegral R y := by
  classical
  by_contra hni
  have hy0 : y ≠ 0 := by rintro rfl; exact hni isIntegral_zero
  letI := invertibleOfNonzero (inv_ne_zero hy0)
  let B := Algebra.adjoin R {y⁻¹}
  let xi : B := ⟨y⁻¹, Algebra.subset_adjoin rfl⟩
  have hne : (maximalIdeal R).map (algebraMap R B) ⊔ Ideal.span {xi} ≠ ⊤ := by
    intro eq
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top
      (y⁻¹) (maximalIdeal R) (maximalIdeal.isMaximal R).ne_top eq
    have H : IsUnit p.leadingCoeff := of_not_not fun h => by simpa using sub_mem h hp
    have hpy : aeval y p = 0 := by simpa [invOf_eq_inv] using hpx
    exact hni ⟨C H.unit⁻¹.1 * p, by simp [Monic], by
      rw [← aeval_def, map_mul, hpy, mul_zero]⟩
  obtain ⟨V, hV1, hV2⟩ := Ideal.image_subset_nonunits_valuationSubring (A := B.toSubring) _ hne
  have hRV : ∀ r : R, algebraMap R L r ∈ V := fun r => hV1 (B.algebraMap_mem r)
  have hmV : ∀ r ∈ maximalIdeal R, V.valuation (algebraMap R L r) < 1 := by
    intro r hr
    have : algebraMap R L r ∈ V.nonunits :=
      hV2 ⟨algebraMap R B r, le_sup_left (α := Ideal B) (Ideal.mem_map_of_mem _ hr), rfl⟩
    exact (ValuationSubring.mem_nonunits_iff V).1 this
  have hyV : y ∉ V := by
    have : y⁻¹ ∈ V.nonunits :=
      hV2 ⟨xi, le_sup_right (α := Ideal B) (Ideal.subset_span rfl), rfl⟩
    exact ((V.inv_mem_nonunits_iff).1 this).resolve_left hy0
  have hcoe : ∀ r : R, algebraMap R L r = (((r : (IntermediateField.adjoin k₁ {z}))) : L) := fun r =>
    IsScalarTower.algebraMap_apply R (IntermediateField.adjoin k₁ {z}) L r
  have hRK : ∀ c : (IntermediateField.adjoin k₁ {z}), c ∈ R → (c : L) ∈ V := fun c hc => by
    have := hRV ⟨c, hc⟩
    rwa [hcoe] at this
  have hKV : ∀ c : (IntermediateField.adjoin k₁ {z}), (c : L) ∈ V → c ∈ R := by
    intro c hc
    by_contra hcR
    have hc0 : c ≠ 0 := by rintro rfl; exact hcR R.zero_mem
    have hci : c⁻¹ ∈ R := (R.mem_or_inv_mem c).resolve_left hcR
    have hvc : 1 < R.valuation c := lt_of_not_ge fun h => hcR ((R.valuation_le_one_iff c).1 h)
    have hcm : (⟨c⁻¹, hci⟩ : R) ∈ maximalIdeal R := by
      rw [ValuationSubring.valuation_lt_one_iff]
      show R.valuation c⁻¹ < 1
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hvc
    have h1 := hmV _ hcm
    rw [hcoe] at h1
    have h2 : V.valuation (c : L) ≤ 1 := (V.valuation_le_one_iff _).2 hc
    have hcL : (c : L) ≠ 0 := by simpa using hc0
    have e : ((c⁻¹ : (IntermediateField.adjoin k₁ {z})) : L) = (c : L)⁻¹ := by simp
    rw [e] at h1
    have h3 : V.valuation ((c : L) * (c : L)⁻¹) < 1 := by
      rw [map_mul]
      calc V.valuation (c : L) * V.valuation (c : L)⁻¹ ≤ 1 * V.valuation (c : L)⁻¹ := by gcongr
        _ < 1 := by rw [one_mul]; exact h1
    rw [mul_inv_cancel₀ hcL, map_one] at h3
    exact lt_irrefl _ h3
  have hW : ∀ c : (IntermediateField.adjoin k₁ {z}), (c : L) ∈ W₀ ↔ c ∈ R := fun c => by rw [← hR]; rfl
  have hG : GrdGauss O z V := by
    constructor
    · ext a
      rw [ValuationSubring.mem_comap, ← hW₀.1, ValuationSubring.mem_comap]
      have e : algebraMap k₁ L a = ((algebraMap k₁ (IntermediateField.adjoin k₁ {z}) a : (IntermediateField.adjoin k₁ {z})) : L) :=
        IsScalarTower.algebraMap_apply k₁ (IntermediateField.adjoin k₁ {z}) L a
      rw [e]
      exact ⟨fun h => (hW _).2 (hKV _ h), fun h => hRK _ ((hW _).1 h)⟩
    · intro P hPO hPu
      have h1 := hW₀.2 P hPO hPu
      set q : (IntermediateField.adjoin k₁ {z}) := aeval (IntermediateField.AdjoinSimple.gen k₁ z) P with hqdef
      have hq : (q : L) = aeval z P := (aeval_algHom_apply (IntermediateField.val _) _ P).symm
      have hq0 : (q : L) ≠ 0 := by
        rw [hq]; intro h; rw [h, map_zero] at h1; exact zero_ne_one h1
      rw [← hq] at h1 ⊢
      rw [Hzk.valuation_eq_one_iff_mem_and_inv_mem₁₃ _ _ hq0] at h1 ⊢
      have hqinv : ((q⁻¹ : (IntermediateField.adjoin k₁ {z})) : L) = (q : L)⁻¹ := by simp
      refine ⟨hRK _ ((hW _).1 h1.1), ?_⟩
      rw [← hqinv]
      exact hRK _ ((hW _).1 (by rw [hqinv]; exact h1.2))
  exact hyV (hy V hG)

end G
end PadicSections
