import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PoleDegreeInequality
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.PlacesAboveStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.FunctionFields.UniformizerExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KernelOfReduction.RiemannRochSpaces

noncomputable section

namespace PadicSections
namespace V

open B

theorem deg_poleDivisor_eq_finrank₂ (hZ : ZeroDivisorDegreeEqFinrank) {k F : Type} [Field k] [CharZero k] [Field F]
    [Algebra k F] (hF : IsFunField k F) {z : F} (hz : Transcendental k z) {B : HDiv k F}
    (hB : TowGenUp_IsPole z B) :
    B.deg = (Module.finrank (IntermediateField.adjoin k ({z} : Set F)) F : ℤ) := by
  classical
  have hz0 : z ≠ 0 := by
    rintro rfl; exact hz (isAlgebraic_zero)
  have hzi : Transcendental k z⁻¹ := fun h => hz (IsAlgebraic.inv_iff.1 h)
  obtain ⟨s, o, hs, ho, hsum⟩ := hZ k F hF z⁻¹ hzi
  have hadj : IntermediateField.adjoin k ({z⁻¹} : Set F) = IntermediateField.adjoin k ({z} : Set F) := by
    apply le_antisymm
    · exact IntermediateField.adjoin_simple_le_iff.2
        ((IntermediateField.adjoin k ({z} : Set F)).inv_mem (IntermediateField.mem_adjoin_simple_self k z))
    · have h := (IntermediateField.adjoin k ({z⁻¹} : Set F)).inv_mem
        (IntermediateField.mem_adjoin_simple_self k z⁻¹)
      rw [inv_inv] at h
      exact IntermediateField.adjoin_simple_le_iff.2 h
  rw [hadj] at hsum
  have key : ∀ V : HPlace k F, (V ∈ s ↔ B V ≠ 0) ∧ (V ∈ s → B V = (o V : ℤ)) := by
    intro V
    obtain ⟨t, ht⟩ := Sec4RUnifB_unif.{0} k F hF V
    have h0 : 0 < V.1.valuation t := zero_lt_valuation_of_isUnif V ht
    rcases hB V t ht with h | h
    · have hnot : V ∉ s := by
        rw [hs V]
        intro hlt
        have h1 : V.1.valuation z ≤ 1 := (V.1.valuation_le_one_iff _).2 h.2
        have h2 : V.1.valuation z * V.1.valuation z⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
        have h3 : V.1.valuation z * V.1.valuation z⁻¹ ≤ 1 * V.1.valuation z⁻¹ := by gcongr
        rw [h2, one_mul] at h3
        exact absurd hlt (not_lt.2 h3)
      exact ⟨⟨fun hm => absurd hm hnot, fun hb => absurd h.1 hb⟩, fun hm => absurd hm hnot⟩
    · have hv : V.1.valuation z⁻¹ = V.1.valuation t ^ (B V) := by
        rw [map_inv₀, h.2, zpow_neg, inv_inv]
      have hmem : V ∈ s := by
        rw [hs V, hv]
        have := (valuation_uniformizer_zpow_le_iff₃ V ht (B V) 1).2 (by omega)
        rw [zpow_one] at this
        exact lt_of_le_of_lt this ht.1
      refine ⟨⟨fun _ => h.1.ne', fun _ => hmem⟩, fun _ => ?_⟩
      have h2 := (ho V hmem).2 t ht
      rw [hv, ← zpow_natCast] at h2
      exact (zpow_right_strictAnti₀ h0 ht.1).injective h2
  have hsupp : B.support = s := by
    ext V
    rw [Finsupp.mem_support_iff]
    exact (key V).1.symm
  unfold HDiv.deg
  rw [Finsupp.sum, hsupp, ← hsum]
  push_cast
  refine Finset.sum_congr rfl fun V hV => ?_
  rw [(key V).2 hV]

theorem poleDegreeLeFieldDegree_of_zeroDivisorDegree (hZ : ZeroDivisorDegreeEqFinrank) : PoleDegreeLeFieldDegree :=
  fun _ _ _ _ _ _ hF _ hz _ hB => (deg_poleDivisor_eq_finrank₂ hZ hF hz hB).le

theorem fieldDegreeLePoleDegree_of_zeroDivisorDegree (hZ : ZeroDivisorDegreeEqFinrank) : FieldDegreeLePoleDegree :=
  fun _ _ _ _ _ _ hF _ hz _ hB => (deg_poleDivisor_eq_finrank₂ hZ hF hz hB).ge

end V
end PadicSections
