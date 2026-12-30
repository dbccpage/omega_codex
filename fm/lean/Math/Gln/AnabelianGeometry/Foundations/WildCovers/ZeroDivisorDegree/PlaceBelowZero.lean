import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.Restriction
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RationalUniformizer
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RestrictedPlace

namespace PadicSections
namespace Y
open PadicSections.B Polynomial

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {x : F}
  [Algebra.IsIntegral (IntermediateField.adjoin K ({x} : Set F)) F]

theorem restrictPlace_eq_iff_zero (hx0 : x ≠ 0) (Q0 : HPlace K F) (hQ0 : Q0.1.valuation x < 1) (Q : HPlace K F) :
    PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q =
      PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0 ↔
      Q.1.valuation x < 1 := by
  set L := IntermediateField.adjoin K ({x} : Set F)
  constructor
  · intro h
    have hm : ∀ a : L, (a : F) ∈ Q.1 ↔ (a : F) ∈ Q0.1 := fun a => by
      have h1 := PadicSections.H.LNormA_mem_res (F' := L) Q a
      have h2 := PadicSections.H.LNormA_mem_res (F' := L) Q0 a
      rw [h] at h1
      exact h1.symm.trans h2
    have hxL : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
    have hxiL : x⁻¹ ∈ L := inv_mem hxL
    have h1 : x ∈ Q.1 := (hm ⟨x, hxL⟩).2 ((Q0.1.valuation_le_one_iff x).1 hQ0.le)
    have h2 : x⁻¹ ∉ Q.1 := fun hi => by
      have hi0 := (Q0.1.valuation_le_one_iff _).2 ((hm ⟨x⁻¹, hxiL⟩).1 hi)
      rw [map_inv₀] at hi0
      have hv0 : Q0.1.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx0
      exact absurd (((inv_le_one₀ (zero_lt_iff.2 hv0)).1 hi0).trans_lt hQ0) (lt_irrefl _)
    have a1 := (Q.1.valuation_le_one_iff x).2 h1
    refine lt_of_le_of_ne a1 fun he => h2 ((Q.1.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀, he, inv_one]
  · intro hQ
    refine PadicSections.H.LNormA_res_eq _ _ fun a => ?_
    rw [PadicSections.H.LNormA_mem_res]
    exact ⟨fun h => PadicSections.O.mem_place_of_mem_adjoin_of_zeros hx0 Q0 Q hQ0 hQ a.2 h,
      fun h => PadicSections.O.mem_place_of_mem_adjoin_of_zeros hx0 Q Q0 hQ hQ0 a.2 h⟩

theorem isUnif_restrictPlace_generator (hx0 : x ≠ 0) (Q0 : HPlace K F) (hQ0 : Q0.1.valuation x < 1) :
    IsUnif (PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0)
      ⟨x, IntermediateField.mem_adjoin_simple_self K x⟩ := by
  set L := IntermediateField.adjoin K ({x} : Set F)
  have e := valuation_isEquiv_comap_of_eq_comap (PadicSections.H.LNormA_res (F' := L) Q0).1 Q0.1 rfl
  refine ⟨(Valuation.isEquiv_iff_val_lt_one.1 e).2 hQ0, fun a ha => ?_⟩
  have ha' : Q0.1.valuation (a : F) < 1 := (Valuation.isEquiv_iff_val_lt_one.1 e).1 ha
  exact (e _ _).2 (ratFunc_valuation_le_at_zero hx0 a.2 Q0 hQ0 ha')

theorem restrictPlace_exists_const_residue (hx0 : x ≠ 0) (Q0 : HPlace K F) (hQ0 : Q0.1.valuation x < 1)
    (a : IntermediateField.adjoin K ({x} : Set F))
    (ha : a ∈ (PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0).1) :
    ∃ c : K, (PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0).1.valuation
      (a - algebraMap K _ c) < 1 := by
  have e := valuation_isEquiv_comap_of_eq_comap (PadicSections.H.LNormA_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0).1 Q0.1 rfl
  have ha' : Q0.1.valuation (a : F) ≤ 1 :=
    (Q0.1.valuation_le_one_iff _).2 ((PadicSections.H.LNormA_mem_res (F' := IntermediateField.adjoin K ({x} : Set F)) Q0 a).1 ha)
  obtain ⟨c, hc⟩ := ratFunc_exists_const_residue_at_zero hx0 a.2 Q0 hQ0 ha'
  refine ⟨c, (Valuation.isEquiv_iff_val_lt_one.1 e).2 ?_⟩
  rw [Valuation.comap_apply, map_sub, ← IsScalarTower.algebraMap_apply]
  exact hc

end
end Y
end PadicSections
