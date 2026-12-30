import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NormJacobian.PlacesOverPoint
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.RestrictedPlace

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.H Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem sub_algebraMap_mem_adjoin (t : F) (a : k) :
    t - algebraMap k F a ∈ IntermediateField.adjoin k ({t} : Set F) :=
  sub_mem (IntermediateField.mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ a)

theorem restrict_place_eq_of_valuation_sub_lt_one {t : F} [Algebra.IsIntegral (IntermediateField.adjoin k ({t} : Set F)) F]
    (ht : Transcendental k t) {a : k} (Q Q' : HPlace k F)
    (hQ : Q.1.valuation (t - algebraMap k F a) < 1) (hQ' : Q'.1.valuation (t - algebraMap k F a) < 1) :
    LNormA_res (F' := IntermediateField.adjoin k ({t} : Set F)) Q =
      LNormA_res (F' := IntermediateField.adjoin k ({t} : Set F)) Q' := by
  apply LNormA_res_eq
  intro y
  rw [LNormA_mem_res]
  change (y : F) ∈ Q'.1 ↔ (y : F) ∈ Q.1
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (y : F)).1 y.2
  rw [hrs]
  by_cases hs : s = 0
  · subst hs; simp
  rw [aeval_div_mem_iff_rootMultiplicity_le Q' ht hQ' r s hs, aeval_div_mem_iff_rootMultiplicity_le Q ht hQ r s hs]

theorem valuation_sub_lt_one_of_restrict_place_eq {t : F} [Algebra.IsIntegral (IntermediateField.adjoin k ({t} : Set F)) F]
    (ht : Transcendental k t) {a : k} (Q Q' : HPlace k F)
    (hQ' : Q'.1.valuation (t - algebraMap k F a) < 1)
    (h : LNormA_res (F' := IntermediateField.adjoin k ({t} : Set F)) Q =
      LNormA_res (F' := IntermediateField.adjoin k ({t} : Set F)) Q') :
    Q.1.valuation (t - algebraMap k F a) < 1 := by
  set L := IntermediateField.adjoin k ({t} : Set F)
  set X' : L := ⟨t - algebraMap k F a, sub_algebraMap_mem_adjoin t a⟩
  have hX0 : t - algebraMap k F a ≠ 0 := by
    intro h0; exact (ne_of_gt (valuation_sub_algebraMap_pos Q ht (a := a))) (by rw [h0, map_zero])
  have hm : algebraMap L F X'⁻¹ ∈ Q.1 ↔ algebraMap L F X'⁻¹ ∈ Q'.1 := by
    rw [← LNormA_mem_res (F' := L) Q, ← LNormA_mem_res (F' := L) Q', h]
  have e : algebraMap L F X'⁻¹ = (t - algebraMap k F a)⁻¹ := by
    rw [map_inv₀]; rfl
  rw [e] at hm
  have hn' : (t - algebraMap k F a)⁻¹ ∉ Q'.1 := by
    rw [← Q'.1.valuation_le_one_iff, map_inv₀, inv_le_one₀ (valuation_sub_algebraMap_pos Q' ht)]
    exact not_le.2 hQ'
  have hn : (t - algebraMap k F a)⁻¹ ∉ Q.1 := fun h' => hn' (hm.1 h')
  rw [← Q.1.valuation_le_one_iff, map_inv₀, inv_le_one₀ (valuation_sub_algebraMap_pos Q ht), not_le] at hn
  exact hn

theorem isUnif_restrict_place_sub_algebraMap {t : F} [Algebra.IsIntegral (IntermediateField.adjoin k ({t} : Set F)) F]
    (ht : Transcendental k t) {a : k} (Q : HPlace k F)
    (hQ : Q.1.valuation (t - algebraMap k F a) < 1) :
    IsUnif (LNormA_res (F' := IntermediateField.adjoin k ({t} : Set F)) Q)
      ⟨t - algebraMap k F a, sub_algebraMap_mem_adjoin t a⟩ := by
  set L := IntermediateField.adjoin k ({t} : Set F)
  have e := PadicSections.Y.valuation_isEquiv_comap_of_eq_comap (LNormA_res (F' := L) Q).1 Q.1 rfl
  refine ⟨(Valuation.isEquiv_iff_val_lt_one.1 e).2 hQ, fun y hy => ?_⟩
  have hy' : Q.1.valuation (y : F) < 1 := (Valuation.isEquiv_iff_val_lt_one.1 e).1 hy
  exact (e _ _).2 (valuation_le_valuation_sub_of_mem_adjoin Q ht hQ (y : F) y.2 hy')

end G
end PadicSections
