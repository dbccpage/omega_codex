import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantPoints.SpanFractions
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.Defs

noncomputable section
namespace PadicSections
namespace G
open PadicSections.B PadicSections.V

def FunFieldPlaceOverUnique : Prop :=
  ∀ (k L A F : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] [Field F] [Algebra A F] [Algebra L F], IsBaseChangeFunctionField k L A F →
    IsFunField A F → ∀ (V : HPlace k L) (P Q : HPlace A F), P.1.comap (algebraMap L F) = V.1 →
      Q.1.comap (algebraMap L F) = V.1 → P = Q

section
variable {k L A F : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra k A] [Field F]
  [Algebra A F] [Algebra L F]

theorem exists_eq_div_of_span_place [IsAlgClosed k] (hLf : IsFunField k L) (V : HPlace k L) {t : L}
    (ht : IsUnif V t) (hgen : IntermediateField.adjoin A (Set.range (algebraMap L F)) = ⊤)
    (x : F) : ∃ r s : F, r ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) ∧
      s ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)) ∧ s ≠ 0 ∧ x = r / s := by
  have ht0 : algebraMap L F t ≠ 0 := by
    rw [map_ne_zero]; intro h; apply Voc_unif_ne_zero V ht; rw [h, map_zero]
  have hx : x ∈ IntermediateField.adjoin A (Set.range (algebraMap L F)) := by
    rw [hgen]; exact IntermediateField.mem_top
  obtain ⟨r0, hr0, s0, hs0, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx
  by_cases hs : s0 = 0
  · refine ⟨0, 1, Submodule.zero_mem _, Submodule.subset_span ⟨1, V.1.one_mem, map_one _⟩,
      one_ne_zero, by rw [hs, div_zero, zero_div]⟩
  obtain ⟨Nr, hNr⟩ := exists_pow_mul_mem_span_place hLf V ht hr0
  obtain ⟨Ns, hNs⟩ := exists_pow_mul_mem_span_place hLf V ht hs0
  refine ⟨algebraMap L F t ^ (Nr + Ns) * r0, algebraMap L F t ^ (Nr + Ns) * s0, ?_, ?_,
    mul_ne_zero (pow_ne_zero _ ht0) hs, (mul_div_mul_left _ _ (pow_ne_zero _ ht0)).symm⟩
  · rw [show algebraMap L F t ^ (Nr + Ns) * r0 =
      algebraMap L F t ^ Ns * (algebraMap L F t ^ Nr * r0) by ring]
    exact pow_mul_mem_span_image_valuationRing V ht Ns hNr
  · rw [show algebraMap L F t ^ (Nr + Ns) * s0 =
      algebraMap L F t ^ Nr * (algebraMap L F t ^ Ns * s0) by ring]
    exact pow_mul_mem_span_image_valuationRing V ht Nr hNs

theorem mem_place_iff_le_of_factorisation (V : HPlace k L) {t : L} (ht : IsUnif V t) (P : HPlace A F)
    (hPV : P.1.comap (algebraMap L F) = V.1) {n m : ℕ} {c c' : A} {u' w' : F}
    (hu' : u' ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L)))
    (hw' : w' ∈ Submodule.span A ((algebraMap L F) '' (V.1 : Set L))) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (x : F) (hx : x * (algebraMap L F t ^ m * (algebraMap A F c' + algebraMap L F t * w')) =
      algebraMap L F t ^ n * (algebraMap A F c + algebraMap L F t * u')) :
    x ∈ P.1 ↔ m ≤ n := by
  have ht0 : algebraMap L F t ≠ 0 := by
    rw [map_ne_zero]; intro h; apply Voc_unif_ne_zero V ht; rw [h, map_zero]
  have ha0 : P.1.valuation (algebraMap L F t) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]; exact ht0
  have ha1 := valuation_algebraMap_unif_lt_one V P hPV ht
  have h := congrArg P.1.valuation hx
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, valuation_const_add_unif_mul_eq_one V P hPV ht hc hu',
    valuation_const_add_unif_mul_eq_one V P hPV ht hc' hw', mul_one, mul_one] at h
  constructor
  · intro hxP
    have hv := (P.1.valuation_le_one_iff x).2 hxP
    have : P.1.valuation (algebraMap L F t) ^ n ≤ P.1.valuation (algebraMap L F t) ^ m := by
      rw [← h]; exact mul_le_of_le_one_left' hv
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ha0) ha1).1 this
  · intro hmn
    have h2 := (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ha0) ha1).2 hmn
    rw [← P.1.valuation_le_one_iff]
    have : P.1.valuation x * P.1.valuation (algebraMap L F t) ^ m ≤
        1 * P.1.valuation (algebraMap L F t) ^ m := by
      rw [one_mul, h]; exact h2
    exact le_of_mul_le_mul_right this (pow_pos (zero_lt_iff.2 ha0) m)

end

theorem funField_place_over_unique : FunFieldPlaceOverUnique := by
  intro k L A F _ _ _ _ _ _ _ _ _ _ hb hF V P Q hP hQ
  obtain ⟨hkc0, hLf, hAc, -, hkc, -, hgen⟩ := hb
  have : IsAlgClosed k := hkc0
  have : IsAlgClosed A := hAc
  obtain ⟨-, hU, -, -, -, hdeg, -⟩ := CBaseT_base k L hLf
  obtain ⟨t, ht⟩ := hU V
  have hV := hdeg V
  apply Subtype.ext
  ext x
  obtain ⟨r, s, hr, hs, hs0, rfl⟩ := exists_eq_div_of_span_place hLf V ht hgen x
  by_cases hr0 : r = 0
  · rw [hr0, zero_div]; exact ⟨fun _ => Q.1.zero_mem, fun _ => P.1.zero_mem⟩
  obtain ⟨n, c, u', hu', hc, er⟩ := hasUniformizerFactorisation_of_mem_span hkc V hV ht P hP hF hr hr0
  obtain ⟨m, c', w', hw', hc', es⟩ := hasUniformizerFactorisation_of_mem_span hkc V hV ht P hP hF hs hs0
  have hx : r / s * (algebraMap L F t ^ m * (algebraMap A F c' + algebraMap L F t * w')) =
      algebraMap L F t ^ n * (algebraMap A F c + algebraMap L F t * u') := by
    rw [← es, ← er]; exact div_mul_cancel₀ r hs0
  rw [mem_place_iff_le_of_factorisation V ht P hP hu' hw' hc hc' _ hx, mem_place_iff_le_of_factorisation V ht Q hQ hu' hw' hc hc' _ hx]

end G
end PadicSections
