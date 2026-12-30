import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Polynomial IntermediateField

section
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem aeval_eq_leadingCoeff_mul_prod_roots [IsAlgClosed k] (t : E) (P : k[X]) :
    aeval t P = algebraMap k E P.leadingCoeff * (P.roots.map fun r => t - algebraMap k E r).prod := by
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))]
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map]
  congr 2
  exact Multiset.map_congr rfl fun r _ => by simp

theorem valuationSubring_eq_one_iff_mem_inv_mem (A : ValuationSubring E) {x : E} (hx : x ≠ 0) :
    A.valuation x = 1 ↔ x ∈ A ∧ x⁻¹ ∈ A := by
  rw [← A.valuation_le_one_iff, ← A.valuation_le_one_iff, map_inv₀]
  have h0 : A.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h
    rw [h, inv_one]
    exact ⟨le_rfl, le_rfl⟩
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

theorem valuation_algebraMap_eq_one_of_integral_constants (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (V : ValuationSubring E) {c : k} (hc : c ≠ 0) : V.valuation (algebraMap k E c) = 1 := by
  have hc' : algebraMap k E c ≠ 0 := (_root_.map_ne_zero _).mpr hc
  rw [valuationSubring_eq_one_iff_mem_inv_mem V hc', ← map_inv₀]
  exact ⟨hk V c, hk V c⁻¹⟩

end

section
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_valuation_sub_const_lt_one₂ [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (hgen : ∀ z : E, z ∈ k⟮t⟯) (V : ValuationSubring E) (hV : V ≠ ⊤) (htV : t ∈ V) :
    ∃ c : k, V.valuation (t - algebraMap k E c) < 1 := by
  by_contra hno
  push Not at hno
  have hu : ∀ c : k, V.valuation (t - algebraMap k E c) = 1 := fun c =>
    le_antisymm ((V.valuation_le_one_iff _).mpr (V.sub_mem htV (hk V c))) (hno c)
  have hP : ∀ P : k[X], P ≠ 0 → V.valuation (aeval t P) = 1 := by
    intro P hP
    rw [aeval_eq_leadingCoeff_mul_prod_roots, map_mul, valuation_algebraMap_eq_one_of_integral_constants hk V (leadingCoeff_ne_zero.mpr hP), one_mul,
      map_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp hx
    exact hu r
  apply hV
  ext z
  simp only [ValuationSubring.mem_top, iff_true]
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k z).mp (hgen z)
  rw [← V.valuation_le_one_iff]
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  rw [map_div₀, hP P hP0, hP Q hQ0, div_one]

theorem prod_valuation_sub_eq_pow_count (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (V : ValuationSubring E) (c : k) (h : V.valuation (t - algebraMap k E c) < 1)
    (s : Multiset k) :
    (s.map fun r => V.valuation (t - algebraMap k E r)).prod =
      V.valuation (t - algebraMap k E c) ^ (s.count c) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.count_cons]
    by_cases hac : c = a
    · subst hac
      simp [pow_succ, mul_comm]
    · rw [if_neg hac, add_zero]
      have he : t - algebraMap k E a = algebraMap k E (c - a) + (t - algebraMap k E c) := by
        rw [map_sub]; ring
      have hca : c - a ≠ 0 := sub_ne_zero.mpr hac
      rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [valuation_algebraMap_eq_one_of_integral_constants hk V hca]; exact h),
        valuation_algebraMap_eq_one_of_integral_constants hk V hca, one_mul]

theorem valuation_aeval_eq_pow_count_roots [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (V : ValuationSubring E) (c : k) (h : V.valuation (t - algebraMap k E c) < 1)
    (P : k[X]) (hP : P ≠ 0) :
    V.valuation (aeval t P) = V.valuation (t - algebraMap k E c) ^ (P.roots.count c) := by
  rw [aeval_eq_leadingCoeff_mul_prod_roots, map_mul, valuation_algebraMap_eq_one_of_integral_constants hk V (leadingCoeff_ne_zero.mpr hP), one_mul,
    map_multiset_prod, Multiset.map_map]
  exact prod_valuation_sub_eq_pow_count hk t V c h P.roots

theorem valuationSubring_le_of_sub_const_lt_one [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (hgen : ∀ z : E, z ∈ k⟮t⟯) (c : k) (ht : t ≠ algebraMap k E c)
    (V V' : ValuationSubring E) (h : V.valuation (t - algebraMap k E c) < 1)
    (h' : V'.valuation (t - algebraMap k E c) < 1) : V ≤ V' := by
  intro z hz
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_simple_iff k z).mp (hgen z)
  by_cases hP0 : P = 0
  · simp [hP0]
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  have htc : t - algebraMap k E c ≠ 0 := sub_ne_zero.mpr ht
  have ha : 0 < V.valuation (t - algebraMap k E c) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr htc)
  have ha' : 0 < V'.valuation (t - algebraMap k E c) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr htc)
  rw [← V.valuation_le_one_iff, map_div₀, valuation_aeval_eq_pow_count_roots hk t V c h P hP0,
    valuation_aeval_eq_pow_count_roots hk t V c h Q hQ0, div_le_one₀ (pow_pos ha _),
    pow_le_pow_iff_right_of_lt_one₀ ha h] at hz
  rw [← V'.valuation_le_one_iff, map_div₀, valuation_aeval_eq_pow_count_roots hk t V' c h' P hP0,
    valuation_aeval_eq_pow_count_roots hk t V' c h' Q hQ0, div_le_one₀ (pow_pos ha' _),
    pow_le_pow_iff_right_of_lt_one₀ ha' h']
  exact hz

end

section
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem valuation_sub_const_eq_one_of_ne (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (V : ValuationSubring E) {c d : k} (hcd : c ≠ d) (h : V.valuation (t - algebraMap k E c) < 1) :
    V.valuation (t - algebraMap k E d) = 1 := by
  have he : t - algebraMap k E d = algebraMap k E (c - d) + (t - algebraMap k E c) := by
    rw [map_sub]; ring
  have hca : c - d ≠ 0 := sub_ne_zero.mpr hcd
  rw [he, Valuation.map_add_eq_of_lt_left _ (by rw [valuation_algebraMap_eq_one_of_integral_constants hk V hca]; exact h),
    valuation_algebraMap_eq_one_of_integral_constants hk V hca]

theorem forall_mem_adjoin_simple_of_mem {x h : E} (hgen : ∀ z : E, z ∈ k⟮x⟯) (hx : x ∈ k⟮h⟯) :
    ∀ z : E, z ∈ k⟮h⟯ := fun z => (adjoin_simple_le_iff.mpr hx) (hgen z)

theorem forall_mem_adjoin_simple_inv {h : E} (hg : ∀ z : E, z ∈ k⟮h⟯) : ∀ z : E, z ∈ k⟮h⁻¹⟯ :=
  forall_mem_adjoin_simple_of_mem hg (by simpa using inv_mem (mem_adjoin_simple_self k h⁻¹))

theorem inv_nonconstant {h : E} (hc : ∀ c : k, h ≠ algebraMap k E c) :
    ∀ c : k, h⁻¹ ≠ algebraMap k E c := by
  intro c e
  by_cases hc0 : c = 0
  · rw [hc0, map_zero, inv_eq_zero] at e
    exact hc 0 (by rw [e, map_zero])
  · apply hc c⁻¹
    rw [map_inv₀, ← e, inv_inv]

theorem valuationSubring_eq_of_sub_const_lt_one [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (t : E) (hgen : ∀ z : E, z ∈ k⟮t⟯) (c : k) (ht : t ≠ algebraMap k E c)
    (V V' : ValuationSubring E) (h : V.valuation (t - algebraMap k E c) < 1)
    (h' : V'.valuation (t - algebraMap k E c) < 1) : V = V' :=
  le_antisymm (valuationSubring_le_of_sub_const_lt_one hk t hgen c ht V V' h h') (valuationSubring_le_of_sub_const_lt_one hk t hgen c ht V' V h' h)

theorem exists_separating_coordinate_function [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (h : E) (hg : ∀ z : E, z ∈ k⟮h⟯) (hc : ∀ c : k, h ≠ algebraMap k E c)
    (V1 V2 : ValuationSubring E) (h1 : V1.valuation h < 1) (h2 : V2.valuation h⁻¹ < 1) :
    (∀ V : ValuationSubring E, V ≠ V1 → V ≠ V2 → V.valuation h = 1) ∧
      ∀ (V V' : ValuationSubring E) (c : k), V.valuation (h - algebraMap k E c) < 1 →
        V'.valuation (h - algebraMap k E c) < 1 → V = V' := by
  refine ⟨fun V hV1 hV2 => ?_, fun V V' c => valuationSubring_eq_of_sub_const_lt_one hk h hg c (hc c) V V'⟩
  rcases lt_trichotomy (V.valuation h) 1 with hl | he | hgt
  · exact absurd (valuationSubring_eq_of_sub_const_lt_one hk h hg 0 (hc 0) V V1 (by simpa using hl) (by simpa using h1)) hV1
  · exact he
  · have hi : V.valuation h⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
    exact absurd (valuationSubring_eq_of_sub_const_lt_one hk h⁻¹ (forall_mem_adjoin_simple_inv hg) 0 (inv_nonconstant hc 0) V V2
      (by simpa using hi) (by simpa using h2)) hV2

theorem valuation_inv_sub_const_lt_one_of_notMem (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (V : ValuationSubring E) {x : E} (hx : x ∉ V) (a : k) :
    V.valuation (x - algebraMap k E a)⁻¹ < 1 := by
  have h1 : 1 < V.valuation x := by
    rw [← V.valuation_le_one_iff] at hx; exact lt_of_not_ge hx
  have ha : V.valuation (algebraMap k E a) < V.valuation x :=
    lt_of_le_of_lt ((V.valuation_le_one_iff _).mpr (hk V a)) h1
  rw [map_inv₀, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_right _ ha]
  exact inv_lt_one_of_one_lt₀ h1

end

section
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_generator_zero_pole_at_two_points [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (x : E) (hgen : ∀ z : E, z ∈ k⟮x⟯) (hx : ∀ c : k, x ≠ algebraMap k E c)
    (V1 V2 : ValuationSubring E) (h1 : V1 ≠ ⊤) (h2 : V2 ≠ ⊤) (hne : V1 ≠ V2) (hx1 : x ∈ V1) :
    ∃ h : E, (∀ z : E, z ∈ k⟮h⟯) ∧ (∀ c : k, h ≠ algebraMap k E c) ∧ V1.valuation h < 1 ∧
      V2.valuation h⁻¹ < 1 := by
  obtain ⟨a, ha⟩ := exists_valuation_sub_const_lt_one₂ hk x hgen V1 h1 hx1
  have xa0 : x - algebraMap k E a ≠ 0 := sub_ne_zero.mpr (hx a)
  by_cases hx2 : x ∈ V2
  · obtain ⟨b, hb⟩ := exists_valuation_sub_const_lt_one₂ hk x hgen V2 h2 hx2
    have hab : a ≠ b := by
      rintro rfl
      exact hne (valuationSubring_eq_of_sub_const_lt_one hk x hgen a (hx a) V1 V2 ha hb)
    have xb0 : x - algebraMap k E b ≠ 0 := sub_ne_zero.mpr (hx b)
    have hAB : algebraMap k E a ≠ algebraMap k E b := fun e => hab ((algebraMap k E).injective e)
    refine ⟨(x - algebraMap k E a) / (x - algebraMap k E b), ?_, ?_, ?_, ?_⟩
    · apply forall_mem_adjoin_simple_of_mem hgen
      have hh1 : (x - algebraMap k E a) / (x - algebraMap k E b) - 1 ≠ 0 := by
        rw [div_sub_one xb0]
        exact div_ne_zero (by intro e; apply hAB; linear_combination -e) xb0
      have e : x = ((x - algebraMap k E a) / (x - algebraMap k E b) * algebraMap k E b - algebraMap k E a) /
          ((x - algebraMap k E a) / (x - algebraMap k E b) - 1) := by
        rw [eq_div_iff hh1]
        field_simp
        ring
      have hm := mem_adjoin_simple_self k ((x - algebraMap k E a) / (x - algebraMap k E b))
      exact (congrArg (fun y => y ∈ k⟮(x - algebraMap k E a) / (x - algebraMap k E b)⟯) e).mpr
        (div_mem (sub_mem (mul_mem hm (IntermediateField.algebraMap_mem _ b))
          (IntermediateField.algebraMap_mem _ a)) (sub_mem hm (one_mem _)))
    · intro c hc
      rw [div_eq_iff xb0] at hc
      by_cases hc1 : c = 1
      · apply hAB
        rw [hc1, map_one, one_mul] at hc
        linear_combination -hc
      · have hc1' : (1 : E) - algebraMap k E c ≠ 0 := by
          rw [← map_one (algebraMap k E), ← map_sub]
          exact (_root_.map_ne_zero _).mpr (sub_ne_zero.mpr (Ne.symm hc1))
        apply hx ((a - c * b) / (1 - c))
        rw [map_div₀, map_sub, map_mul, map_sub, map_one, eq_div_iff hc1']
        linear_combination hc
    · rw [map_div₀, valuation_sub_const_eq_one_of_ne hk x V1 hab ha, div_one]
      exact ha
    · rw [inv_div, map_div₀, valuation_sub_const_eq_one_of_ne hk x V2 (Ne.symm hab) hb, div_one]
      exact hb
  · refine ⟨x - algebraMap k E a, ?_, ?_, ha, valuation_inv_sub_const_lt_one_of_notMem hk V2 hx2 a⟩
    · apply forall_mem_adjoin_simple_of_mem hgen
      have e : x = (x - algebraMap k E a) + algebraMap k E a := by ring
      exact (congrArg (fun y => y ∈ k⟮x - algebraMap k E a⟯) e).mpr
        (add_mem (mem_adjoin_simple_self k _) (IntermediateField.algebraMap_mem _ a))
    · intro c hc
      apply hx (a + c)
      rw [map_add]
      linear_combination hc

end

section
open scoped Classical
variable {k E : Type} [Field k] [Field E] [Algebra k E]

theorem exists_coordinate_separating_valuationSubrings [IsAlgClosed k] (hk : ∀ (V : ValuationSubring E) (c : k), algebraMap k E c ∈ V)
    (x : E) (hgen : ∀ z : E, z ∈ k⟮x⟯) (hx : ∀ c : k, x ≠ algebraMap k E c)
    (V1 V2 : ValuationSubring E) (h1 : V1 ≠ ⊤) (h2 : V2 ≠ ⊤) (hne : V1 ≠ V2) :
    ∃ h : E, (∀ c : k, h ≠ algebraMap k E c) ∧
      (∀ V : ValuationSubring E, V ≠ V1 → V ≠ V2 → V.valuation h = 1) ∧
      ∀ (V V' : ValuationSubring E) (c : k), V.valuation (h - algebraMap k E c) < 1 →
        V'.valuation (h - algebraMap k E c) < 1 → V = V' := by
  have hpre : ∃ h : E, (∀ z : E, z ∈ k⟮h⟯) ∧ (∀ c : k, h ≠ algebraMap k E c) ∧
      V1.valuation h < 1 ∧ V2.valuation h⁻¹ < 1 := by
    by_cases hx1 : x ∈ V1
    · exact exists_generator_zero_pole_at_two_points hk x hgen hx V1 V2 h1 h2 hne hx1
    by_cases hx2 : x ∈ V2
    · obtain ⟨h, hg, hc, hv2, hv1⟩ := exists_generator_zero_pole_at_two_points hk x hgen hx V2 V1 h2 h1 (Ne.symm hne) hx2
      exact ⟨h⁻¹, forall_mem_adjoin_simple_inv hg, inv_nonconstant hc, hv1, by rw [inv_inv]; exact hv2⟩
    · exfalso
      have a1 := valuation_inv_sub_const_lt_one_of_notMem hk V1 hx1 0
      have a2 := valuation_inv_sub_const_lt_one_of_notMem hk V2 hx2 0
      simp only [map_zero, sub_zero] at a1 a2
      exact hne (valuationSubring_eq_of_sub_const_lt_one hk x⁻¹ (forall_mem_adjoin_simple_inv hgen) 0 (inv_nonconstant hx 0) V1 V2
        (by simpa using a1) (by simpa using a2))
  obtain ⟨h, hg, hc, hv1, hv2⟩ := hpre
  exact ⟨h, hc, exists_separating_coordinate_function hk h hg hc V1 V2 hv1 hv2⟩

end

end G
end PadicSections
