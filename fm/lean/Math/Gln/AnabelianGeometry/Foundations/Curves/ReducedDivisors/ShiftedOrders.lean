import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.LaurentOrder
import Gln.AnabelianGeometry.Foundations.Curves.ReducedDivisors.SimplePoles

namespace PadicSections
namespace G

open B V

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem inL_iff_neg_le_divisor (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {f : F} {H D : HDiv k F}
    (hH : IsDivOf k F f H) : InL D f ↔ ∀ V, -D V ≤ H V := by
  constructor
  · intro h V
    obtain ⟨t, ht⟩ := hunif V
    have := h V t ht
    rw [hH V t ht] at this
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).1 this
  · intro h V t ht
    rw [hH V t ht]
    exact (zpow_le_zpow_iff_of_ne_zero_of_lt_one (Voc_unif_ne_zero V ht) ht.1).2 (h V)

theorem place_valuation_algebraMap_eq_one₁₃ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : V.1.ValueGroup) = _ := h3.symm
    _ ≤ V.1.valuation (algebraMap k F c) * 1 := mul_le_mul' le_rfl h2
    _ = _ := mul_one _

theorem subsingleton_valuation_sub_const_lt_one (V : HPlace k F) (h : F) :
    {c : k | V.1.valuation (h - algebraMap k F c) < 1}.Subsingleton := by
  intro c hc c' hc'
  by_contra hne
  have e : algebraMap k F (c' - c) = (h - algebraMap k F c) - (h - algebraMap k F c') := by
    rw [map_sub]; ring
  have h1 : V.1.valuation (algebraMap k F (c' - c)) < 1 := by
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hc')
  rw [place_valuation_algebraMap_eq_one₁₃ V (sub_ne_zero.2 (Ne.symm hne))] at h1
  exact lt_irrefl _ h1

theorem laurent_coeff_sub_algebraMap {φ : F →ₐ[k] LaurentSeries k}
    (h : F) (c : k) {m : ℤ} (hm : m ≠ 0) :
    (φ (h - algebraMap k F c)).coeff m = (φ h).coeff m := by
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub]
  simp [HahnSeries.algebraMap_apply', hm]

theorem divisor_sub_const_of_neg_and_nonneg {V : HPlace k F} {t : F} {φ : F →ₐ[k] LaurentSeries k} (hE : IsLaurentExpansionAt V t φ)
    {h : F} {H R : HDiv k F} (hH : IsDivOf k F h H) (c : k)
    (hR : IsDivOf k F (h - algebraMap k F c) R) :
    (H V < 0 → R V = H V) ∧ (0 ≤ H V → 0 ≤ R V) := by
  constructor
  · intro hn
    obtain ⟨h1, h2⟩ := (divisor_apply_eq_iff_coeff hE hH (H V)).1 rfl
    refine (divisor_apply_eq_iff_coeff hE hR (H V)).2 ⟨fun m hm => ?_, ?_⟩
    · rw [laurent_coeff_sub_algebraMap h c (by omega)]; exact h1 m hm
    · rw [laurent_coeff_sub_algebraMap h c (by omega)]; exact h2
  · intro hn
    have h1 := (le_divisor_iff_coeff_eq_zero hE hH 0).1 hn
    exact (le_divisor_iff_coeff_eq_zero hE hR 0).2 fun m hm => by
      rw [laurent_coeff_sub_algebraMap h c (by omega)]; exact h1 m hm

theorem divisor_eq_neg_one_on_and_nonneg_off [IsAlgClosed k] (hunif : ∀ V : HPlace k F, ∃ t : F, IsUnif V t) {h : F} {H : HDiv k F}
    (hH : IsDivOf k F h H) {S : Finset (HPlace k F)} (hin : InL (ReducedDivisorOfSupport S) h)
    (hout : ∀ P ∈ S, ¬ InL (ReducedDivisorOfSupport S - Finsupp.single P 1) h) :
    (∀ P ∈ S, H P = -1) ∧ ∀ V, V ∉ S → 0 ≤ H V := by
  classical
  have a := (inL_iff_neg_le_divisor hunif hH).1 hin
  have eE := reducedDivisorOfSupport_apply S
  refine ⟨fun P hP => ?_, fun V hV => ?_⟩
  · have b := hout P hP
    rw [inL_iff_neg_le_divisor hunif hH] at b
    push Not at b
    obtain ⟨V, hV⟩ := b
    have aV := a V
    have aP := a P
    rw [Finsupp.sub_apply, Finsupp.single_apply] at hV
    by_cases e : P = V
    · subst e
      rw [if_pos rfl] at hV
      rw [eE, if_pos hP] at hV aV
      omega
    · rw [if_neg e] at hV
      omega
  · have := a V
    rw [eE, if_neg hV] at this
    omega

end G
end PadicSections
