import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.DivisorClasses.DegreeZeroClasses
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.RationalValues
import Gln.AnabelianGeometry.Foundations.WildCovers.BasePoints.FiniteOverRationalField

universe u

namespace PadicSections
namespace Y

theorem exponent_eq_of_zpow_mul_pow_eq {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {x h : Γ}
    (hx0 : 0 < x) (hx1 : x < 1) (hh0 : 0 < h) (hs : ∀ N : ℕ, h < x ^ N)
    {n m : ℤ} {a b : ℕ} (e : x ^ n * h ^ a = x ^ m * h ^ b) : a = b := by
  have hx0' : x ≠ 0 := hx0.ne'
  have hh0' : h ≠ 0 := hh0.ne'
  have hh1 : h < 1 := by simpa using hs 0
  have key : ∀ {n m : ℤ} {a b : ℕ}, x ^ n * h ^ a = x ^ m * h ^ b → ¬ a < b := by
    intro n m a b e hab
    obtain ⟨d, rfl⟩ : ∃ d, b = a + (d + 1) := ⟨b - a - 1, by omega⟩
    rw [pow_add] at e
    have e' : x ^ n * h ^ a = (x ^ m * h ^ (d + 1)) * h ^ a := by
      rw [e, mul_comm (h ^ a), mul_assoc]
    have e2 : x ^ n = x ^ m * h ^ (d + 1) := mul_right_cancel₀ (pow_ne_zero _ hh0') e'
    have e3 : x ^ (n - m) = h ^ (d + 1) := by
      rw [zpow_sub₀ hx0', e2, mul_div_cancel_left₀ _ (zpow_ne_zero _ hx0')]
    have hle : h ^ (d + 1) ≤ h := by
      rw [pow_succ]; exact mul_le_of_le_one_left' (pow_le_one' hh1.le _)
    rcases Int.eq_nat_or_neg (n - m) with ⟨k, hk | hk⟩
    · rw [hk, zpow_natCast] at e3
      exact absurd (e3 ▸ hle) (not_le.2 (hs k))
    · rw [hk, zpow_neg, zpow_natCast] at e3
      have h1 : (1 : Γ) = x ^ k * h ^ (d + 1) := by
        rw [← e3, mul_inv_cancel₀ (pow_ne_zero _ hx0')]
      have h2 : x ^ k * h ^ (d + 1) ≤ h ^ (d + 1) := mul_le_of_le_one_left' (pow_le_one' hx1.le _)
      have h3 : h ^ (d + 1) < 1 := hle.trans_lt hh1
      exact absurd (h1 ▸ h2.trans_lt h3) (lt_irrefl _)
  rcases lt_trichotomy a b with hab | hab | hab
  · exact absurd hab (key e)
  · exact hab
  · exact absurd hab (key e.symm)

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem transcendental_of_valuation_lt_one₃ (hF : PadicSections.B.IsFunField k F) (V : PadicSections.B.HPlace k F) {x : F} (hx0 : x ≠ 0)
    (hx1 : V.1.valuation x < 1) : Transcendental k x := by
  intro halg
  obtain ⟨c, hc⟩ := hF.2.2 x halg
  have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by rw [← hc, map_zero])
  have := place_valuation_algebraMap_eq_one₂₇ V hc0
  rw [hc] at this
  exact (ne_of_lt hx1) this

theorem B_arch (hF : PadicSections.B.IsFunField k F) (V : PadicSections.B.HPlace k F) {x h : F} (hx0 : x ≠ 0)
    (hx1 : V.1.valuation x < 1) (hh0 : h ≠ 0) :
    ∃ N : ℕ, V.1.valuation x ^ N ≤ V.1.valuation h := by
  classical
  by_contra hcon
  push Not at hcon
  have htr := transcendental_of_valuation_lt_one₃ hF V hx0 hx1
  set K := IntermediateField.adjoin k ({x} : Set F)
  have : FiniteDimensional K F := Fin_fd hF htr
  have hv0 : 0 < V.1.valuation x := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hx0
  have hh0' : 0 < V.1.valuation h := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hh0
  let r : Fin (Module.finrank K F + 1) → F := fun i => h ^ (i : ℕ)
  have hli : LinearIndependent K r := by
    rw [linearIndependent_iff']
    intro s g hsum i0 hi0
    by_contra hg0
    set s' := s.filter (fun i => g i ≠ 0)
    have hsum' : ∑ i ∈ s', g i • r i = 0 := by
      rw [Finset.sum_filter_of_ne (fun i _ h => by intro hgi; exact h (by rw [hgi, zero_smul]))]
      exact hsum
    have hne : s'.Nonempty := ⟨i0, Finset.mem_filter.2 ⟨hi0, hg0⟩⟩
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s' (fun i => V.1.valuation (g i • r i)) hne
    have hval : ∀ i ∈ s', ∃ n : ℤ,
        V.1.valuation (g i • r i) = V.1.valuation x ^ n * V.1.valuation h ^ (i : ℕ) := by
      intro i hi
      have hgi : (g i : F) ≠ 0 := by
        intro h'; exact (Finset.mem_filter.1 hi).2 (by exact_mod_cast h')
      obtain ⟨n, hn⟩ := Val_adj V hx0 hx1 (g i).2 hgi
      exact ⟨n, by rw [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, hn, map_pow]⟩
    have hlt : ∀ i ∈ s' \ {j}, V.1.valuation (g i • r i) < V.1.valuation (g j • r j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      refine lt_of_le_of_ne (hjmax i hi.1) ?_
      intro heq
      obtain ⟨n, hn⟩ := hval i hi.1
      obtain ⟨m, hm⟩ := hval j hj
      rw [hn, hm] at heq
      exact hi.2 (Fin.ext (exponent_eq_of_zpow_mul_pow_eq hv0 hx1 hh0' hcon heq))
    have hv := Valuation.map_sum_eq_of_lt V.1.valuation hj hlt
    rw [hsum', map_zero] at hv
    obtain ⟨m, hm⟩ := hval j hj
    rw [hm] at hv
    exact (mul_ne_zero (zpow_ne_zero _ hv0.ne') (pow_ne_zero _ hh0'.ne')) hv.symm
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

theorem exists_valuation_eq_uniformizer_pow₂ (V : PadicSections.B.HPlace k F) {t : F} (ht : PadicSections.B.IsUnif V t) :
    ∀ (N : ℕ) (a : F), V.1.valuation t ^ N ≤ V.1.valuation a → V.1.valuation a ≤ 1 →
      ∃ j : ℕ, V.1.valuation a = V.1.valuation t ^ j := by
  have hvt0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  intro N
  induction N with
  | zero =>
    intro a h1 h2
    exact ⟨0, le_antisymm h2 (by simpa using h1)⟩
  | succ N ih =>
    intro a h1 h2
    rcases h2.lt_or_eq with hlt | heq
    · have hat : V.1.valuation a ≤ V.1.valuation t := ht.2 a hlt
      have hb1 : V.1.valuation (a * t⁻¹) ≤ 1 := by
        rw [map_mul, map_inv₀]
        exact mul_inv_le_one_of_le₀ hat zero_le'
      have hb2 : V.1.valuation t ^ N ≤ V.1.valuation (a * t⁻¹) := by
        rw [map_mul, map_inv₀, le_mul_inv_iff₀ (zero_lt_iff.2 hvt0), ← pow_succ]
        exact h1
      obtain ⟨j, hj⟩ := ih _ hb2 hb1
      refine ⟨j + 1, ?_⟩
      rw [map_mul, map_inv₀] at hj
      rw [pow_succ, ← hj, inv_mul_cancel_right₀ hvt0]
    · exact ⟨0, by rw [heq, pow_zero]⟩

theorem B_disc (hF : PadicSections.B.IsFunField k F) (V : PadicSections.B.HPlace k F) {t : F}
    (ht : PadicSections.B.IsUnif V t) {h : F} (hh : h ≠ 0) :
    ∃ n : ℤ, V.1.valuation h = V.1.valuation t ^ n := by
  have hvt0 : V.1.valuation t ≠ 0 := PadicSections.B.Voc_unif_ne_zero V ht
  have ht0 : t ≠ 0 := fun h0 => hvt0 (by rw [h0, map_zero])
  have key : ∀ a : F, a ≠ 0 → V.1.valuation a ≤ 1 → ∃ j : ℕ, V.1.valuation a = V.1.valuation t ^ j := by
    intro a ha0 ha1
    obtain ⟨N, hN⟩ := B_arch hF V ht0 ht.1 ha0
    exact exists_valuation_eq_uniformizer_pow₂ V ht N a hN ha1
  rcases le_or_gt (V.1.valuation h) 1 with h1 | h1
  · obtain ⟨j, hj⟩ := key h hh h1
    exact ⟨j, by rw [hj, zpow_natCast]⟩
  · have h2 : V.1.valuation h⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact (inv_lt_one_of_one_lt₀ h1).le
    obtain ⟨j, hj⟩ := key h⁻¹ (inv_ne_zero hh) h2
    refine ⟨-(j : ℤ), ?_⟩
    rw [map_inv₀] at hj
    rw [zpow_neg, zpow_natCast, ← hj, inv_inv]

end Y
end PadicSections
