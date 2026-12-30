import Gln.AnabelianGeometry.Foundations.Valuations.ConjugacyOfPlaces.FixedPlacesLemmas

namespace PadicSections
namespace G

variable {p : ℕ} {ka E A : Type} [Field ka] [Field E] [Field A] [Algebra E A] [Algebra ka E]

theorem false_of_fixes_of_agree_on_fixed_of_mem_of_notMem (hS : IsFiniteFunctionFieldSetting p ka E A) (g : GaloisClosureAutGroup E A) (W W' : ValuationSubring A)
    (hW : W ≠ ⊤) (hW' : W' ≠ ⊤) (hf : FixesValuationSubring g W) (hf' : FixesValuationSubring g W')
    (hinv : ∀ a : A, g a = a → (a ∈ W ↔ a ∈ W')) (x : A) (hxW : x ∈ W) (hxW' : x ∉ W') :
    False := by
  have : Algebra.IsAlgebraic E A := hS.2.2.2.2.isAlgebraic
  have hint : ∀ a : A, IsIntegral E a :=
    fun a => (Algebra.IsAlgebraic.isAlgebraic (R := E) a).isIntegral
  obtain ⟨e, he⟩ := exists_algebraMap_not_mem_of_ne_top₂ hS W hW
  have hw0 : algebraMap E A e ≠ 0 := by intro h; apply he; rw [h]; exact W.zero_mem
  have hgw : g (algebraMap E A e) = algebraMap E A e := g.commutes e
  have he' : algebraMap E A e ∉ W' := fun h => he ((hinv _ hgw).2 h)
  have hπ0 : (algebraMap E A e)⁻¹ ≠ 0 := inv_ne_zero hw0
  have hπW : W.valuation (algebraMap E A e)⁻¹ < 1 := by
    rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ W _ hπ0, inv_inv]
    exact ⟨(W.mem_or_inv_mem _).resolve_left he, he⟩
  have hx0 : x ≠ 0 := by rintro rfl; exact hxW' W'.zero_mem
  have hxi : W'.valuation x⁻¹ < 1 := by
    rw [valuation_lt_one_iff_mem_and_inv_not_mem₂ W' _ (inv_ne_zero hx0), inv_inv]
    exact ⟨(W'.mem_or_inv_mem x).resolve_left hxW', hxW'⟩
  obtain ⟨N, hN⟩ := exists_valuation_pow_lt_of_lt_one hS W' hW' x⁻¹ (algebraMap E A e)⁻¹ hxi hπ0
  have hxv : W.valuation x ≤ 1 := (ValuationSubring.valuation_le_one_iff W x).2 hxW
  have hsW : W.valuation (x ^ N * (algebraMap E A e)⁻¹) < 1 := by
    rw [map_mul, map_pow]
    calc W.valuation x ^ N * W.valuation (algebraMap E A e)⁻¹
        ≤ 1 * W.valuation (algebraMap E A e)⁻¹ := by
          gcongr; exact pow_le_one₀ zero_le hxv
      _ < 1 := by rw [one_mul]; exact hπW
  have hxN0 : 0 < W'.valuation x ^ N := by
    apply pow_pos; rw [pos_iff_ne_zero, Valuation.ne_zero_iff]; exact hx0
  have hsW' : 1 < W'.valuation (x ^ N * (algebraMap E A e)⁻¹) := by
    have hprod : W'.valuation x ^ N * W'.valuation x⁻¹ ^ N = 1 := by
      rw [← mul_pow, ← map_mul, mul_inv_cancel₀ hx0, map_one, one_pow]
    rw [map_mul, map_pow, ← hprod]
    exact mul_lt_mul_of_pos_left hN hxN0
  set s := x ^ N * (algebraMap E A e)⁻¹ with hs
  have h1s : W'.valuation (1 + s) = W'.valuation s :=
    W'.valuation.map_add_eq_of_lt_right (by rw [map_one]; exact hsW')
  have h1s0 : 1 + s ≠ 0 := by
    intro h; rw [h, map_zero] at h1s; rw [← h1s] at hsW'; exact absurd hsW' (not_lt.2 zero_le)
  have hs1 : 0 < W'.valuation (1 + s) := by rw [h1s]; exact lt_trans zero_lt_one hsW'
  have hyW' : W'.valuation (1 + s)⁻¹ < 1 := by
    rw [map_inv₀, inv_lt_one₀ hs1, h1s]; exact hsW'
  have hvalOneAddEqOne : W.valuation (1 + s) = 1 := W.valuation.map_one_add_of_lt hsW
  have hyv : W.valuation (1 + s)⁻¹ = 1 := by rw [map_inv₀, hvalOneAddEqOne, inv_one]
  have hyeq : (1 + s)⁻¹ - 1 = -(s * (1 + s)⁻¹) := by field_simp; ring
  have hy1 : W.valuation ((1 + s)⁻¹ - 1) < 1 := by
    rw [hyeq, Valuation.map_neg, map_mul, hyv, mul_one]; exact hsW
  obtain ⟨m, hm1, hm⟩ := exists_closureAut_pow_apply_eq_of_forall_isIntegral hint g (1 + s)⁻¹
  have hNfix := closureAut_apply_prod_orbit g (1 + s)⁻¹ m hm
  have hN' : W'.valuation (∏ j ∈ Finset.range m, (g ^ j) (1 + s)⁻¹) < 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact valuation_prod_range_succ_lt_one W' _ (fun j => (valuation_pow_apply_lt_one_iff_of_fixes hf' j _).2 hyW') k
  have hNW : W.valuation (∏ j ∈ Finset.range m, (g ^ j) (1 + s)⁻¹) = 1 := by
    rw [map_prod]
    apply Finset.prod_eq_one
    intro j _
    have h := (valuation_pow_apply_lt_one_iff_of_fixes hf j _).2 hy1
    rw [map_sub, map_one] at h
    have h2 := W.valuation.map_one_add_of_lt h
    rwa [add_sub_cancel] at h2
  have hN0 : (∏ j ∈ Finset.range m, (g ^ j) (1 + s)⁻¹) ≠ 0 := by
    intro h; rw [h, map_zero] at hNW; exact zero_ne_one hNW
  have hinvN : (∏ j ∈ Finset.range m, (g ^ j) (1 + s)⁻¹)⁻¹ ∈ W := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hNW, inv_one]
  have h3 := (hinv _ (by rw [map_inv₀, hNfix])).1 hinvN
  exact ((valuation_lt_one_iff_mem_and_inv_not_mem₂ W' _ hN0).1 hN').2 h3

theorem place_eq_of_fixed_of_agree_on_fixedField (hS : IsFiniteFunctionFieldSetting p ka E A) (g : GaloisClosureAutGroup E A) (W W' : ValuationSubring A)
    (hW : W ≠ ⊤) (hW' : W' ≠ ⊤) (hf : FixesValuationSubring g W) (hf' : FixesValuationSubring g W')
    (hinv : ∀ a : A, g a = a → (a ∈ W ↔ a ∈ W')) : W = W' := by
  ext x
  constructor
  · intro h
    by_contra h'
    exact false_of_fixes_of_agree_on_fixed_of_mem_of_notMem hS g W W' hW hW' hf hf' hinv x h h'
  · intro h
    by_contra h'
    exact false_of_fixes_of_agree_on_fixed_of_mem_of_notMem hS g W' W hW' hW hf' hf (fun a ha => (hinv a ha).symm) x h h'

end G
end PadicSections
