import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.CartierOperator.Hypotheses
import Gln.AnabelianGeometry.Foundations.Ordinarity.FunctionFields.WeakApproximation

universe u

namespace PadicSections
namespace Z
open PadicSections.B PadicSections.O Polynomial

section
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem place_valuation_algebraMap_eq_one₂₄ (V : HPlace k F) {c : k} (hc : c ≠ 0) :
    V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c⁻¹)
  have h0 : algebraMap k F c ≠ 0 := (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀] at h2
  refine le_antisymm h1 ?_
  exact (inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 h0))).1 h2

theorem valuation_aeval_eq_pow_natTrailingDegree₃ (V : HPlace k F) {f : F} (hf0 : f ≠ 0) (hf : V.1.valuation f < 1)
    {p : k[X]} (hp : p ≠ 0) :
    V.1.valuation (aeval f p) = V.1.valuation f ^ p.natTrailingDegree := by
  classical
  have hv0 : 0 < V.1.valuation f := zero_lt_iff.2 ((_root_.map_ne_zero _).2 hf0)
  rw [aeval_def, eval₂_eq_sum, Polynomial.sum_def]
  have hj := natTrailingDegree_mem_support_of_nonzero hp
  have hterm : ∀ i ∈ p.support,
      V.1.valuation (algebraMap k F (p.coeff i) * f ^ i) = V.1.valuation f ^ i := by
    intro i hi
    rw [map_mul, place_valuation_algebraMap_eq_one₂₄ V (mem_support_iff.1 hi), one_mul, map_pow]
  rw [Valuation.map_sum_eq_of_lt _ hj, hterm _ hj]
  intro i hi
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
  rw [hterm _ hi.1, hterm _ hj]
  exact pow_lt_pow_right_of_lt_one₀ hv0 hf
    (lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp _ hi.1) (Ne.symm hi.2))

theorem exists_valuation_eq_zpow_of_mem_adjoin {f : F} (hf0 : f ≠ 0) {x : F} (hx : x ∈ IntermediateField.adjoin k {f})
    (hx0 : x ≠ 0) : ∃ n : ℤ, ∀ W : HPlace k F, W.1.valuation f < 1 →
      W.1.valuation x = W.1.valuation f ^ n := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := k) _).1 hx
  have hr : aeval f r ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hs : aeval f s ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  have hr' : r ≠ 0 := fun h => hr (by rw [h, map_zero])
  have hs' : s ≠ 0 := fun h => hs (by rw [h, map_zero])
  refine ⟨(r.natTrailingDegree : ℤ) - s.natTrailingDegree, fun W hW => ?_⟩
  have hv0 : W.1.valuation f ≠ 0 := (_root_.map_ne_zero _).2 hf0
  rw [map_div₀, valuation_aeval_eq_pow_natTrailingDegree₃ W hf0 hW hr', valuation_aeval_eq_pow_natTrailingDegree₃ W hf0 hW hs', zpow_sub₀ hv0,
    zpow_natCast, zpow_natCast]

theorem card_zeros_le_finrank_adjoin (f : F) (hf0 : f ≠ 0)
    (hfin : FiniteDimensional (IntermediateField.adjoin k {f}) F) (m : ℕ) (V : Fin m → HPlace k F)
    (hVf : ∀ i, (V i).1.valuation f < 1) (u : Fin m → F)
    (hu1 : ∀ i, (V i).1.valuation (u i - 1) < 1) (hu0 : ∀ i j, j ≠ i → (V j).1.valuation (u i) < 1) :
    m ≤ Module.finrank (IntermediateField.adjoin k {f}) F := by
  classical
  set K := IntermediateField.adjoin k {f}
  have hli : LinearIndependent K u := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    by_contra hgi
    have hg' : ∑ j, (g j : F) * u j = 0 := by simpa [Algebra.smul_def] using hg
    have hord : ∀ j, g j ≠ 0 → ∃ n : ℤ, ∀ W : HPlace k F, W.1.valuation f < 1 →
        W.1.valuation (g j : F) = W.1.valuation f ^ n := fun j hj =>
      exists_valuation_eq_zpow_of_mem_adjoin hf0 (g j).2 (by simpa using hj)
    choose! N hN using hord
    obtain ⟨j0, hj0, hmin⟩ := (Finset.univ.filter fun j => g j ≠ 0).exists_min_image N
      ⟨i, by simp [hgi]⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj0 hmin
    set W := V j0
    have hv0 : 0 < W.1.valuation f := zero_lt_iff.2 ((_root_.map_ne_zero _).2 hf0)
    have hu : W.1.valuation (u j0) = 1 := by
      have h : u j0 = 1 + (u j0 - 1) := by ring
      rw [h, Valuation.map_one_add_of_lt _ (hu1 j0)]
    have htop : W.1.valuation ((g j0 : F) * u j0) = W.1.valuation f ^ N j0 := by
      rw [map_mul, hu, mul_one, hN j0 hj0 W (hVf j0)]
    have hpos : 0 < W.1.valuation f ^ N j0 := zpow_pos hv0 _
    have hsum := Valuation.map_sum_eq_of_lt W.1.valuation (f := fun j => (g j : F) * u j)
      (Finset.mem_univ j0) (by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
        rw [htop]
        by_cases hgj : g j = 0
        · rw [hgj]
          simpa using hpos
        · rw [map_mul, hN j hgj W (hVf j0)]
          calc W.1.valuation f ^ N j * W.1.valuation (u j) ≤
                W.1.valuation f ^ N j0 * W.1.valuation (u j) :=
                mul_le_mul' (zpow_le_zpow_right_of_le_one₀ hv0 (hVf j0).le (hmin j hgj)) le_rfl
            _ < W.1.valuation f ^ N j0 * 1 := mul_lt_mul_of_pos_left (hu0 j j0 (Ne.symm hj.2)) hpos
            _ = W.1.valuation f ^ N j0 := mul_one _)
    rw [hg', map_zero, htop] at hsum
    exact hpos.ne hsum
  have := hli.fintype_card_le_finrank
  simpa using this

end

theorem zeroCountLeDegreeImplication_holds (q : ℕ) : ZeroCountLeDegreeImplication.{u} q := by
  intro hAp k F _ _ _ _ _ hq hF f hfc hfin m V hV hVf
  have hf0 : f ≠ 0 := by simpa using hfc 0
  have h := hAp k F hq hF m V hV
  choose u hu1 hu0 using h
  exact card_zeros_le_finrank_adjoin f hf0 hfin m V hVf u hu1 hu0

end Z
end PadicSections
