import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ConstantResidue.NontrivialInertia

noncomputable section

namespace PadicSections
namespace G
namespace HE

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

open Polynomial

theorem constantEmbedding_zero (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1) : e1 0 = 0 := by
  have h0 : (0 : D.Om) ∈ algebraicConstants p D := ⟨1, le_rfl, zero_pow (by simp [(Fact.out : p.Prime).ne_zero])⟩
  have := (he.2.2.2 0 h0 0 h0).1
  rw [add_zero] at this
  linear_combination -this

theorem eval_map_of_natDegree_le_one (e1 : D.Om → RatFuncZModClosure p) (he0 : e1 0 = 0) (P : D.Om[X]) (hP : P.natDegree ≤ 1)
    (x : RatFuncZModClosure p) : (cMapE1 p D e1 P).eval x = e1 (P.coeff 0) + e1 (P.coeff 1) * x := by
  classical
  have hs : P.support ⊆ Finset.range 2 :=
    fun n hn => by
      have := supp_subset_range_natDegree_succ hn
      simp only [Finset.mem_range] at this ⊢; omega
  unfold cMapE1
  rw [eval_finsetSum]
  simp only [eval_monomial]
  rw [Finset.sum_subset hs (fun n _ hn => by rw [notMem_support_iff.mp hn, he0, zero_mul])]
  simp [Finset.sum_range_succ]

theorem inv_notMem_of_valuation_lt_one₂ {W : ValuationSubring (RatFuncZModClosure p)} {a : RatFuncZModClosure p} (ha : a ≠ 0)
    (h1 : W.valuation a < 1) (h2 : a⁻¹ ∈ W) : False := by
  have hv2 : W.valuation a⁻¹ ≤ 1 := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at hv2
  have hpos : 0 < W.valuation a := by
    rw [zero_lt_iff]; exact (_root_.map_ne_zero _).mpr ha
  have := (one_lt_inv₀ hpos).mpr h1
  exact absurd hv2 (not_le.mpr this)

theorem valuation_inv_lt_one_of_notMem {W : ValuationSubring (RatFuncZModClosure p)} {a : RatFuncZModClosure p} (ha : a ∉ W) :
    W.valuation a⁻¹ < 1 := by
  have h1 : 1 < W.valuation a := by
    by_contra h; exact ha ((W.valuation_le_one_iff _).mp (not_lt.mp h))
  rw [map_inv₀, inv_lt_one₀ (lt_trans zero_lt_one h1)]
  exact h1

theorem valuation_sub_one_eq_one_of_lt_one {W : ValuationSubring (RatFuncZModClosure p)} {a : RatFuncZModClosure p} (ha : W.valuation a < 1) :
    W.valuation (a - 1) = 1 := by
  have h := Valuation.map_sub_eq_of_lt_right (v := W.valuation) (x := a) (y := 1) (by rwa [map_one])
  rw [h, map_one]

end HE
end G
end PadicSections
