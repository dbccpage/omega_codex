import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Valuations.GaloisExtensions.ArchimedeanAlgebraicExtension
import Gln.AnabelianGeometry.Foundations.Curves.JetsAtPlace.PBasisDifferentials
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B Polynomial

theorem exists_valuation_aeval_lt_one {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    [Algebra k A] [IsScalarTower k L A] [Algebra.IsAlgebraic L A] (O : ValuationSubring A)
    (z : HPlace k L) (hz : O.comap (algebraMap L A) = z.1) (hdeg : z.deg = 1)
    (a : A) (ha : a ∈ O) :
    ∃ q : k[X], q ≠ 0 ∧ O.valuation (aeval a q) < 1 := by
  have hW : ∀ b : L, algebraMap L A b ∈ O ↔ b ∈ z.1 := fun b => by
    rw [← hz, ValuationSubring.mem_comap]
  have hint : IsIntegral L a := (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have hmon : (minpoly L a).Monic := minpoly.monic hint
  set p := minpoly L a with hp
  set n := p.natDegree with hn
  let w : ℕ → _ := fun i => O.valuation (algebraMap L A (p.coeff i))
  obtain ⟨j, hj, hmax⟩ := (Finset.range (n + 1)).exists_max_image w
    ⟨n, Finset.self_mem_range_succ n⟩
  have hwn : w n = 1 := by simp [w, hn, hmon.coeff_natDegree]
  have hwj : 1 ≤ w j := hwn ▸ hmax n (Finset.self_mem_range_succ n)
  have hcj : p.coeff j ≠ 0 := by
    intro h0
    simp [w, h0] at hwj
  have hd : ∀ i ∈ Finset.range (n + 1), p.coeff i / p.coeff j ∈ z.1 := by
    intro i hi
    rw [← hW, ← O.valuation_le_one_iff, map_div₀, map_div₀]
    exact div_le_one_of_le₀ (hmax i hi) zero_le
  have he : ∀ i, ∃ e : k, i ∈ Finset.range (n + 1) →
      O.valuation (algebraMap L A (p.coeff i / p.coeff j) - algebraMap k A e) < 1 := by
    intro i
    by_cases hi : i ∈ Finset.range (n + 1)
    · obtain ⟨e, he⟩ := exists_valuation_sub_const_lt_one z hdeg _ ((z.1.valuation_le_one_iff _).2 (hd i hi))
      refine ⟨e, fun _ => ?_⟩
      have := (PadicSections.K.ArchimedeanValueGroup.cmp z.1 O hW (p.coeff i / p.coeff j - algebraMap k L e) 1
        one_ne_zero).2 (by rw [map_one]; exact he)
      rwa [map_one, map_one, map_sub, ← IsScalarTower.algebraMap_apply] at this
    · exact ⟨0, fun h => absurd h hi⟩
  choose e he using he
  refine ⟨∑ i ∈ Finset.range (n + 1), C (e i) * X ^ i, ?_, ?_⟩
  · intro h0
    have hc := congrArg (fun q : k[X] => q.coeff j) h0
    simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
    rw [Finset.sum_ite_eq] at hc
    simp only [hj, if_true] at hc
    have h1 := he j hj
    rw [hc, map_zero, sub_zero, div_self hcj, map_one, map_one] at h1
    exact lt_irrefl _ h1
  · have hsum : ∑ i ∈ Finset.range (n + 1),
        algebraMap L A (p.coeff i / p.coeff j) * a ^ i = 0 := by
      have h0 := minpoly.aeval L a
      rw [aeval_eq_sum_range] at h0
      have : ∑ i ∈ Finset.range (n + 1), algebraMap L A (p.coeff i / p.coeff j) * a ^ i =
          (algebraMap L A (p.coeff j))⁻¹ *
            ∑ i ∈ Finset.range (n + 1), p.coeff i • a ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.smul_def, map_div₀]
        ring
      rw [← hp, ← hn] at h0
      rw [this, h0, mul_zero]
    have heq : aeval a (∑ i ∈ Finset.range (n + 1), C (e i) * X ^ i) =
        -∑ i ∈ Finset.range (n + 1),
          (algebraMap L A (p.coeff i / p.coeff j) - algebraMap k A (e i)) * a ^ i := by
      rw [map_sum]
      simp only [map_mul, aeval_C, map_pow, aeval_X, sub_mul, Finset.sum_sub_distrib, hsum,
        zero_sub, neg_neg]
    rw [heq, Valuation.map_neg]
    refine Valuation.map_sum_lt _ one_ne_zero fun i hi => ?_
    rw [map_mul, map_pow]
    exact mul_lt_one_of_lt_of_le (he i hi) (pow_le_one₀ zero_le (O.valuation_le_one ⟨a, ha⟩))

end G
end PadicSections
