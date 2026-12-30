import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzeroToPoints
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusExpansions.SeriesCriterion
import Gln.AnabelianGeometry.Foundations.Curves.KummerPlaces.ConstantResidues

noncomputable section

namespace PadicSections
namespace G
namespace UniformizerSeriesProduct
open PadicSections.B PadicSections.O

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem trunc_sum (T : F) (n : ℕ) (φ : PowerSeries k) :
    ∑ i ∈ Finset.range n, algebraMap k F (PowerSeries.coeff i φ) * T ^ i =
      (PowerSeries.trunc n φ).eval₂ (algebraMap k F) T :=
  (PowerSeries.eval₂_trunc_eq_sum_range T (algebraMap k F) n φ).symm

theorem valuation_eval_poly (V : HPlace k F) {T : F} (hT : V.1.valuation T ≤ 1) (q : Polynomial k) :
    V.1.valuation (q.eval₂ (algebraMap k F) T) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine V.1.valuation.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow]
  exact mul_le_one' (TwistSeriesSums.vc V _) (pow_le_one' hT _)

theorem ser_mul {V : HPlace k F} {T f g : F} {a b : ℕ → k} (hT : V.1.valuation T ≤ 1)
    (ha : IsSer V T f a) (hb : IsSer V T g b) :
    IsSer V T (f * g) (fun n => PowerSeries.coeff n (PowerSeries.mk a * PowerSeries.mk b)) := by
  intro n
  set A := PowerSeries.mk a
  set B := PowerSeries.mk b
  have hA : ∀ m, ∑ i ∈ Finset.range m, algebraMap k F (a i) * T ^ i =
      (PowerSeries.trunc m A).eval₂ (algebraMap k F) T := by
    intro m; rw [← trunc_sum]; simp [A]
  have hB : ∀ m, ∑ i ∈ Finset.range m, algebraMap k F (b i) * T ^ i =
      (PowerSeries.trunc m B).eval₂ (algebraMap k F) T := by
    intro m; rw [← trunc_sum]; simp [B]
  have hfa := ha n
  have hgb := hb n
  have hg1 : V.1.valuation g ≤ 1 := by simpa using hb 0
  rw [hA] at hfa
  rw [hB] at hgb
  rw [trunc_sum T n (A * B)]
  obtain ⟨r, hr⟩ : Polynomial.X ^ n ∣ PowerSeries.trunc n A * PowerSeries.trunc n B -
      PowerSeries.trunc n (A * B) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have key := congrArg (fun q : Polynomial k => q.coeff d) (PowerSeries.trunc_trunc_mul_trunc (n := n) A B)
    simp only [PowerSeries.coeff_trunc, if_pos hd] at key
    rw [Polynomial.coeff_sub, PowerSeries.coeff_trunc, if_pos hd, ← key, ← Polynomial.coe_mul,
      Polynomial.coeff_coe, sub_self]
  set Pa := (PowerSeries.trunc n A).eval₂ (algebraMap k F) T
  set Pb := (PowerSeries.trunc n B).eval₂ (algebraMap k F) T
  have hPa : V.1.valuation Pa ≤ 1 := valuation_eval_poly V hT _
  have e1 : Pa * Pb - (PowerSeries.trunc n (A * B)).eval₂ (algebraMap k F) T =
      T ^ n * r.eval₂ (algebraMap k F) T := by
    have := congrArg (fun q : Polynomial k => q.eval₂ (algebraMap k F) T) hr
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at this
    exact this
  have e : f * g - (PowerSeries.trunc n (A * B)).eval₂ (algebraMap k F) T =
      (f - Pa) * g + (Pa * (g - Pb) + T ^ n * r.eval₂ (algebraMap k F) T) := by
    rw [← e1]; ring
  rw [e]
  refine (V.1.valuation.map_add _ _).trans (max_le ?_ ((V.1.valuation.map_add _ _).trans (max_le ?_ ?_)))
  · rw [map_mul]; exact (mul_le_of_le_one_right' hg1).trans hfa
  · rw [map_mul]; exact (mul_le_of_le_one_left' hPa).trans hgb
  · rw [map_mul, map_pow]
    exact mul_le_of_le_one_right' (valuation_eval_poly V hT r)

end UniformizerSeriesProduct
end G
end PadicSections

end
