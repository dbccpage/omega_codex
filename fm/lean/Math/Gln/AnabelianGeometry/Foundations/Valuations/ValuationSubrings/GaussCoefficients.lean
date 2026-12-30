import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ValuationSubrings.Basic

noncomputable section

namespace PadicSections
namespace G
namespace GaussValuationCoefficients

open TowerReductionStatements PointFromGoodReduction Polynomial

variable {K : Type} [Field K] {L : Type} [Field L] [Algebra (HE.Cl K) L]

theorem gauss_coeff (u : ValuationSubring (HE.Cl K)) (t : L) (V' : ValuationSubring L)
    (h : GaussL u t V') (f : Polynomial (HE.Cl K))
    (hf : V'.valuation (f.eval₂ (algebraMap _ L) t) < 1) : ∀ i, u.valuation (f.coeff i) < 1 := by
  by_cases f0 : f = 0
  · intro i; simp [f0]
  obtain ⟨i0, hi0, hmax⟩ := f.support.exists_max_image (fun i => u.valuation (f.coeff i))
    (Polynomial.nonempty_support_iff.mpr f0)
  have hc : f.coeff i0 ≠ 0 := Polynomial.mem_support_iff.mp hi0
  have hc0 : u.valuation (f.coeff i0) ≠ 0 := by simpa using hc
  have key : ∀ i, u.valuation (f.coeff i) ≤ u.valuation (f.coeff i0) := by
    intro i
    by_cases hi : i ∈ f.support
    · exact hmax i hi
    · rw [Polynomial.notMem_support_iff.mp hi, map_zero]; exact zero_le
  have hg : ∀ i, (C (f.coeff i0)⁻¹ * f).coeff i ∈ u := by
    intro i
    rw [Polynomial.coeff_C_mul, ← u.valuation_le_one_iff, map_mul, map_inv₀]
    calc (u.valuation (f.coeff i0))⁻¹ * u.valuation (f.coeff i)
        ≤ (u.valuation (f.coeff i0))⁻¹ * u.valuation (f.coeff i0) := mul_le_mul_right (key i) _
      _ = 1 := inv_mul_cancel₀ hc0
  have hg1 : u.valuation ((C (f.coeff i0)⁻¹ * f).coeff i0) = 1 := by
    rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]
  have hG := h.2 _ hg ⟨i0, hg1⟩
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul] at hG
  have hnot : ¬ V'.valuation (algebraMap (HE.Cl K) L (f.coeff i0)⁻¹) ≤ 1 := by
    intro hle
    have : V'.valuation (algebraMap (HE.Cl K) L (f.coeff i0)⁻¹) *
        V'.valuation (f.eval₂ (algebraMap _ L) t) < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hle) hf
    rw [hG] at this; exact lt_irrefl _ this
  rw [V'.valuation_le_one_iff, h.1] at hnot
  have hcu : u.valuation (f.coeff i0) < 1 := (ValuationSubringComap.lt_one_iff u _).mpr (Or.inr hnot)
  exact fun i => lt_of_le_of_lt (key i) hcu

theorem eis {T : Type} [Field T] (V : ValuationSubring T) (P : Polynomial T) (hP : P.Monic) (b : T)
    (hb : P.eval b = 0) (ha : ∀ i < P.natDegree, V.valuation (P.coeff i) < 1) :
    V.valuation b < 1 := by
  by_contra hlt
  push Not at hlt
  have hb0 : V.valuation b ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have hs := hP.as_sum
  rw [hs] at hb
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C] at hb
  have hsum : (∑ i ∈ Finset.range P.natDegree, P.coeff i * b ^ i) = -b ^ P.natDegree := by
    linear_combination hb
  have hlt2 : V.valuation (∑ i ∈ Finset.range P.natDegree, P.coeff i * b ^ i) <
      V.valuation b ^ P.natDegree := by
    refine Valuation.map_sum_lt _ (pow_ne_zero _ hb0) ?_
    intro i hi
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow]
    calc V.valuation (P.coeff i) * V.valuation b ^ i < V.valuation b ^ i :=
          mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr hb0) _) (ha i hi)
      _ ≤ V.valuation b ^ P.natDegree := pow_le_pow_right₀ hlt hi.le
  rw [hsum, Valuation.map_neg, map_pow] at hlt2
  exact lt_irrefl _ hlt2

end GaussValuationCoefficients
end G
end PadicSections
