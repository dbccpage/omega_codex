import Mathlib
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.ResidueIndependence

noncomputable section

namespace PadicSections
namespace H

open B Polynomial

section
variable {E FE : Type} [Field E] [Field FE] [Algebra E FE] [Algebra (RatFunc E) FE]
  [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]

omit [FiniteDimensional (RatFunc E) FE] in
theorem integral_mem_span_mod_maximalIdeal (V : HPlace E FE)
    (hX : V.1.valuation (algebraMap (RatFunc E) FE RatFunc.X) ≤ 1) {p : E[X]} (hpm : p.Monic)
    (hirr : Irreducible p) (hdvd : ∀ f : E[X], V.1.valuation (PolynomialToFunField f) < 1 ↔ p ∣ f)
    {s : ℕ} (b : Fin s → FE) (hbV : ∀ j, b j ∈ V.1)
    (hb : ∀ q : Fin s → E[X], V.1.valuation (∑ j, PolynomialToFunField (q j) * b j) < 1 → ∀ j, p ∣ q j)
    (hmax : ∀ a : FE, a ∈ V.1 → ∃ q : Fin (s + 1) → E[X],
      V.1.valuation (∑ j, PolynomialToFunField (q j) * (Fin.snoc b a : Fin (s + 1) → FE) j) < 1 ∧
        ∃ j, ¬ p ∣ q j)
    (a : FE) (ha : a ∈ V.1) : ∃ y ∈ Submodule.span E (Set.range fun ij : Fin p.natDegree × Fin s =>
        algebraMap (RatFunc E) FE RatFunc.X ^ (ij.1 : ℕ) * b ij.2),
      V.1.valuation (a - y) < 1 := by
  classical
  set v := V.1.valuation
  have hle : ∀ f, v (PolynomialToFunField f) ≤ 1 := valuation_polynomial_le_one V hX
  have hva : v a ≤ 1 := (V.1.valuation_le_one_iff a).2 ha
  have hvb : ∀ j, v (b j) ≤ 1 := fun j => (V.1.valuation_le_one_iff _).2 (hbV j)
  obtain ⟨q, hq, j₀, hj₀⟩ := hmax a ha
  set S := ∑ j, PolynomialToFunField (q j) * (Fin.snoc b a : Fin (s + 1) → FE) j
  have hS : S = ∑ j : Fin s, PolynomialToFunField (q j.castSucc) * b j + PolynomialToFunField (q (Fin.last s)) * a := by
    simp only [S, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hlast : ¬ p ∣ q (Fin.last s) := by
    intro hl
    have h1 : v (PolynomialToFunField (q (Fin.last s)) * a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_lt_of_le ((hdvd _).2 hl) hva
    have h2 : v (∑ j : Fin s, PolynomialToFunField (q j.castSucc) * b j) < 1 := by
      have : ∑ j : Fin s, PolynomialToFunField (q j.castSucc) * b j = S - PolynomialToFunField (q (Fin.last s)) * a := by
        rw [hS]; ring
      rw [this]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hq h1)
    have hall := hb (fun j => q j.castSucc) h2
    apply hj₀
    refine Fin.lastCases hl (fun j => hall j) j₀
  obtain ⟨u, w, huw⟩ := (Irreducible.coprime_iff_not_dvd hirr).2 hlast
  set d := p.natDegree
  have hp1 : v (PolynomialToFunField p) < 1 := (hdvd p).2 dvd_rfl
  have hpne : p ≠ 1 := fun h => hirr.not_isUnit (h ▸ isUnit_one)
  set rem : Fin s → E[X] := fun j => (w * q j.castSucc) %ₘ p
  set dv : Fin s → E[X] := fun j => (w * q j.castSucc) /ₘ p
  have hA : ∀ j, PolynomialToFunField (FE := FE) w * PolynomialToFunField (q j.castSucc) =
      PolynomialToFunField (rem j) + PolynomialToFunField p * PolynomialToFunField (dv j) := by
    intro j
    rw [← map_mul, ← map_mul, ← map_add]
    exact congrArg PolynomialToFunField (modByMonic_add_div (w * q j.castSucc) p).symm
  set A := ∑ j : Fin s, PolynomialToFunField (q j.castSucc) * b j
  set R := ∑ j : Fin s, PolynomialToFunField (rem j) * b j
  set Dv := ∑ j : Fin s, PolynomialToFunField p * PolynomialToFunField (dv j) * b j
  have hAR : PolynomialToFunField w * A = R + Dv := by
    simp only [A, R, Dv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, hA j]
    ring
  have h1 : PolynomialToFunField (FE := FE) u * PolynomialToFunField p + PolynomialToFunField w * PolynomialToFunField (q (Fin.last s)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_add, huw, map_one]
  have key : a - (-R) = PolynomialToFunField u * PolynomialToFunField p * a + PolynomialToFunField w * S - Dv := by
    linear_combination (-a) * h1 + (-(PolynomialToFunField w)) * hS + (-1 : FE) * hAR
  have hdeg : ∀ j, (rem j).natDegree < d := fun j => natDegree_modByMonic_lt _ hpm hpne
  refine ⟨-R, Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ => ?_), ?_⟩
  · rw [as_sum_range' (rem j) d (hdeg j), map_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, polynomialToFunField_C, polynomialToFunField_X, mul_assoc,
      ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i, Finset.mem_range.1 hi⟩, j), rfl⟩)
  · rw [key]
    have t1 : v (PolynomialToFunField u * PolynomialToFunField p * a) < 1 := by
      rw [map_mul, map_mul]
      exact mul_lt_one_of_lt_of_le (Right.mul_lt_one_of_le_of_lt (hle u) hp1) hva
    have t2 : v (PolynomialToFunField w * S) < 1 := by
      rw [map_mul]; exact Right.mul_lt_one_of_le_of_lt (hle w) hq
    have t3 : v Dv < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j _ => ?_
      rw [map_mul, map_mul]
      exact mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hp1 (hle _)) (hvb j)
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt t1 t2)) t3)

end
end H
end PadicSections
