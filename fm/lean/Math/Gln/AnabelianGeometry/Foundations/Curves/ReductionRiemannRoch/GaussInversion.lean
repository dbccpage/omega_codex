import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ReductionRiemannRoch.MonicEquation
import Gln.AnabelianGeometry.Foundations.Valuations.GaussValuation.ExtensionStatement

noncomputable section

namespace PadicSections
namespace G

open Polynomial

theorem GrdNineBIntD_sym {k₁ L : Type} [Field k₁] [Field L] [Algebra k₁ L] (O : ValuationSubring k₁)
    (z : L) (hz : z ≠ 0) (W : ValuationSubring L) (hW : GrdGauss O z W) : GrdGauss O z⁻¹ W := by
  classical
  have hz1 : W.valuation z = 1 := by
    have h := hW.2 Polynomial.X (fun j => by
      rw [Polynomial.coeff_X]; split_ifs
      · exact O.one_mem
      · exact O.zero_mem) ⟨1, by simp⟩
    simpa using h
  refine ⟨hW.1, fun P hP hP1 => ?_⟩
  obtain ⟨i, hi⟩ := hP1
  have hPi : P.coeff i ≠ 0 := fun h => by rw [h, map_zero] at hi; exact zero_ne_one hi
  have hiN : i ≤ P.natDegree := Polynomial.le_natDegree_of_ne_zero hPi
  have hrc : ∀ n, P.reverse.coeff n ∈ O := fun n => by rw [coeff_reverse]; exact hP _
  have hru : ∃ j, O.valuation (P.reverse.coeff j) = 1 :=
    ⟨P.natDegree - i, by rw [coeff_reverse, revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hiN]; exact hi⟩
  have h1 := hW.2 _ hrc hru
  letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
  have e := eval₂_reverse_mul_pow (algebraMap k₁ L) z⁻¹ P
  rw [invOf_eq_inv, inv_inv] at e
  rw [aeval_def, ← e, map_mul, ← aeval_def, h1, map_pow, map_inv₀, hz1, inv_one, one_pow, one_mul]

theorem GrdNineBIntD_int (hE : ExistsRingOverGaussValuation) : IntegralOverPolynomialRing := by
  intro k₁ L _ _ _ p O z hS b hb
  obtain ⟨W, hW⟩ := hE k₁ L p O z hS
  exact GrdNineBIntC_main O z hS.2.2.2.2.2.1 W hW b hb.1 hb.2

theorem GrdNineBIntD_int' (hE : ExistsRingOverGaussValuation) : IntegralOverInversePolynomialRing := by
  intro k₁ L _ _ _ p O z hS b hb
  obtain ⟨W, hW⟩ := hE k₁ L p O z hS
  have hT := hS.2.2.2.2.2.1
  have hz : z ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  have hT' : Transcendental k₁ z⁻¹ := fun h => hT (IsAlgebraic.inv_iff.1 h)
  refine GrdNineBIntC_main O z⁻¹ hT' W (GrdNineBIntD_sym O z hz W hW) b hb.1 (fun V hV => hb.2 V ?_)
  have h := GrdNineBIntD_sym O z⁻¹ (inv_ne_zero hz) V hV
  rwa [inv_inv] at h
