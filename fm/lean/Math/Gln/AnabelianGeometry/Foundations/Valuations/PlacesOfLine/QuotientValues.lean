import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.PolynomialValues

noncomputable section

namespace PadicSections
namespace G
namespace QuotientConstantValues

open HE LineArithmeticStep PolynomialValuesNear Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem cX_notMem_kA : cX p ∉ kA p := by
  rintro ⟨n, hn, h⟩
  have h2 : RatFunc.X ^ (p ^ n) = (RatFunc.X : RatFunc (ZMod p)) := by
    apply (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p)).injective
    rw [map_pow]
    exact h
  have h3 : (X : Polynomial (ZMod p)) ^ (p ^ n) = X := by
    apply IsFractionRing.injective (Polynomial (ZMod p)) (RatFunc (ZMod p))
    rw [map_pow, RatFunc.algebraMap_X]
    exact h2
  have h4 := congrArg Polynomial.natDegree h3
  rw [natDegree_X_pow, natDegree_X] at h4
  have : 1 < p ^ n := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
  omega

theorem sub_ne (c : RatFuncZModClosure p) (hc : c ∈ kA p) : cX p - c ≠ 0 := by
  intro h
  exact cX_notMem_kA p (by rw [sub_eq_zero.1 h]; exact hc)

theorem eval_mem {c : RatFuncZModClosure p} (hc : c ∈ kA p) (Q : Polynomial (RatFuncZModClosure p)) (hQ : ∀ n, Q.coeff n ∈ kA p) :
    Q.eval c ∈ kA p := by
  have hc' : c ∈ FrobeniusPeriodicSubfield.sub (F := RatFuncZModClosure p) p := hc
  show Q.eval c ∈ FrobeniusPeriodicSubfield.sub (F := RatFuncZModClosure p) p
  rw [eval_eq_sum_range]
  exact Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (hQ i) (Subfield.pow_mem _ hc' i)

theorem unit_near (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) (Q : Polynomial (RatFuncZModClosure p)) (hQ : ∀ n, Q.coeff n ∈ kA p)
    (hQc : Q.eval c ≠ 0) : W.valuation (Q.eval (cX p)) = 1 := by
  have h1 : W.valuation (Q.eval c) = 1 := valuation_eq_one_of_mem_kA p W (eval_mem p hc Q hQ) hQc
  have h2 := eval_close p W hc hW Q hQ
  have : Q.eval (cX p) = (Q.eval (cX p) - Q.eval c) + Q.eval c := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ (by rw [h1]; exact h2), h1]

theorem quot_close (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) (P Q : Polynomial (RatFuncZModClosure p)) (hP : ∀ n, P.coeff n ∈ kA p)
    (hQ : ∀ n, Q.coeff n ∈ kA p) (hQc : Q.eval c ≠ 0) :
    W.valuation (P.eval (cX p) / Q.eval (cX p) - P.eval c / Q.eval c) < 1 := by
  have hu := unit_near p W hc hW Q hQ hQc
  have hQx : Q.eval (cX p) ≠ 0 := by
    intro h; rw [h, map_zero] at hu; exact zero_ne_one hu
  have h1 : W.valuation (Q.eval c) = 1 := valuation_eq_one_of_mem_kA p W (eval_mem p hc Q hQ) hQc
  have hPc : W.valuation (P.eval c) ≤ 1 := val_le_one W (mem_valuationSubring_of_mem_kA p W (eval_mem p hc P hP))
  have e : P.eval (cX p) / Q.eval (cX p) - P.eval c / Q.eval c =
      ((P.eval (cX p) - P.eval c) * Q.eval c - P.eval c * (Q.eval (cX p) - Q.eval c)) /
        (Q.eval (cX p) * Q.eval c) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, hu, h1, mul_one, div_one]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, h1, mul_one]; exact eval_close p W hc hW P hP
  · rw [map_mul]
    calc W.valuation (P.eval c) * W.valuation (Q.eval (cX p) - Q.eval c)
        ≤ 1 * W.valuation (Q.eval (cX p) - Q.eval c) := by gcongr
      _ < 1 := by rw [one_mul]; exact eval_close p W hc hW Q hQ

end QuotientConstantValues
end G
end PadicSections
