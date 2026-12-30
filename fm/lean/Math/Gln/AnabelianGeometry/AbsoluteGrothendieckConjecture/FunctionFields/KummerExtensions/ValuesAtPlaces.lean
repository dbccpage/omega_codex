import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.PlacesOverPoints

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def polynomialToAlgebraicClosure : (Qb p)[X] →+* RatFuncAlgClosure p :=
  (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).comp (algebraMap (Qb p)[X] (RatFunc (Qb p)))

theorem polynomialToAlgebraicClosure_C (c : Qb p) : polynomialToAlgebraicClosure p (C c) = cst p c := by
  show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (algebraMap (Qb p)[X] (RatFunc (Qb p)) (C c)) = _
  rw [RatFunc.algebraMap_C]; rfl

theorem polynomialToAlgebraicClosure_X : polynomialToAlgebraicClosure p X = tt p := by
  show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (algebraMap (Qb p)[X] (RatFunc (Qb p)) X) = _
  rw [RatFunc.algebraMap_X]; rfl

theorem valuation_const_eq_one_of_ne_zero {O : ValuationSubring (RatFuncAlgClosure p)} (hc : ∀ c, cst p c ∈ O) {c : Qb p} (h : c ≠ 0) :
    O.valuation (cst p c) = 1 := by
  have e : cst p c * cst p c⁻¹ = 1 := by
    show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (RatFunc.C c) * algebraMap _ _ (RatFunc.C c⁻¹) = 1
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ h, map_one, map_one]
  have h1 := (O.valuation_le_one_iff _).mpr (hc c)
  have h2 := (O.valuation_le_one_iff _).mpr (hc c⁻¹)
  have h3 : O.valuation (cst p c) * O.valuation (cst p c⁻¹) = 1 := by rw [← map_mul, e, map_one]
  refine le_antisymm h1 ?_
  calc (1 : O.ValueGroup) = O.valuation (cst p c⁻¹) * O.valuation (cst p c) := by
        rw [mul_comm]; exact h3.symm
    _ ≤ 1 * O.valuation (cst p c) := mul_le_mul_left h2 _
    _ = _ := one_mul _

theorem polynomialToAlgebraicClosure_mem {O : ValuationSubring (RatFuncAlgClosure p)} (hc : ∀ c, cst p c ∈ O) (ht : tt p ∈ O) (P : (Qb p)[X]) :
    polynomialToAlgebraicClosure p P ∈ O := by
  refine Polynomial.induction_on P (fun c => ?_) (fun P Q hP hQ => ?_) (fun n c _ => ?_)
  · rw [polynomialToAlgebraicClosure_C]; exact hc c
  · rw [map_add]; exact add_mem hP hQ
  · rw [map_mul, map_pow, polynomialToAlgebraicClosure_C, polynomialToAlgebraicClosure_X]; exact mul_mem (hc c) (pow_mem ht _)

theorem val_some {O : ValuationSubring (RatFuncAlgClosure p)} {a : Qb p} (hO : IsPlaceOverPoint₃ p O (some a)) {P : (Qb p)[X]}
    (hP : P ≠ 0) : O.valuation (polynomialToAlgebraicClosure p P) = O.valuation (un p (some a)) ^ P.rootMultiplicity a := by
  have hc := hO.1
  have hu := hO.2
  have un_eq : un p (some a) = polynomialToAlgebraicClosure p (X - C a) := by rw [map_sub, polynomialToAlgebraicClosure_X, polynomialToAlgebraicClosure_C]; rfl
  have hum : un p (some a) ∈ O := (O.valuation_le_one_iff _).mp hu.le
  have ht : tt p ∈ O := by
    have : tt p = un p (some a) + cst p a := by
      show tt p = (tt p - cst p a) + cst p a
      ring
    rw [this]; exact add_mem hum (hc a)
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have hqv : O.valuation (polynomialToAlgebraicClosure p q) = 1 := by
    have e := modByMonic_add_div q (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at e
    have hne : q.eval a ≠ 0 := fun h => hnd (dvd_iff_isRoot.mpr h)
    rw [← e, map_add, map_mul, polynomialToAlgebraicClosure_C, ← un_eq, Valuation.map_add_eq_of_lt_left]
    · exact valuation_const_eq_one_of_ne_zero p hc hne
    · rw [valuation_const_eq_one_of_ne_zero p hc hne, map_mul]
      calc _ = O.valuation (polynomialToAlgebraicClosure p (q /ₘ (X - C a))) * O.valuation (un p (some a)) := mul_comm _ _
        _ ≤ 1 * O.valuation (un p (some a)) :=
            mul_le_mul_left ((O.valuation_le_one_iff _).mpr (polynomialToAlgebraicClosure_mem p hc ht _)) _
        _ < 1 := by rw [one_mul]; exact hu
  conv_lhs => rw [hq]
  rw [map_mul, map_pow, ← un_eq, map_mul, map_pow, hqv, mul_one]

theorem valuation_polynomial_at_infinity {O : ValuationSubring (RatFuncAlgClosure p)} (hO : IsPlaceOverPoint₃ p O none) {P : (Qb p)[X]} (hP : P ≠ 0) :
    O.valuation (polynomialToAlgebraicClosure p P) = O.valuation (tt p) ^ P.natDegree := by
  have hc := hO.1
  have hu : O.valuation (tt p)⁻¹ < 1 := hO.2
  have ht0 : tt p ≠ 0 := by
    show algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) RatFunc.X ≠ 0
    exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero
  have h1 : 1 < O.valuation (tt p) := by
    by_contra hle
    push_neg at hle
    have : O.valuation (tt p) * O.valuation (tt p)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ht0, map_one]
    have : O.valuation (tt p) * O.valuation (tt p)⁻¹ < 1 :=
      calc _ ≤ 1 * O.valuation (tt p)⁻¹ := mul_le_mul_left hle _
        _ < 1 := by rw [one_mul]; exact hu
    simp_all
  set d := P.natDegree
  have hlc : P.coeff d ≠ 0 := leadingCoeff_ne_zero.mpr hP
  have hv0 : O.valuation (tt p) ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h1))
  conv_lhs => rw [as_sum_range_C_mul_X_pow P]
  rw [Finset.sum_range_succ, map_add, map_sum, Valuation.map_add_eq_of_lt_right]
  · rw [map_mul, map_pow, polynomialToAlgebraicClosure_C, polynomialToAlgebraicClosure_X, map_mul, map_pow, valuation_const_eq_one_of_ne_zero p hc hlc, one_mul]
  · rw [map_mul, map_pow, polynomialToAlgebraicClosure_C, polynomialToAlgebraicClosure_X, map_mul, map_pow, valuation_const_eq_one_of_ne_zero p hc hlc, one_mul]
    refine Valuation.map_sum_lt _ hv0 fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [map_mul, map_pow, polynomialToAlgebraicClosure_C, polynomialToAlgebraicClosure_X, map_mul, map_pow]
    calc _ ≤ 1 * O.valuation (tt p) ^ i :=
          mul_le_mul_left ((O.valuation_le_one_iff _).mpr (hc _)) _
      _ = O.valuation (tt p) ^ i := one_mul _
      _ < _ := pow_lt_pow_right₀ h1 hi

theorem valuation_eq_pow_lineOrd {O : ValuationSubring (RatFuncAlgClosure p)} {a : Option (Qb p)} (hO : IsPlaceOverPoint₃ p O a) {f : RatFunc (Qb p)}
    (hf : f ≠ 0) :
    O.valuation (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f) = O.valuation (un p a) ^ lineOrd p a f := by
  have hn := RatFunc.num_ne_zero hf
  have hd := RatFunc.denom_ne_zero f
  have e : algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f = polynomialToAlgebraicClosure p f.num / polynomialToAlgebraicClosure p f.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀]; rfl
  rw [e, map_div₀]
  have hu0 : O.valuation (un p a) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, un_eq_algebraMap_ratFunc]
    exact (_root_.map_ne_zero _).mpr (by simpa using localCoordinate_sub_C_ne_zero p a 0)
  cases a with
  | some a =>
    rw [val_some p hO hn, val_some p hO hd]
    show _ = _ ^ ((f.num.rootMultiplicity a : ℤ) - f.denom.rootMultiplicity a)
    rw [zpow_sub₀ hu0, zpow_natCast, zpow_natCast]
  | none =>
    rw [valuation_polynomial_at_infinity p hO hn, valuation_polynomial_at_infinity p hO hd]
    show _ = _ ^ ((f.denom.natDegree : ℤ) - f.num.natDegree)
    have hun : un p none = (tt p)⁻¹ := rfl
    have ht0 : O.valuation (tt p) ≠ 0 := by
      intro h; apply hu0; rw [hun, map_inv₀, h, inv_zero]
    rw [hun, map_inv₀, inv_zpow', neg_sub, zpow_sub₀ ht0, zpow_natCast, zpow_natCast]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
