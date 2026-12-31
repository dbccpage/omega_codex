import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.Defs

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.L0 Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem num_div_mul_eq_mul_denom {P Q : (Qb p)[X]} (hQ : Q ≠ 0) :
    (algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q).num * Q =
      P * (algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q).denom := by
  set f := algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q with hf
  have e := RatFunc.num_div_denom f
  rw [hf] at e ⊢
  have h1 : algebraMap (Qb p)[X] (RatFunc (Qb p)) f.denom ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact RatFunc.denom_ne_zero f
  have h2 : algebraMap (Qb p)[X] (RatFunc (Qb p)) Q ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hQ
  rw [← hf] at e ⊢
  rw [hf, div_eq_div_iff h1 h2] at e
  rw [← hf] at e
  apply IsFractionRing.injective (Qb p)[X] (RatFunc (Qb p))
  rw [map_mul, map_mul, e]

theorem ord_some {P Q : (Qb p)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) (b : Qb p) :
    lineOrd p (some b) (algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q) =
      (P.rootMultiplicity b : ℤ) - Q.rootMultiplicity b := by
  set f := algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q with hf
  have hf0 : f ≠ 0 := by
    rw [hf]
    exact div_ne_zero (by rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hP)
      (by rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hQ)
  have e := num_div_mul_eq_mul_denom p (P := P) hQ
  rw [← hf] at e
  have hn := RatFunc.num_ne_zero hf0
  have hd := RatFunc.denom_ne_zero f
  have m := congrArg (rootMultiplicity b) e
  rw [rootMultiplicity_mul (mul_ne_zero hn hQ), rootMultiplicity_mul (mul_ne_zero hP hd)] at m
  show (f.num.rootMultiplicity b : ℤ) - f.denom.rootMultiplicity b = _
  omega

theorem ord_none {P Q : (Qb p)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    lineOrd p none (algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q) =
      (Q.natDegree : ℤ) - P.natDegree := by
  set f := algebraMap _ (RatFunc (Qb p)) P / algebraMap _ _ Q with hf
  have hf0 : f ≠ 0 := by
    rw [hf]
    exact div_ne_zero (by rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hP)
      (by rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact hQ)
  have e := num_div_mul_eq_mul_denom p (P := P) hQ
  rw [← hf] at e
  have hn := RatFunc.num_ne_zero hf0
  have hd := RatFunc.denom_ne_zero f
  have m := congrArg natDegree e
  rw [natDegree_mul hn hQ, natDegree_mul hP hd] at m
  show (f.denom.natDegree : ℤ) - f.num.natDegree = _
  omega

theorem lineOrd_mul (a : Option (Qb p)) {f g : RatFunc (Qb p)} (hf : f ≠ 0) (hg : g ≠ 0) :
    lineOrd p a (f * g) = lineOrd p a f + lineOrd p a g := by
  have e : f * g = algebraMap _ (RatFunc (Qb p)) (f.num * g.num) / algebraMap _ _ (f.denom * g.denom) := by
    conv_lhs => rw [← RatFunc.num_div_denom f, ← RatFunc.num_div_denom g]
    rw [map_mul, map_mul, div_mul_div_comm]
  have h1 := mul_ne_zero (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg)
  have h2 := mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)
  rw [e]
  cases a with
  | none =>
    rw [ord_none p h1 h2, natDegree_mul (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g),
      natDegree_mul (RatFunc.num_ne_zero hf) (RatFunc.num_ne_zero hg)]
    show _ = ((f.denom.natDegree : ℤ) - f.num.natDegree) + ((g.denom.natDegree : ℤ) - g.num.natDegree)
    push_cast; ring
  | some b =>
    rw [ord_some p h1 h2, rootMultiplicity_mul h1, rootMultiplicity_mul h2]
    show _ = ((f.num.rootMultiplicity b : ℤ) - f.denom.rootMultiplicity b) +
      ((g.num.rootMultiplicity b : ℤ) - g.denom.rootMultiplicity b)
    push_cast; ring

theorem lineOrd_algebraMap_eq_rootMultiplicity (b : Qb p) {P : (Qb p)[X]} (hP : P ≠ 0) :
    lineOrd p (some b) (algebraMap _ (RatFunc (Qb p)) P) = P.rootMultiplicity b := by
  have := ord_some p hP one_ne_zero b
  have h1 : rootMultiplicity b (1 : (Qb p)[X]) = 0 := rootMultiplicity_eq_zero (by simp)
  rwa [map_one, div_one, h1, Nat.cast_zero, sub_zero] at this

theorem lineOrd_inv (a : Option (Qb p)) {f : RatFunc (Qb p)} (hf : f ≠ 0) :
    lineOrd p a f⁻¹ = -lineOrd p a f := by
  have h := lineOrd_mul p a (inv_ne_zero hf) hf
  rw [inv_mul_cancel₀ hf] at h
  have h1 := lineOrd_mul p a (one_ne_zero (α := RatFunc (Qb p))) one_ne_zero
  rw [mul_one] at h1
  omega

theorem lineOrd_pow (a : Option (Qb p)) {f : RatFunc (Qb p)} (hf : f ≠ 0) (n : ℕ) :
    lineOrd p a (f ^ n) = n * lineOrd p a f := by
  induction n with
  | zero =>
    have h1 := lineOrd_mul p a (one_ne_zero (α := RatFunc (Qb p))) one_ne_zero
    rw [mul_one] at h1
    rw [pow_zero]; push_cast; omega
  | succ n ih =>
    rw [pow_succ, lineOrd_mul p a (pow_ne_zero n hf) hf, ih]; push_cast; ring

theorem lineOrd_zpow (a : Option (Qb p)) {f : RatFunc (Qb p)} (hf : f ≠ 0) (n : ℤ) :
    lineOrd p a (f ^ n) = n * lineOrd p a f := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, lineOrd_pow p a hf]
  · rw [zpow_neg, zpow_natCast, lineOrd_inv p a (pow_ne_zero m hf), lineOrd_pow p a hf]; ring

theorem lineOrd_prod (a : Option (Qb p)) {ι : Type*} (s : Finset ι) (F : ι → RatFunc (Qb p))
    (hF : ∀ i, F i ≠ 0) : lineOrd p a (∏ i ∈ s, F i) = ∑ i ∈ s, lineOrd p a (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := lineOrd_mul p a (one_ne_zero (α := RatFunc (Qb p))) one_ne_zero
    rw [mul_one] at h1
    rw [Finset.prod_empty, Finset.sum_empty]; omega
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      lineOrd_mul p a (hF i) (Finset.prod_ne_zero_iff.mpr fun j _ => hF j), ih]

theorem ratFunc_X_sub_C_eq_algebraMap₂ (b : Qb p) : RatFunc.X - RatFunc.C b = algebraMap (Qb p)[X] (RatFunc (Qb p)) (X - C b) := by
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

theorem ratFunc_X_sub_C_ne_zero (b : Qb p) : (RatFunc.X - RatFunc.C b : RatFunc (Qb p)) ≠ 0 := by
  rw [ratFunc_X_sub_C_eq_algebraMap₂, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact X_sub_C_ne_zero b

theorem ord_X_sub_C_self_eq_one (b : Qb p) : lineOrd p (some b) (RatFunc.X - RatFunc.C b) = 1 := by
  rw [ratFunc_X_sub_C_eq_algebraMap₂, lineOrd_algebraMap_eq_rootMultiplicity p b (X_sub_C_ne_zero b), rootMultiplicity_X_sub_C_self, Nat.cast_one]

theorem ord_X_sub_C_eq_zero_of_ne {b c : Qb p} (h : c ≠ b) : lineOrd p (some c) (RatFunc.X - RatFunc.C b) = 0 := by
  rw [ratFunc_X_sub_C_eq_algebraMap₂, lineOrd_algebraMap_eq_rootMultiplicity p c (X_sub_C_ne_zero b),
    rootMultiplicity_eq_zero (by simp [sub_eq_zero, h]), Nat.cast_zero]

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
