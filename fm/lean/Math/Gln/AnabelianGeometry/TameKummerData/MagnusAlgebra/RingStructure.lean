import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Basic

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type}

def trShift (a : ι) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => f (a :: w)

theorem ncSeries_ext {f g : NoncommPadicPowerSeries p ι} (h : ∀ w, f w = g w) : f = g := funext h

theorem ncSeries_mul_apply_nil (f g : NoncommPadicPowerSeries p ι) : mul f g [] = f [] * g [] := by
  simp [mul]

theorem ncSeries_mul_apply_cons (f g : NoncommPadicPowerSeries p ι) (a : ι) (w : List ι) :
    mul f g (a :: w) = f [] * g (a :: w) + mul (trShift a f) g w := by
  simp only [mul, List.length_cons]
  rw [Finset.sum_range_succ']
  simp [trShift, add_comm]

theorem ncSeries_add_mul_apply (f g h : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul (add f g) h w = mul f h w + mul g h w := by
  simp [mul, add, add_mul, Finset.sum_add_distrib]

theorem ncSeries_mul_add_apply (f g h : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul f (add g h) w = mul f g w + mul f h w := by
  simp [mul, add, mul_add, Finset.sum_add_distrib]

theorem ncSeries_smul_mul_apply (c : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul (smul c f) g w = c * mul f g w := by
  simp [mul, smul, Finset.mul_sum, mul_assoc]

theorem ncSeries_mul_smul_apply (c : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) (w : List ι) :
    mul f (smul c g) w = c * mul f g w := by
  simp only [mul, smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ncSeries_zero_mul_apply (f : NoncommPadicPowerSeries p ι) (w : List ι) : mul tZero f w = 0 := by
  simp [mul, tZero]

theorem ncSeries_mul_zero_apply (f : NoncommPadicPowerSeries p ι) (w : List ι) : mul f tZero w = 0 := by
  simp [mul, tZero]

theorem ncSeries_shift_mul (a : ι) (f g : NoncommPadicPowerSeries p ι) :
    trShift a (mul f g) = add (smul (f []) (trShift a g)) (mul (trShift a f) g) := by
  funext v
  simp [trShift, add, smul, ncSeries_mul_apply_cons]

theorem ncSeries_mul_assoc (f g h : NoncommPadicPowerSeries p ι) : mul (mul f g) h = mul f (mul g h) := by
  funext w
  induction w generalizing f with
  | nil => simp [ncSeries_mul_apply_nil, mul_assoc]
  | cons a w ih =>
    simp only [ncSeries_mul_apply_cons, ncSeries_mul_apply_nil, ncSeries_shift_mul, ncSeries_add_mul_apply, ncSeries_smul_mul_apply]
    rw [ih]
    ring

theorem ncSeries_shift_one (a : ι) : trShift a (one : NoncommPadicPowerSeries p ι) = tZero := by
  funext v
  simp [trShift, one, tZero]

theorem ncSeries_one_mul (f : NoncommPadicPowerSeries p ι) : mul one f = f := by
  funext w
  cases w with
  | nil => simp [ncSeries_mul_apply_nil, one]
  | cons a w => simp [ncSeries_mul_apply_cons, ncSeries_shift_one, ncSeries_zero_mul_apply, one]

theorem ncSeries_mul_one (f : NoncommPadicPowerSeries p ι) : mul f one = f := by
  funext w
  induction w generalizing f with
  | nil => simp [ncSeries_mul_apply_nil, one]
  | cons a w ih =>
    rw [ncSeries_mul_apply_cons, ih]
    simp [one, trShift]

theorem ncSeries_mul_add (f g h : NoncommPadicPowerSeries p ι) : mul f (add g h) = add (mul f g) (mul f h) := by
  funext w; rw [ncSeries_mul_add_apply]; rfl

theorem ncSeries_add_mul (f g h : NoncommPadicPowerSeries p ι) : mul (add f g) h = add (mul f h) (mul g h) := by
  funext w; rw [ncSeries_add_mul_apply]; rfl

theorem ncSeries_mul_smul_comm (c : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) : mul f (smul c g) = smul c (mul f g) := by
  funext w; rw [ncSeries_mul_smul_apply]; rfl

theorem ncSeries_smul_mul_assoc (c : ℤ_[p]) (f g : NoncommPadicPowerSeries p ι) : mul (smul c f) g = smul c (mul f g) := by
  funext w; rw [ncSeries_smul_mul_apply]; rfl

@[instance_reducible]
def trRingInst : Ring (NoncommPadicPowerSeries p ι) where
  add := add
  add_assoc f g h := funext fun w => add_assoc (f w) (g w) (h w)
  zero := tZero
  zero_add f := funext fun w => zero_add (f w)
  add_zero f := funext fun w => add_zero (f w)
  nsmul n f := smul (n : ℤ_[p]) f
  nsmul_zero f := funext fun w => by
    show ((0 : ℕ) : ℤ_[p]) * f w = tZero w
    simp [tZero]
  nsmul_succ n f := funext fun w => by
    show ((n + 1 : ℕ) : ℤ_[p]) * f w = (n : ℤ_[p]) * f w + f w
    push_cast; ring
  add_comm f g := funext fun w => add_comm (f w) (g w)
  mul := mul
  left_distrib := ncSeries_mul_add
  right_distrib := ncSeries_add_mul
  zero_mul f := funext fun w => ncSeries_zero_mul_apply f w
  mul_zero f := funext fun w => ncSeries_mul_zero_apply f w
  mul_assoc := ncSeries_mul_assoc
  one := one
  one_mul := ncSeries_one_mul
  mul_one := ncSeries_mul_one
  natCast n := smul (n : ℤ_[p]) one
  natCast_zero := funext fun w => by
    show smul ((0 : ℕ) : ℤ_[p]) one w = tZero w
    simp [smul, tZero]
  natCast_succ n := funext fun w => by
    show smul ((n + 1 : ℕ) : ℤ_[p]) one w = add (smul (n : ℤ_[p]) one) one w
    simp only [smul, add]; push_cast; ring
  npow n f := npow f n
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  neg := neg
  zsmul z f := smul (z : ℤ_[p]) f
  zsmul_zero' f := funext fun w => by
    show ((0 : ℤ) : ℤ_[p]) * f w = tZero w
    simp [tZero]
  zsmul_succ' n f := funext fun w => by
    show ((Int.ofNat n.succ : ℤ) : ℤ_[p]) * f w = ((Int.ofNat n : ℤ) : ℤ_[p]) * f w + f w
    simp only [Int.ofNat_eq_natCast]; push_cast; ring
  zsmul_neg' n f := funext fun w => by
    show ((Int.negSucc n : ℤ) : ℤ_[p]) * f w = -((((n.succ : ℕ) : ℤ) : ℤ_[p]) * f w)
    simp only [Int.cast_negSucc]; push_cast; ring
  neg_add_cancel f := funext fun w => neg_add_cancel (f w)
  intCast z := smul (z : ℤ_[p]) one
  intCast_ofNat n := funext fun w => by
    show smul (((n : ℤ)) : ℤ_[p]) one w = smul (n : ℤ_[p]) one w
    simp
  intCast_negSucc n := funext fun w => by
    show smul ((Int.negSucc n : ℤ) : ℤ_[p]) one w = neg (smul ((n + 1 : ℕ) : ℤ_[p]) one) w
    simp only [smul, neg, Int.cast_negSucc]; push_cast; ring

attribute [local instance] trRingInst

theorem ncSeries_mul_def (f g : NoncommPadicPowerSeries p ι) : f * g = mul f g := rfl
theorem ncSeries_add_def (f g : NoncommPadicPowerSeries p ι) : f + g = add f g := rfl
theorem ncSeries_one_def : (1 : NoncommPadicPowerSeries p ι) = one := rfl
theorem ncSeries_zero_def : (0 : NoncommPadicPowerSeries p ι) = tZero := rfl
theorem ncSeries_neg_def (f : NoncommPadicPowerSeries p ι) : -f = neg f := rfl
theorem ncSeries_pow_def (f : NoncommPadicPowerSeries p ι) (n : ℕ) : f ^ n = npow f n := rfl

theorem ncSeries_add_apply (f g : NoncommPadicPowerSeries p ι) (w : List ι) : (f + g) w = f w + g w := rfl
theorem ncSeries_zero_apply (w : List ι) : (0 : NoncommPadicPowerSeries p ι) w = 0 := rfl
theorem ncSeries_neg_apply (f : NoncommPadicPowerSeries p ι) (w : List ι) : (-f) w = -f w := rfl
theorem ncSeries_sub_apply (f g : NoncommPadicPowerSeries p ι) (w : List ι) : (f - g) w = f w - g w := by
  show f w + -g w = _
  ring

theorem ncSeries_sum_apply {α : Type} (s : Finset α) (F : α → NoncommPadicPowerSeries p ι) (w : List ι) :
    (∑ i ∈ s, F i) w = ∑ i ∈ s, F i w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ncSeries_zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ncSeries_add_apply, ih]

theorem ncSeries_mul_natCast_apply (X : NoncommPadicPowerSeries p ι) (c : ℕ) (w : List ι) :
    (X * (c : NoncommPadicPowerSeries p ι)) w = c * X w := by
  show mul X (smul (c : ℤ_[p]) one) w = _
  rw [ncSeries_mul_smul_apply, ncSeries_mul_one]

def trVan (k : ℕ) (f : NoncommPadicPowerSeries p ι) : Prop := ∀ u : List ι, u.length < k → f u = 0

theorem ncSeries_vanishing_mul {a b : ℕ} {f g : NoncommPadicPowerSeries p ι} (hf : trVan a f) (hg : trVan b g) :
    trVan (a + b) (mul f g) := by
  intro u hu
  simp only [mul]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : (u.take i).length < a
  · rw [hf _ h, zero_mul]
  · have : (u.drop i).length < b := by
      simp only [List.length_take, List.length_drop] at h ⊢; omega
    rw [hg _ this, mul_zero]

theorem ncSeries_vanishing_one_aug (f : NoncommPadicPowerSeries p ι) : trVan 1 (aug f) := by
  intro u hu
  cases u with
  | nil => simp [aug]
  | cons _ _ => simp at hu

theorem ncSeries_vanishing_neg {k : ℕ} {f : NoncommPadicPowerSeries p ι} (hf : trVan k f) : trVan k (neg f) := by
  intro u hu; simp [neg, hf u hu]

theorem ncSeries_vanishing_npow {f : NoncommPadicPowerSeries p ι} (hf : trVan 1 f) (n : ℕ) : trVan n (npow f n) := by
  induction n with
  | zero => intro u hu; omega
  | succ n ih => exact ncSeries_vanishing_mul ih hf

theorem ncSeries_eqUpTo_mul {n : ℕ} {f f' g g' : NoncommPadicPowerSeries p ι} (hf : tEqUpTo n f f') (hg : tEqUpTo n g g') :
    tEqUpTo n (mul f g) (mul f' g') := by
  intro u hu
  simp only [mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hf _ (by simp only [List.length_take]; omega), hg _ (by simp only [List.length_drop]; omega)]

theorem ncSeries_inv_apply_nil (f : NoncommPadicPowerSeries p ι) : inv f [] = 1 := by
  simp [inv, npow, one]

theorem ncSeries_one_add_aug {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : add one (aug f) = f := by
  funext u
  by_cases hu : u = []
  · subst hu; simp [add, one, aug, hf]
  · simp [add, one, aug, hu]

theorem ncSeries_one_sub_neg_aug {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : (1 - neg (aug f) : NoncommPadicPowerSeries p ι) = f := by
  rw [sub_eq_add_neg, ncSeries_neg_def]
  have : neg (neg (aug f)) = aug f := by funext u; simp [neg]
  rw [this]
  exact ncSeries_one_add_aug hf

theorem ncSeries_inv_eqUpTo_geom_sum (f : NoncommPadicPowerSeries p ι) (w : List ι) :
    tEqUpTo w.length (inv f) (∑ i ∈ Finset.range (w.length + 1), (neg (aug f)) ^ i) := by
  intro u hu
  rw [ncSeries_sum_apply]
  simp only [inv, ncSeries_pow_def]
  apply Finset.sum_subset
  · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
  · intro n _ hn'
    simp only [Finset.mem_range] at hn'
    exact ncSeries_vanishing_npow (ncSeries_vanishing_neg (ncSeries_vanishing_one_aug f)) n u (by omega)

theorem ncSeries_inv_mul_cancel {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : mul (inv f) f = one := by
  funext w
  have h1 := ncSeries_eqUpTo_mul (n := w.length) (ncSeries_inv_eqUpTo_geom_sum f w)
    (fun u _ => rfl : tEqUpTo w.length f f) w le_rfl
  rw [h1, ← ncSeries_mul_def]
  have key := geom_sum_mul_neg (neg (aug f)) (w.length + 1)
  rw [ncSeries_one_sub_neg_aug hf] at key
  rw [key, ncSeries_sub_apply, ncSeries_pow_def,
    ncSeries_vanishing_npow (ncSeries_vanishing_neg (ncSeries_vanishing_one_aug f)) _ w (by omega), sub_zero]
  rfl

theorem ncSeries_mul_inv_cancel {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : mul f (inv f) = one := by
  funext w
  have h1 := ncSeries_eqUpTo_mul (n := w.length) (fun u _ => rfl : tEqUpTo w.length f f)
    (ncSeries_inv_eqUpTo_geom_sum f w) w le_rfl
  rw [h1, ← ncSeries_mul_def]
  have key := mul_neg_geom_sum (neg (aug f)) (w.length + 1)
  rw [ncSeries_one_sub_neg_aug hf] at key
  rw [key, ncSeries_sub_apply, ncSeries_pow_def,
    ncSeries_vanishing_npow (ncSeries_vanishing_neg (ncSeries_vanishing_one_aug f)) _ w (by omega), sub_zero]
  rfl

end NoncommPadicPowerSeries

end

end TameKummerData
