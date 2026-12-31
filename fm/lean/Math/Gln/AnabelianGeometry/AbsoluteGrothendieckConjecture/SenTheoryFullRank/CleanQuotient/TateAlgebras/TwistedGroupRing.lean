import Mathlib

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U

noncomputable section

open scoped BigOperators

structure symmetricTwoCocycle (ι : Type) [AddCommGroup ι] (A : Type) [CommRing A] where
  c : ι → ι → A
  comm : ∀ a b, c a b = c b a
  zero : ∀ b, c 0 b = 1
  assoc : ∀ a b d, c a b * c (a + b) d = c b d * c a (b + d)

variable {ι : Type} [AddCommGroup ι] [Fintype ι] [DecidableEq ι] {A : Type} [CommRing A]

def twistedGroupRing (_cc : symmetricTwoCocycle ι A) : Type := ι → A

variable (cc : symmetricTwoCocycle ι A)

instance : AddCommGroup (twistedGroupRing cc) := inferInstanceAs (AddCommGroup (ι → A))

def twistedGroupRing.co (x : twistedGroupRing cc) (a : ι) : A := x a

def twistedGroupRing.of (f : ι → A) : twistedGroupRing cc := f

@[simp] theorem twistedGroupRing.co_of (f : ι → A) (a : ι) : (twistedGroupRing.of cc f).co cc a = f a := rfl
@[simp] theorem twistedGroupRing.co_add (x y : twistedGroupRing cc) (a : ι) : (x + y).co cc a = x.co cc a + y.co cc a := rfl
@[simp] theorem twistedGroupRing.co_neg (x : twistedGroupRing cc) (a : ι) : (-x).co cc a = -x.co cc a := rfl
@[simp] theorem twistedGroupRing.co_sub (x y : twistedGroupRing cc) (a : ι) : (x - y).co cc a = x.co cc a - y.co cc a := rfl
@[simp] theorem twistedGroupRing.co_zero (a : ι) : (0 : twistedGroupRing cc).co cc a = 0 := rfl

theorem twistedGroupRing.ext {x y : twistedGroupRing cc} (h : ∀ a, x.co cc a = y.co cc a) : x = y := funext h

instance : Mul (twistedGroupRing cc) :=
  ⟨fun x y => fun k => ∑ a, cc.c a (k - a) * x a * y (k - a)⟩

instance : One (twistedGroupRing cc) := ⟨fun k => if k = 0 then 1 else 0⟩

theorem twistedGroupRing.co_mul (x y : twistedGroupRing cc) (k : ι) :
    (x * y).co cc k = ∑ a, cc.c a (k - a) * x.co cc a * y.co cc (k - a) := rfl

theorem twistedGroupRing.co_one (k : ι) : (1 : twistedGroupRing cc).co cc k = if k = 0 then 1 else 0 := rfl

def twistedGroupRing.single (a : ι) (x : A) : twistedGroupRing cc := fun k => if k = a then x else 0

theorem twistedGroupRing.single_mul_single (a b : ι) (x y : A) :
    twistedGroupRing.single cc a x * twistedGroupRing.single cc b y = twistedGroupRing.single cc (a + b) (cc.c a b * x * y) := by
  funext k
  change (∑ e, cc.c e (k - e) * twistedGroupRing.single cc a x e * twistedGroupRing.single cc b y (k - e)) =
    twistedGroupRing.single cc (a + b) (cc.c a b * x * y) k
  unfold twistedGroupRing.single
  rw [Finset.sum_eq_single a]
  · by_cases h : k = a + b
    · subst h
      have : a + b - a = b := by abel
      simp [this]
    · have : k - a ≠ b := by
        intro h'
        apply h
        rw [← h']
        abel
      simp [this, h]
  · intro e _ he
    simp [he]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem twistedGroupRing.twistedGroupRing_mul_apply (x y : twistedGroupRing cc) (k : ι) :
    (x * y) k = ∑ a, cc.c a (k - a) * x a * y (k - a) := rfl

theorem twistedGroupRing.twistedGroupRing_add_apply (x y : twistedGroupRing cc) (k : ι) : (x + y) k = x k + y k := rfl

theorem twistedGroupRing.twistedGroupRing_zero_apply (k : ι) : (0 : twistedGroupRing cc) k = 0 := rfl

theorem twistedGroupRing.twistedGroupRing_one_apply (k : ι) : (1 : twistedGroupRing cc) k = if k = 0 then 1 else 0 := rfl

theorem twistedGroupRing.mul_assoc' (x y z : twistedGroupRing cc) : x * y * z = x * (y * z) := by
  funext k
  simp only [twistedGroupRing.twistedGroupRing_mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft a)]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Equiv.coe_addLeft]
  have h1 : a + e - a = e := by abel
  have h2 : k - (a + e) = k - a - e := by abel
  have h3 : e + (k - a - e) = k - a := by abel
  have hc := cc.assoc a e (k - a - e)
  rw [h3] at hc
  rw [h1, h2]
  linear_combination (x a * y e * z (k - a - e)) * hc

theorem twistedGroupRing.mul_comm' (x y : twistedGroupRing cc) : x * y = y * x := by
  funext k
  simp only [twistedGroupRing.twistedGroupRing_mul_apply]
  rw [← Equiv.sum_comp (Equiv.subLeft k)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Equiv.subLeft_apply]
  have h1 : k - (k - a) = a := by abel
  rw [h1, cc.comm]
  ring

theorem twistedGroupRing.one_mul' (x : twistedGroupRing cc) : 1 * x = x := by
  funext k
  rw [twistedGroupRing.twistedGroupRing_mul_apply, Finset.sum_eq_single 0]
  · simp [twistedGroupRing.twistedGroupRing_one_apply, cc.zero]
  · intro a _ ha
    simp [twistedGroupRing.twistedGroupRing_one_apply, ha]
  · intro h
    exact absurd (Finset.mem_univ 0) h

theorem twistedGroupRing.mul_one' (x : twistedGroupRing cc) : x * 1 = x := by
  rw [twistedGroupRing.mul_comm', twistedGroupRing.one_mul']

theorem twistedGroupRing.left_distrib' (x y z : twistedGroupRing cc) : x * (y + z) = x * y + x * z := by
  funext k
  simp only [twistedGroupRing.twistedGroupRing_mul_apply, twistedGroupRing.twistedGroupRing_add_apply, mul_add, Finset.sum_add_distrib]

theorem twistedGroupRing.right_distrib' (x y z : twistedGroupRing cc) : (x + y) * z = x * z + y * z := by
  funext k
  simp only [twistedGroupRing.twistedGroupRing_mul_apply, twistedGroupRing.twistedGroupRing_add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem twistedGroupRing.zero_mul' (x : twistedGroupRing cc) : 0 * x = 0 := by
  funext k
  simp [twistedGroupRing.twistedGroupRing_mul_apply, twistedGroupRing.twistedGroupRing_zero_apply]

theorem twistedGroupRing.mul_zero' (x : twistedGroupRing cc) : x * 0 = 0 := by
  funext k
  simp [twistedGroupRing.twistedGroupRing_mul_apply, twistedGroupRing.twistedGroupRing_zero_apply]

instance twistedGroupRing.instCommRing : CommRing (twistedGroupRing cc) :=
  { (inferInstance : AddCommGroup (twistedGroupRing cc)) with
    mul := (· * ·)
    one := 1
    mul_assoc := twistedGroupRing.mul_assoc' cc
    one_mul := twistedGroupRing.one_mul' cc
    mul_one := twistedGroupRing.mul_one' cc
    left_distrib := twistedGroupRing.left_distrib' cc
    right_distrib := twistedGroupRing.right_distrib' cc
    zero_mul := twistedGroupRing.zero_mul' cc
    mul_zero := twistedGroupRing.mul_zero' cc
    mul_comm := twistedGroupRing.mul_comm' cc }

def twistedGroupRing.incl : A →+* twistedGroupRing cc where
  toFun x := twistedGroupRing.single cc 0 x
  map_one' := by
    funext k
    rfl
  map_mul' x y := by
    show twistedGroupRing.single cc 0 (x * y) = twistedGroupRing.single cc 0 x * twistedGroupRing.single cc 0 y
    rw [twistedGroupRing.single_mul_single, cc.zero, add_zero, one_mul]
  map_zero' := by
    funext k
    show (if k = 0 then (0 : A) else 0) = 0
    simp
  map_add' x y := by
    funext k
    show (if k = 0 then x + y else 0) = (if k = 0 then x else 0) + (if k = 0 then y else 0)
    split_ifs <;> simp

theorem twistedGroupRing.incl_mul_co (x : A) (y : twistedGroupRing cc) (k : ι) :
    (twistedGroupRing.incl cc x * y).co cc k = x * y.co cc k := by
  show (twistedGroupRing.single cc 0 x * y) k = x * y k
  rw [twistedGroupRing.twistedGroupRing_mul_apply, Finset.sum_eq_single 0]
  · simp [twistedGroupRing.single, cc.zero]
  · intro a _ ha
    simp [twistedGroupRing.single, ha]
  · intro h
    exact absurd (Finset.mem_univ 0) h

section Norm

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] (cc : symmetricTwoCocycle ι A)

instance : NormedAddCommGroup (twistedGroupRing cc) := inferInstanceAs (NormedAddCommGroup (ι → A))

theorem twistedGroupRing.norm_def (x : twistedGroupRing cc) : ‖x‖ = ‖(show ι → A from x)‖ := rfl

theorem twistedGroupRing.norm_co_le (x : twistedGroupRing cc) (a : ι) : ‖x.co cc a‖ ≤ ‖x‖ :=
  norm_le_pi_norm (show ι → A from x) a

theorem twistedGroupRing.norm_le_iff (x : twistedGroupRing cc) (b : ℝ) (hb : 0 ≤ b) :
    ‖x‖ ≤ b ↔ ∀ a, ‖x.co cc a‖ ≤ b :=
  pi_norm_le_iff_of_nonneg (x := (show ι → A from x)) hb

theorem twistedGroupRing.norm_mul_le' (hc : ∀ a b, ‖cc.c a b‖ ≤ 1) (x y : twistedGroupRing cc) :
    ‖x * y‖ ≤ ‖x‖ * ‖y‖ := by
  rw [twistedGroupRing.norm_le_iff cc _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  intro k
  rw [twistedGroupRing.co_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun a _ => ?_
  calc ‖cc.c a (k - a) * x.co cc a * y.co cc (k - a)‖
      ≤ ‖cc.c a (k - a)‖ * ‖x.co cc a‖ * ‖y.co cc (k - a)‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * ‖x‖ * ‖y‖ := by
        gcongr
        · exact hc _ _
        · exact twistedGroupRing.norm_co_le cc x a
        · exact twistedGroupRing.norm_co_le cc y (k - a)
    _ = ‖x‖ * ‖y‖ := by rw [one_mul]

instance twistedGroupRing.instNormedCommRing [hc : Fact (∀ a b, ‖cc.c a b‖ ≤ 1)] :
    NormedCommRing (twistedGroupRing cc) :=
  { (inferInstance : NormedAddCommGroup (twistedGroupRing cc)), (twistedGroupRing.instCommRing cc) with
    norm_mul_le := twistedGroupRing.norm_mul_le' cc hc.out }

instance twistedGroupRing.instUltra : IsUltrametricDist (twistedGroupRing cc) :=
  inferInstanceAs (IsUltrametricDist (ι → A))

theorem twistedGroupRing.complete [CompleteSpace A] : CompleteSpace (twistedGroupRing cc) :=
  inferInstanceAs (CompleteSpace (ι → A))

instance [CompleteSpace A] : CompleteSpace (twistedGroupRing cc) := twistedGroupRing.complete cc

theorem twistedGroupRing.norm_eq_pi (x : twistedGroupRing cc) : ‖x‖ = ‖(fun a => x.co cc a : ι → A)‖ := rfl

end Norm

section Alg

variable (K : Type) [NormedField K] {A : Type} [NormedCommRing A] [NormedAlgebra K A]
  [IsUltrametricDist A] (cc : symmetricTwoCocycle ι A)

instance twistedGroupRing.instAlgebra : Algebra K (twistedGroupRing cc) :=
  ((twistedGroupRing.incl cc).comp (algebraMap K A)).toAlgebra

theorem twistedGroupRing.algebraMap_co (c : K) (k : ι) :
    (algebraMap K (twistedGroupRing cc) c).co cc k = if k = 0 then algebraMap K A c else 0 :=
  rfl

theorem twistedGroupRing.smul_co (c : K) (x : twistedGroupRing cc) (k : ι) :
    (c • x).co cc k = c • x.co cc k := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact twistedGroupRing.incl_mul_co cc (algebraMap K A c) x k

instance twistedGroupRing.instNormedAlgebra [Fact (∀ a b, ‖cc.c a b‖ ≤ 1)] :
    NormedAlgebra K (twistedGroupRing cc) where
  norm_smul_le c x := by
    rw [twistedGroupRing.norm_le_iff cc _ _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro k
    rw [twistedGroupRing.smul_co]
    refine (norm_smul_le c (x.co cc k)).trans ?_
    gcongr
    exact twistedGroupRing.norm_co_le cc x k

end Alg

section Der

variable {A : Type} [CommRing A] (cc : symmetricTwoCocycle ι A)

def twistedGroupRing.der (D : A →+ A) (β : ι → A) : twistedGroupRing cc →+ twistedGroupRing cc where
  toFun x := fun k => β k * x.co cc k + D (x.co cc k)
  map_zero' := by
    funext k
    show β k * 0 + D 0 = 0
    simp
  map_add' x y := by
    funext k
    show β k * (x k + y k) + D (x k + y k) = (β k * x k + D (x k)) + (β k * y k + D (y k))
    rw [map_add]
    ring

theorem twistedGroupRing.der_co (D : A →+ A) (β : ι → A) (x : twistedGroupRing cc) (k : ι) :
    (twistedGroupRing.der cc D β x).co cc k = β k * x.co cc k + D (x.co cc k) := rfl

theorem twistedGroupRing.der_mul (D : A →+ A) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (β : ι → A)
    (hβ : ∀ a b, D (cc.c a b) = (β a + β b - β (a + b)) * cc.c a b) (x y : twistedGroupRing cc) :
    twistedGroupRing.der cc D β (x * y) = twistedGroupRing.der cc D β x * y + x * twistedGroupRing.der cc D β y := by
  apply twistedGroupRing.ext
  intro k
  rw [twistedGroupRing.der_co, twistedGroupRing.co_add, twistedGroupRing.co_mul, twistedGroupRing.co_mul, twistedGroupRing.co_mul,
    map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [twistedGroupRing.der_co, twistedGroupRing.der_co, hD, hD, hβ]
  have h1 : a + (k - a) = k := by abel
  rw [h1]
  ring

theorem twistedGroupRing.der_incl (D : A →+ A) (β : ι → A) (hβ0 : β 0 = 0) (x : A) :
    twistedGroupRing.der cc D β (twistedGroupRing.incl cc x) = twistedGroupRing.incl cc (D x) := by
  funext k
  show β k * (if k = 0 then x else 0) + D (if k = 0 then x else 0) = if k = 0 then D x else 0
  split_ifs with h
  · subst h
    simp [hβ0]
  · simp

end Der

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U
