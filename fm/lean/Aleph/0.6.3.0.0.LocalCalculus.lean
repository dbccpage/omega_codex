import Algebra.ConstructiveOrderedField

/-!
# Aleph.«0.6.3.0.0.LocalCalculus»

AuthorityEffect: None.

Absorbed from `fm/lean/Math/WitnessedDifference/LocalCalculus.lean`
(blob `e819f81e1d52e1323f3bf893667ac254ea755a95`).
Declarations keep their statements and the namespace `WitnessedDifference.LocalCalculus`.
Terms: a decidably linearly ordered field is supplied. Increments in each limit are nonzero.
This module does not assume completeness, an Archimedean law, a real-number construction, or extremum existence.
Init only: `Init.Grind` through `Algebra.ConstructiveOrderedField`.
-/

/-! Local epsilon-delta calculus over a supplied decidably ordered field.
No completeness, Archimedean law, real-number construction or extremum existence
is assumed. All limits below quantify over nonzero field increments. -/
namespace WitnessedDifference.LocalCalculus
open Lean.Grind Std ConstructiveOrderedField
open Preorder OrderedAdd
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
attribute [local instance] Semiring.natCast Ring.intCast

def mag (x : R) : R := if 0 ≤ x then x else -x
def meet (x y : R) : R := if x ≤ y then x else y
def half (x : R) : R := x / (1+1)

theorem meet_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < meet x y := by
  unfold meet; split <;> assumption
theorem meet_le_left (x y : R) : meet x y ≤ x := by
  unfold meet; split
  · exact le_refl _
  · exact ConstructiveOrderedField.le_of_not_le ‹¬ x ≤ y›
theorem meet_le_right (x y : R) : meet x y ≤ y := by
  unfold meet; split
  · assumption
  · exact le_refl _

theorem mag_nonneg (x : R) : 0 ≤ mag x := by
  unfold mag; split
  · assumption
  · exact neg_nonneg_iff.mpr (ConstructiveOrderedField.le_of_not_le ‹¬ 0 ≤ x›)
theorem le_mag (x : R) : x ≤ mag x := by
  unfold mag; split
  · exact le_refl _
  · have hx := ConstructiveOrderedField.le_of_not_le ‹¬ 0 ≤ x›
    exact le_trans hx (neg_nonneg_iff.mpr hx)
theorem neg_le_mag (x : R) : -x ≤ mag x := by
  unfold mag; split
  · have hn : -x ≤ 0 := by simpa only [AddCommGroup.neg_neg] using
      (neg_nonneg_iff.mp (show 0 ≤ -(-x) by simpa only [AddCommGroup.neg_neg] using ‹0 ≤ x›))
    exact le_trans hn ‹0 ≤ x›
  · exact le_refl _
theorem mag_le {x b : R} (h : x ≤ b) (hn : -x ≤ b) : mag x ≤ b := by
  unfold mag; split <;> assumption
theorem mag_zero : mag (0:R) = 0 := by simp only [mag,le_refl,if_pos]
theorem mag_of_nonneg {x : R} (h : 0 ≤ x) : mag x = x := by simp only [mag,h,if_pos]
theorem mag_neg (x : R) : mag (-x) = mag x := by
  apply le_antisymm
  · exact mag_le (neg_le_mag x) (by simpa only [AddCommGroup.neg_neg] using le_mag x)
  · exact mag_le (by simpa only [AddCommGroup.neg_neg] using neg_le_mag (-x)) (le_mag (-x))
theorem mag_add (x y : R) : mag (x+y) ≤ mag x + mag y := by
  apply mag_le
  · exact add_le_add (le_mag x) (le_mag y)
  · simpa only [AddCommGroup.neg_add] using add_le_add (neg_le_mag x) (neg_le_mag y)
theorem mag_sub_swap (x y : R) : mag (x-y) = mag (y-x) := by
  rw [← AddCommGroup.neg_sub y x,mag_neg]
theorem mag_sub_bound (x y : R) : mag x ≤ mag (x-y)+mag y := by
  have h := mag_add (x-y) y
  simpa only [AddCommGroup.sub_add_cancel] using h
theorem mag_mul (x y : R) : mag (x*y) = mag x * mag y := by
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp only [mag_of_nonneg hx,mag_of_nonneg hy,
        mag_of_nonneg (ConstructiveOrderedField.mul_nonneg hx hy)]
    · have hy' := ConstructiveOrderedField.le_of_not_le hy
      rw [mag_of_nonneg hx]
      have he : mag y = -y := if_neg hy
      rw [he,Ring.mul_neg,← mag_neg (x*y)]
      exact mag_of_nonneg (by simpa only [Ring.mul_neg] using
        ConstructiveOrderedField.mul_nonneg hx (neg_nonneg_iff.mpr hy'))
  · have hx' := ConstructiveOrderedField.le_of_not_le hx
    by_cases hy : 0 ≤ y
    · have he : mag x = -x := if_neg hx
      rw [he,mag_of_nonneg hy,Ring.neg_mul,← mag_neg (x*y)]
      exact mag_of_nonneg (by simpa only [Ring.neg_mul] using
        ConstructiveOrderedField.mul_nonneg (neg_nonneg_iff.mpr hx') hy)
    · have hy' := ConstructiveOrderedField.le_of_not_le hy
      rw [mag_of_nonneg (ConstructiveOrderedField.mul_nonneg_of_nonpos_of_nonpos hx' hy')]
      rw [show mag x = -x from if_neg hx,show mag y = -y from if_neg hy]
      simp only [Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]
theorem mag_lt_iff (x e : R) : mag x < e ↔ -e < x ∧ x < e := by
  constructor
  · intro h
    exact ⟨(neg_lt_iff).mp (Preorder.lt_of_le_of_lt (neg_le_mag x) h),Preorder.lt_of_le_of_lt (le_mag x) h⟩
  · intro h
    unfold mag; split
    · exact h.2
    · exact neg_lt_iff.mpr h.1
theorem mag_pos {x : R} (hx : x ≠ 0) : 0 < mag x := by
  apply ConstructiveOrderedField.lt_of_le_of_ne (mag_nonneg x)
  intro h
  have h1 : x ≤ 0 := by simpa only [← h] using le_mag x
  have h2 : 0 ≤ x := by
    have hn := neg_le_mag x
    rw [← h] at hn
    simpa only [AddCommGroup.neg_zero] using (neg_le_iff.mp hn)
  exact hx (le_antisymm h1 h2)

theorem two_pos : (0:R) < 1+1 := by
  have h : (1:R) < 1+1 := by
    simpa only [AddCommMonoid.add_zero] using (add_lt_right (1:R) OrderedRing.zero_lt_one)
  exact Preorder.lt_trans OrderedRing.zero_lt_one h
theorem half_pos {x : R} (hx : 0 < x) : 0 < half x := by
  unfold half
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (ConstructiveOrderedField.inv_pos two_pos)
theorem half_add (x : R) : half x + half x = x := by
  unfold half
  rw [quotient_add]
  have he : x+x = x*(1+1) := by simp only [Semiring.left_distrib,Semiring.mul_one]
  rw [he,Field.div_eq_mul_inv,Semiring.mul_assoc,Field.mul_inv_cancel (ne_of_gt two_pos),Semiring.mul_one]
theorem half_lt {x : R} (hx : 0 < x) : half x < x := by
  have h := add_lt_right (half x) (half_pos hx)
  simpa only [AddCommMonoid.add_zero,half_add] using h
theorem positive_div {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (ConstructiveOrderedField.inv_pos hy)
theorem bounded_mul {x y e b : R} (hb : 0 < b)
    (hx : mag x < e/b) (hy : mag y ≤ b) : mag (x*y) < e := by
  rw [mag_mul]
  have h1 := ConstructiveOrderedField.mul_le_left hy (mag_nonneg x)
  have h2 := OrderedRing.mul_lt_mul_of_pos_right hx hb
  rw [Field.div_mul_cancel (ne_of_gt hb)] at h2
  exact Preorder.lt_of_le_of_lt h1 h2

/-- Punctured epsilon-delta limit as the increment tends to zero. -/
def Limit (f : R → R) (l : R) : Prop :=
  ∀ e, 0 < e → ∃ d, 0 < d ∧ ∀ h, h ≠ 0 → mag h < d → mag (f h-l) < e
/-- Actual difference-quotient differentiability; zero increments are excluded. -/
def HasDerivAt (f : R → R) (a v : R) : Prop :=
  Limit (fun h => (f (a+h)-f a)/h) v

theorem limit_congr {f g : R → R} {l : R} (hf : Limit f l)
    (he : ∀ h, h ≠ 0 → g h = f h) : Limit g l := by
  intro e hp
  obtain ⟨d,hd,hh⟩ := hf e hp
  exact ⟨d,hd,fun h hn hb => by rw [he h hn]; exact hh h hn hb⟩
theorem limit_const (c : R) : Limit (fun _ => c) c := by
  intro e he
  exact ⟨1,OrderedRing.zero_lt_one,fun _ _ _ => by
    simpa only [AddCommGroup.sub_self,mag_zero] using he⟩
theorem limit_id : Limit (fun h : R => h) 0 := by
  intro e he
  exact ⟨e,he,fun _ _ h => by simpa only [Ring.sub_eq_add_neg,AddCommGroup.neg_zero,AddCommMonoid.add_zero] using h⟩
theorem limit_add {f g : R → R} {l m : R} (hf : Limit f l) (hg : Limit g m) :
    Limit (fun h => f h+g h) (l+m) := by
  intro e he
  obtain ⟨d,hd,hf'⟩ := hf (half e) (half_pos he)
  obtain ⟨c,hc,hg'⟩ := hg (half e) (half_pos he)
  refine ⟨meet d c,meet_pos hd hc,fun h hn hh => ?_⟩
  rw [← add_sub_add]
  have bound := add_lt_add
    (hf' h hn (Preorder.lt_of_lt_of_le hh (meet_le_left d c)))
    (hg' h hn (Preorder.lt_of_lt_of_le hh (meet_le_right d c)))
  rw [half_add] at bound
  exact Preorder.lt_of_le_of_lt (mag_add _ _) bound
theorem limit_neg {f : R → R} {l : R} (hf : Limit f l) :
    Limit (fun h => -f h) (-l) := by
  intro e he
  obtain ⟨d,hd,hh⟩ := hf e he
  refine ⟨d,hd,fun h hn hb => ?_⟩
  have eq : -f h-(-l) = -(f h-l) := by
    simp only [Ring.sub_eq_add_neg,AddCommGroup.neg_add,AddCommGroup.neg_neg]
  rw [eq,mag_neg]
  exact hh h hn hb
theorem limit_sub {f g : R → R} {l m : R} (hf : Limit f l) (hg : Limit g m) :
    Limit (fun h => f h-g h) (l-m) := by
  simpa only [Ring.sub_eq_add_neg] using limit_add hf (limit_neg hg)

theorem mag_plus_one_pos (x : R) : 0 < mag x+1 :=
  Preorder.lt_of_le_of_lt (mag_nonneg x)
    (by simpa only [AddCommMonoid.add_zero] using (add_lt_right (mag x) OrderedRing.zero_lt_one))
theorem mag_le_plus_one (x : R) : mag x ≤ mag x+1 :=
  Preorder.le_of_lt (by simpa only [AddCommMonoid.add_zero] using (add_lt_right (mag x) OrderedRing.zero_lt_one))

theorem limit_mul {f g : R → R} {l m : R} (hf : Limit f l) (hg : Limit g m) :
    Limit (fun h => f h*g h) (l*m) := by
  intro e he
  obtain ⟨d,hd,hf'⟩ := hf (half e/(mag m+1)) (positive_div (half_pos he) (mag_plus_one_pos m))
  obtain ⟨c,hc,hg'⟩ := hg (half e/(mag l+1)) (positive_div (half_pos he) (mag_plus_one_pos l))
  obtain ⟨b,hb,hgBound⟩ := hg 1 OrderedRing.zero_lt_one
  refine ⟨meet d (meet c b),meet_pos hd (meet_pos hc hb),fun h hn hh => ?_⟩
  have hhd := Preorder.lt_of_lt_of_le hh (meet_le_left d _)
  have hrest := Preorder.lt_of_lt_of_le hh (meet_le_right d _)
  have hhc := Preorder.lt_of_lt_of_le hrest (meet_le_left c b)
  have hhb := Preorder.lt_of_lt_of_le hrest (meet_le_right c b)
  have gb : mag (g h) ≤ mag m+1 := by
    have h1 := add_lt_left (hgBound h hn hhb) (mag m)
    rw [Semiring.add_comm 1 (mag m)] at h1
    exact Preorder.le_of_lt (Preorder.lt_of_le_of_lt (mag_sub_bound (g h) m) h1)
  have h1 := bounded_mul (mag_plus_one_pos m) (hf' h hn hhd) gb
  have h2 := bounded_mul (mag_plus_one_pos l) (hg' h hn hhc) (mag_le_plus_one l)
  rw [CommRing.mul_comm (g h-m) l] at h2
  rw [← product_sub (f h) l (g h) m]
  have hs := add_lt_add h1 h2
  rw [half_add] at hs
  exact Preorder.lt_of_le_of_lt (mag_add _ _) hs

theorem limit_unique {f : R → R} {l m : R} (hl : Limit f l) (hm : Limit f m) : l=m := by
  by_cases he : l=m
  · exact he
  · have hn : l-m ≠ 0 := fun h => he (AddCommGroup.sub_eq_zero_iff.mp h)
    have hp := mag_pos hn
    obtain ⟨d,hd,hl'⟩ := hl (half (mag (l-m))) (half_pos hp)
    obtain ⟨c,hc,hm'⟩ := hm (half (mag (l-m))) (half_pos hp)
    let h := half (meet d c)
    have hh : 0 < h := half_pos (meet_pos hd hc)
    have hb : mag h < meet d c := by rw [mag_of_nonneg (Preorder.le_of_lt hh)]; exact half_lt (meet_pos hd hc)
    have h1 := hl' h (ne_of_gt hh) (Preorder.lt_of_lt_of_le hb (meet_le_left d c))
    have h2 := hm' h (ne_of_gt hh) (Preorder.lt_of_lt_of_le hb (meet_le_right d c))
    rw [mag_sub_swap (f h) l] at h1
    have hs := add_lt_add h1 h2
    rw [half_add] at hs
    have bound := mag_add (l-f h) (f h-m)
    rw [sub_add_sub_cancel] at bound
    exact False.elim (lt_irrefl _ (Preorder.lt_of_le_of_lt bound hs))
theorem deriv_unique {f : R → R} {a v w : R}
    (hv : HasDerivAt f a v) (hw : HasDerivAt f a w) : v=w := limit_unique hv hw
theorem deriv_const (c a : R) : HasDerivAt (fun _ => c) a 0 := by
  apply limit_congr (limit_const (0:R))
  intro h _
  simp only [AddCommGroup.sub_self,Field.div_eq_mul_inv,Semiring.zero_mul]
theorem deriv_id (a : R) : HasDerivAt (fun x => x) a 1 := by
  apply limit_congr (limit_const (1:R))
  intro h hn
  rw [Semiring.add_comm a h,AddCommGroup.add_sub_cancel,Field.div_eq_mul_inv,Field.mul_inv_cancel hn]
theorem deriv_add {f g : R → R} {a v w : R}
    (hf : HasDerivAt f a v) (hg : HasDerivAt g a w) :
    HasDerivAt (fun x => f x+g x) a (v+w) := by
  apply limit_congr (limit_add hf hg)
  intro h _
  rw [← add_sub_add,← quotient_add]
theorem deriv_neg {f : R → R} {a v : R} (hf : HasDerivAt f a v) :
    HasDerivAt (fun x => -f x) a (-v) := by
  apply limit_congr (limit_neg hf)
  intro h _
  simp only [Field.div_eq_mul_inv,Ring.sub_eq_add_neg,AddCommGroup.neg_neg,
    ← Ring.neg_mul,AddCommGroup.neg_add]
theorem deriv_sub {f g : R → R} {a v w : R}
    (hf : HasDerivAt f a v) (hg : HasDerivAt g a w) :
    HasDerivAt (fun x => f x-g x) a (v-w) := by
  simpa only [Ring.sub_eq_add_neg] using deriv_add hf (deriv_neg hg)
theorem deriv_continuous {f : R → R} {a v : R} (hf : HasDerivAt f a v) :
    Limit (fun h => f (a+h)) (f a) := by
  have hp := limit_mul hf limit_id
  rw [Semiring.mul_zero] at hp
  have hs := limit_add hp (limit_const (f a))
  rw [AddCommMonoid.zero_add] at hs
  apply limit_congr hs
  intro h hn
  rw [Field.div_mul_cancel hn,AddCommGroup.sub_add_cancel]
theorem deriv_mul {f g : R → R} {a v w : R}
    (hf : HasDerivAt f a v) (hg : HasDerivAt g a w) :
    HasDerivAt (fun x => f x*g x) a (v*g a+f a*w) := by
  apply limit_congr (limit_add (limit_mul hf (deriv_continuous hg))
    (limit_mul (limit_const (f a)) hg))
  intro h _
  exact (quotient_product_sub (f (a+h)) (f a) (g (a+h)) (g a) h).symm

def LocalMax (f : R → R) (a : R) : Prop :=
  ∃ r, 0 < r ∧ ∀ h, mag h < r → f (a+h) ≤ f a
def UnitLocalMax (f : R → R) (a : R) : Prop :=
  ∃ r, 0 < r ∧ ∀ x, 0 ≤ x → x ≤ 1 → mag (x-a) < r → f x ≤ f a

theorem inv_neg_of_neg {x : R} (hx : x < 0) : x⁻¹ < 0 := by
  by_cases hi : 0 ≤ x⁻¹
  · have hm := ConstructiveOrderedField.mul_nonpos_of_nonpos_of_nonneg (Preorder.le_of_lt hx) hi
    rw [Field.mul_inv_cancel (Preorder.ne_of_lt hx)] at hm
    exact False.elim (ConstructiveOrderedField.not_lt_of_le hm OrderedRing.zero_lt_one)
  · exact ConstructiveOrderedField.lt_of_not_le hi

theorem local_max_deriv_zero {f : R → R} {a v : R}
    (hf : HasDerivAt f a v) (hm : LocalMax f a) : v=0 := by
  obtain ⟨r,hr,hm⟩ := hm
  have hv : v ≤ 0 := by
    by_cases hv : v ≤ 0
    · exact hv
    · have vp := ConstructiveOrderedField.lt_of_not_le hv
      obtain ⟨d,hd,hf'⟩ := hf v vp
      let h := half (meet d r)
      have hp : 0 < h := half_pos (meet_pos hd hr)
      have hb : mag h < meet d r := by
        rw [mag_of_nonneg (Preorder.le_of_lt hp)]; exact half_lt (meet_pos hd hr)
      have err := (mag_lt_iff _ _).mp
        (hf' h (ne_of_gt hp) (Preorder.lt_of_lt_of_le hb (meet_le_left d r)))
      have upper : (f (a+h)-f a)/h ≤ 0 := by
        rw [Field.div_eq_mul_inv]
        exact ConstructiveOrderedField.mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos (hm h (Preorder.lt_of_lt_of_le hb (meet_le_right d r))))
          (Preorder.le_of_lt (ConstructiveOrderedField.inv_pos hp))
      have lower := add_lt_left err.1 v
      rw [AddCommGroup.neg_add_cancel,AddCommGroup.sub_add_cancel] at lower
      exact False.elim (ConstructiveOrderedField.not_lt_of_le upper lower)
  have vh : 0 ≤ v := by
    by_cases vh : 0 ≤ v
    · exact vh
    · have vn := ConstructiveOrderedField.lt_of_not_le vh
      obtain ⟨d,hd,hf'⟩ := hf (-v) (neg_pos_iff.mpr vn)
      let t := half (meet d r)
      have tp : 0 < t := half_pos (meet_pos hd hr)
      have hn : -t < 0 := by simpa only [AddCommGroup.neg_zero] using neg_lt_neg tp
      have hb : mag (-t) < meet d r := by
        rw [mag_neg,mag_of_nonneg (Preorder.le_of_lt tp)]; exact half_lt (meet_pos hd hr)
      have err := (mag_lt_iff _ _).mp
        (hf' (-t) (Preorder.ne_of_lt hn) (Preorder.lt_of_lt_of_le hb (meet_le_left d r)))
      have lower : 0 ≤ (f (a+(-t))-f a)/(-t) := by
        rw [Field.div_eq_mul_inv]
        exact ConstructiveOrderedField.mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos (hm (-t) (Preorder.lt_of_lt_of_le hb (meet_le_right d r))))
          (Preorder.le_of_lt (inv_neg_of_neg hn))
      have upper := add_lt_left err.2 v
      rw [AddCommGroup.sub_add_cancel,AddCommGroup.neg_add_cancel] at upper
      exact False.elim (ConstructiveOrderedField.not_lt_of_le lower upper)
  exact le_antisymm hv vh

theorem interior_local_max {f : R → R} {a : R}
    (ha : 0 < a) (ha1 : a < 1) (hm : UnitLocalMax f a) : LocalMax f a := by
  obtain ⟨r,hr,hm⟩ := hm
  have hp : 0 < 1-a := sub_pos_iff.mpr ha1
  refine ⟨meet r (meet a (1-a)),meet_pos hr (meet_pos ha hp),fun h hh => ?_⟩
  have hrest := Preorder.lt_of_lt_of_le hh (meet_le_right r _)
  have hab := (mag_lt_iff _ _).mp (Preorder.lt_of_lt_of_le hrest (meet_le_left a (1-a)))
  have h1b := (mag_lt_iff _ _).mp (Preorder.lt_of_lt_of_le hrest (meet_le_right a (1-a)))
  have hlow : 0 < a+h := by
    have he := add_lt_right a hab.1
    simpa only [AddCommGroup.add_neg_cancel] using he
  have hupp : a+h < 1 := by
    have he := add_lt_left h1b.2 a
    rw [AddCommGroup.sub_add_cancel,Semiring.add_comm h a] at he
    exact he
  apply hm (a+h) (Preorder.le_of_lt hlow) (Preorder.le_of_lt hupp)
  rw [Semiring.add_comm a h,AddCommGroup.add_sub_cancel]
  exact Preorder.lt_of_lt_of_le hh (meet_le_left r _)

theorem interior_max_deriv_zero {f : R → R} {a v : R}
    (ha : 0 < a) (ha1 : a < 1) (hf : HasDerivAt f a v)
    (hm : UnitLocalMax f a) : v=0 :=
  local_max_deriv_zero hf (interior_local_max ha ha1 hm)

#print axioms meet_pos
#print axioms meet_le_left
#print axioms meet_le_right
#print axioms mag_nonneg
#print axioms le_mag
#print axioms neg_le_mag
#print axioms mag_le
#print axioms mag_zero
#print axioms mag_of_nonneg
#print axioms mag_neg
#print axioms mag_add
#print axioms mag_sub_swap
#print axioms mag_sub_bound
#print axioms mag_mul
#print axioms mag_lt_iff
#print axioms mag_pos
#print axioms two_pos
#print axioms half_pos
#print axioms half_add
#print axioms half_lt
#print axioms positive_div
#print axioms bounded_mul
#print axioms limit_congr
#print axioms limit_const
#print axioms limit_id
#print axioms limit_add
#print axioms limit_neg
#print axioms limit_sub
#print axioms mag_plus_one_pos
#print axioms mag_le_plus_one
#print axioms limit_mul
#print axioms limit_unique
#print axioms deriv_unique
#print axioms deriv_const
#print axioms deriv_id
#print axioms deriv_add
#print axioms deriv_neg
#print axioms deriv_sub
#print axioms deriv_continuous
#print axioms deriv_mul
#print axioms inv_neg_of_neg
#print axioms local_max_deriv_zero
#print axioms interior_local_max
#print axioms interior_max_deriv_zero

end WitnessedDifference.LocalCalculus
