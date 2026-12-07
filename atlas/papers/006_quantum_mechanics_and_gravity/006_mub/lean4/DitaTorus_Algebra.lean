import DitaTorus_Soundness

namespace DitaTorus
open Std Lean.Grind
attribute [local instance] Ring.intCast

section Algebra
variable {F : Type} [CommRing F]
local instance : Std.Associative (· + · : F → F → F) := ⟨AddCommMonoid.add_assoc⟩
local instance : Std.Commutative (· + · : F → F → F) := ⟨AddCommMonoid.add_comm⟩
local instance : Std.Associative (· * · : F → F → F) := ⟨Semiring.mul_assoc⟩
local instance : Std.Commutative (· * · : F → F → F) := ⟨CommSemiring.mul_comm⟩

local macro "expand_terms" : tactic => `(tactic|
  simp only [Semiring.left_distrib, Semiring.right_distrib, Ring.neg_mul, Ring.mul_neg,
    AddCommGroup.neg_add, AddCommGroup.neg_neg, Semiring.zero_mul, Semiring.mul_zero,
    AddCommMonoid.zero_add, AddCommMonoid.add_zero, Semiring.one_mul,Semiring.mul_one])

def Pair.conj (a : Pair F) : Pair F := ⟨a.re,-a.im⟩
def Pair.scale (s : F) (a : Pair F) : Pair F := ⟨s*a.re,s*a.im⟩
def orient (mirror : Bool) (z : Pair F) := if mirror then z.conj else z

theorem Pair.mul_assoc (a b c : Pair F) : (a.times b).times c = a.times (b.times c) := by
  cases a; cases b; cases c; simp only [times]; congr 1 <;> expand_terms <;>
    simp only [CommSemiring.mul_left_comm,CommSemiring.mul_comm,
      AddCommMonoid.add_assoc,AddCommMonoid.add_left_comm,AddCommMonoid.add_comm]
theorem Pair.mul_comm (a b : Pair F) : a.times b = b.times a := by
  cases a; cases b; simp only [times]; congr 1 <;> ac_rfl
theorem Pair.mul_plus (a b c : Pair F) : a.times (b.plus c) = (a.times b).plus (a.times c) := by
  cases a; cases b; cases c; simp only [times,plus]; congr 1 <;> expand_terms <;> ac_nf0 <;> ac_rfl
theorem Pair.scale_plus (s : F) (a b : Pair F) :
    (a.plus b).scale s = (a.scale s).plus (b.scale s) := by
  cases a; cases b; simp only [scale,plus,Semiring.left_distrib]
theorem Pair.scale_times (s : F) (a b : Pair F) : (a.scale s).times b = (a.times b).scale s := by
  cases a; cases b; simp only [scale,times]; congr 1 <;> expand_terms <;> ac_nf0 <;> ac_rfl

theorem Pair.times_scale (s : F) (a b : Pair F) : a.times (b.scale s) = (a.times b).scale s := by
  rw [mul_comm a, scale_times, mul_comm b]

theorem norm_product (a b c d : F) :
    (a*c + -(b*d))*(a*c + -(b*d))+(a*d+b*c)*(a*d+b*c) = (a*a+b*b)*(c*c+d*d) := by
  calc _ = (a*a+b*b)*(c*c+d*d) + ((a*b*c*d + -(a*b*c*d)) + (a*b*c*d + -(a*b*c*d))) := by
              expand_terms; ac_nf0; ac_rfl
       _ = _ := by rw [AddCommGroup.add_neg_cancel, AddCommMonoid.add_zero, AddCommMonoid.add_zero]

theorem Pair.norm_times (a b : Pair F) : (a.times b).normSq = a.normSq*b.normSq :=
  norm_product a.re a.im b.re b.im
theorem Pair.norm_scale (s : F) (a : Pair F) : (a.scale s).normSq = (s*s)*a.normSq := by
  simp only [scale,normSq,Semiring.left_distrib]; ac_rfl
theorem Pair.norm_conj (a : Pair F) : a.conj.normSq = a.normSq := by
  simp only [normSq,conj,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg]
theorem Pair.conj_self (a : Pair F) : a.conj.times a = ⟨a.normSq,0⟩ := by
  simp only [times,conj,normSq,Ring.neg_mul,AddCommGroup.neg_neg,CommSemiring.mul_comm a.im a.re,
    AddCommGroup.add_neg_cancel]
theorem Pair.conj_times (a b : Pair F) : (a.times b).conj = a.conj.times b.conj := by
  simp only [conj,times,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,AddCommGroup.neg_add]
theorem Pair.conj_plus (a b : Pair F) : (a.plus b).conj = a.conj.plus b.conj := by
  simp only [conj,plus,AddCommGroup.neg_add]
theorem Pair.conj_scale (s : F) (a : Pair F) : (a.scale s).conj = a.conj.scale s := by
  simp only [conj,scale,Ring.mul_neg]

theorem orient_times (m : Bool) (a b : Pair F) : orient m (a.times b) = (orient m a).times (orient m b) := by
  cases m <;> first | rfl | exact Pair.conj_times _ _
theorem orient_plus (m : Bool) (a b : Pair F) : orient m (a.plus b) = (orient m a).plus (orient m b) := by
  cases m <;> first | rfl | exact Pair.conj_plus _ _
theorem orient_scale (m : Bool) (s : F) (a : Pair F) : orient m (a.scale s) = (orient m a).scale s := by
  cases m <;> first | rfl | exact Pair.conj_scale _ _
theorem orient_norm (m : Bool) (z : Pair F) : (orient m z).normSq = z.normSq := by
  cases m <;> first | rfl | exact Pair.norm_conj _

/-- Hermitian overlaps use conjugated entries as their first argument. -/
def dot (c v : Nat → Pair F) : Pair F :=
  ((((((c 0).times (v 0)).plus ((c 1).times (v 1))).plus ((c 2).times (v 2))).plus
      ((c 3).times (v 3))).plus ((c 4).times (v 4))).plus ((c 5).times (v 5))
def tailFive (v : Nat → α) : Five α := ⟨v 1,v 2,v 3,v 4,v 5⟩

theorem orient_dot (m : Bool) (c v : Nat → Pair F) :
    dot (fun k => orient m (c k)) (fun k => orient m (v k)) = orient m (dot c v) := by
  simp only [dot,orient_plus,orient_times]

theorem scaled_dot (s : F) (g : Pair F) (c v : Nat → Pair F) :
    dot (fun k => (c k).scale s) (fun k => g.times (v k)) = (g.times (dot c v)).scale s := by
  have swap (a b : Pair F) : a.times (g.times b) = g.times (a.times b) := by
    rw [← Pair.mul_assoc, Pair.mul_comm a g, Pair.mul_assoc]
  simp only [dot,Pair.mul_plus,Pair.scale_plus,Pair.scale_times,swap,Pair.times_scale]

/-- A column has normalization r = 1/√6. This identity cancels two occurrences of r. -/
theorem cancel_six (r : F) (hr : ((6:Int):F)*(r*r)=1) (n : Int) :
    ((6*n:Int):F)*(r*r) = (n:F) := by
  rw [Ring.intCast_mul]
  calc _ = (n:F)*(((6:Int):F)*(r*r)) := by ac_rfl
       _ = _ := by rw [hr,Semiring.mul_one]

theorem gain_square (r : F) (hr : ((6:Int):F)*(r*r)=1) (a n : Int)
    (h : a*a = 6*n) : (((a:F)*r)*((a:F)*r)) = (n:F) := by
  calc _ = ((a:F)*(a:F))*(r*r) := by ac_rfl
       _ = _ := by rw [← Ring.intCast_mul,h,cancel_six r hr]

end Algebra

section Bounds
set_option linter.unusedSectionVars false
variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
  [OrderedRing F] [DecidableEq F]

theorem nonnegMul {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b := by
  simpa only [Semiring.zero_mul] using mulMono ha hb
theorem nonnegSquare (a : F) : 0 ≤ a*a := by
  rcases Std.le_total (a:=(0:F)) (b:=a) with h|h
  · exact nonnegMul h h
  · have k : 0 ≤ -a := by simpa only [AddCommGroup.neg_zero] using negRev h
    rw [← negSquare]; exact nonnegMul k k

theorem le_of_square {a b : F} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  rcases Std.le_total (a:=a) (b:=b) with yes|no
  · exact yes
  by_cases e : b=a
  · exact e ▸ Std.le_refl _
  have lt := strictOfLeNe no e
  have p := OrderedRing.mul_lt_mul_of_pos_right lt (Std.lt_of_le_of_lt hb lt)
  have m := mulMono no hb
  rw [CommSemiring.mul_comm a b] at m
  exact False.elim (Std.not_lt_of_ge h (Std.lt_of_le_of_lt m p))

theorem pos_cast (n : Int) (h : 0 ≤ n) : (0:F) ≤ (n:F) := by
  rw [← Ring.intCast_zero]; exact castLe h

theorem component_bounds {x y : F} (hu : x*x+y*y=((1000000:Int):F)) :
    (Span.mk (-1000) 1000).Has x := by
  have h : x*x ≤ ((1000:Int):F)*((1000:Int):F) := by
    rw [← Ring.intCast_mul]; change x*x ≤ ((1000000:Int):F)
    rw [← hu]; simpa only [AddCommMonoid.add_zero] using plusMono (Std.le_refl (x*x)) (nonnegSquare y)
  have pos := pos_cast (F:=F) 1000 (by decide)
  have low := negRev (le_of_square (a := -x) pos (by rw [negSquare]; exact h))
  exact ⟨by simpa only [Ring.intCast_neg,AddCommGroup.neg_neg] using low,le_of_square pos h⟩

theorem circle_has {z : Pair F} (hu : z.normSq = ((1000000:Int):F)) : circle.Has z :=
  ⟨component_bounds hu,component_bounds (by rw [AddCommMonoid.add_comm]; exact hu)⟩

end Bounds
end DitaTorus
