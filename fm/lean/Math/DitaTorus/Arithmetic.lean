import DitaTorus.Boxes

namespace DitaTorus
open Std Lean.Grind
set_option linter.unusedSectionVars false
attribute [local instance] Ring.intCast

variable {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F] [LawfulOrderLT F]
  [OrderedRing F] [DecidableEq F]

/-- Constructive ordered-ring lemmas. The proof uses comparisons of the given scalars. -/
theorem strictOfLeNe {a b : F} (h : a ≤ b) (hn : a ≠ b) : a < b :=
  lt_iff_le_and_not_ge.mpr ⟨h, fun k => hn (Std.le_antisymm h k)⟩

theorem castStep (i : Int) : (i : F) < ((i+1:Int) : F) := by
  rw [Ring.intCast_add, Ring.intCast_one, AddCommMonoid.add_comm (i:F) 1]
  simpa only [AddCommMonoid.zero_add] using
    (OrderedAdd.add_lt_left (OrderedRing.zero_lt_one (R := F)) (i:F))

theorem castShift (a : Int) (n : Nat) : (a : F) ≤ ((a + (n:Int) : Int) : F) := by
  induction n with
  | zero => simpa only [Int.ofNat_zero, Int.add_zero] using Std.le_refl (a:F)
  | succ n ih =>
    have e : a + ((n+1:Nat):Int) = (a+(n:Int))+1 := by omega
    rw [e]
    exact Std.le_trans ih (Std.le_of_lt (castStep _))

theorem castLe {a b : Int} (h : a ≤ b) : (a : F) ≤ (b : F) := by
  obtain ⟨n, rfl⟩ := Int.le.dest h
  exact castShift a n

theorem castLt {a b : Int} (h : a < b) : (a : F) < (b : F) :=
  Std.lt_of_lt_of_le (castStep a) (castLe (Int.lt_iff_add_one_le.mp h))

theorem negRev {a b : F} (h : a ≤ b) : -b ≤ -a := by
  calc
    -b = a + (-a + -b) := by rw [← AddCommMonoid.add_assoc, AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]
    _ ≤ b + (-a + -b) := OrderedAdd.add_le_left h _
    _ = -a := by rw [AddCommMonoid.add_comm (-a) (-b), ← AddCommMonoid.add_assoc, AddCommGroup.add_neg_cancel, AddCommMonoid.zero_add]

theorem plusMono {a b c d : F} (h : a ≤ b) (k : c ≤ d) : a+c ≤ b+d :=
  Std.le_trans (OrderedAdd.add_le_left h c) (by simpa only [AddCommMonoid.add_comm b] using OrderedAdd.add_le_left k b)

theorem mulMono {a b c : F} (h : a ≤ b) (k : 0 ≤ c) : a*c ≤ b*c := by
  by_cases hab : a=b
  · subst b; exact Std.le_refl _
  by_cases hc : (0:F)=c
  · subst c; simp only [Semiring.mul_zero]; exact Std.le_refl _
  exact Std.le_of_lt (OrderedRing.mul_lt_mul_of_pos_right (strictOfLeNe h hab) (strictOfLeNe k hc))

theorem mulAnti {a b c : F} (h : a ≤ b) (k : c ≤ 0) : b*c ≤ a*c := by
  have hc : 0 ≤ -c := by simpa only [AddCommGroup.neg_zero] using negRev k
  have m := negRev (mulMono h hc)
  simpa only [Ring.mul_neg, AddCommGroup.neg_neg] using m

theorem sqMono {a b : F} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b :=
  Std.le_trans (mulMono hab ha) (by
    rw [CommSemiring.mul_comm b a]
    exact mulMono hab (Std.le_trans ha hab))

theorem negSquare (a : F) : -a * -a = a*a := by rw [Ring.neg_mul, Ring.mul_neg, AddCommGroup.neg_neg]

def Span.Has (s : Span) (x : F) : Prop := (s.lo:F) ≤ x ∧ x ≤ (s.hi:F)
structure Pair (F : Type) where
  re : F
  im : F
  deriving DecidableEq
def Rect.Has (b : Rect) (z : Pair F) : Prop := b.re.Has z.re ∧ b.im.Has z.im
def Pair.plus (a b : Pair F) : Pair F := ⟨a.re+b.re,a.im+b.im⟩
def Pair.times (a b : Pair F) : Pair F := ⟨a.re*b.re + -(a.im*b.im),a.re*b.im+a.im*b.re⟩
def Pair.normSq (a : Pair F) : F := a.re*a.re+a.im*a.im

theorem Span.plus_has {a b : Span} {x y : F} (hx : a.Has x) (hy : b.Has y) :
    (a.plus b).Has (x+y) := by
  simp only [Has,plus,Ring.intCast_add]
  exact ⟨plusMono hx.1 hy.1, plusMono hx.2 hy.2⟩

theorem Span.neg_has {a : Span} {x : F} (hx : a.Has x) : a.neg.Has (-x) := by
  simp only [Has,neg,Ring.intCast_neg]
  exact ⟨negRev hx.2, negRev hx.1⟩

private theorem lowerProd {l u x k d : F} (hl : l ≤ x) (hu : x ≤ u)
    (ha : d ≤ l*k) (hb : d ≤ u*k) : d ≤ x*k := by
  cases Std.le_total (a := (0:F)) (b := k) with
  | inl h => exact Std.le_trans ha (mulMono hl h)
  | inr h => exact Std.le_trans hb (mulAnti hu h)

private theorem upperProd {l u x k d : F} (hl : l ≤ x) (hu : x ≤ u)
    (ha : l*k ≤ d) (hb : u*k ≤ d) : x*k ≤ d := by
  cases Std.le_total (a := (0:F)) (b := k) with
  | inl h => exact Std.le_trans (mulMono hu h) hb
  | inr h => exact Std.le_trans (mulAnti hl h) ha

theorem Span.times_has {a b : Span} {x y : F} (hx : a.Has x) (hy : b.Has y) :
    (a.times b).Has (x*y) := by
  constructor
  · apply lowerProd hx.1 hx.2 <;> rw [CommSemiring.mul_comm _ y] <;> apply lowerProd hy.1 hy.2
    all_goals rw [CommSemiring.mul_comm, ← Ring.intCast_mul]; apply castLe; simp only [times]; omega
  · apply upperProd hx.1 hx.2 <;> rw [CommSemiring.mul_comm _ y] <;> apply upperProd hy.1 hy.2
    all_goals rw [CommSemiring.mul_comm, ← Ring.intCast_mul]; apply castLe; simp only [times]; omega

theorem Span.square_has {a : Span} {x : F} (hx : a.Has x) : a.square.Has (x*x) := by
  let n := max 0 (max a.lo (-a.hi))
  let f := max (-a.lo) a.hi
  have hn : (0:F) ≤ (n:F) := by rw [← Ring.intCast_zero]; apply castLe; dsimp [n]; omega
  have aux (t : F) (h0 : 0 ≤ t) (h1 : (a.lo:F) ≤ t) (h2 : - (a.hi:F) ≤ t)
      (h3 : t ≤ (f:F)) : a.square.Has (t*t) := by
    have h4 : (n:F) ≤ t := by
      rcases Int.le_total a.lo (-a.hi) with h|h
      · dsimp [n]; rw [Int.max_eq_right h]
        rcases Int.le_total 0 (-a.hi) with g|g
        · rw [Int.max_eq_right g, Ring.intCast_neg]; exact h2
        · rw [Int.max_eq_left g, Ring.intCast_zero]; exact h0
      · dsimp [n]; rw [Int.max_eq_left h]
        rcases Int.le_total 0 a.lo with g|g
        · rw [Int.max_eq_right g]; exact h1
        · rw [Int.max_eq_left g,Ring.intCast_zero]; exact h0
    change ((n*n:Int):F) ≤ t*t ∧ t*t ≤ ((f*f:Int):F)
    simp only [Ring.intCast_mul]
    exact ⟨sqMono hn h4,sqMono h0 h3⟩
  cases Std.le_total (a := (0:F)) (b := x) with
  | inl h =>
    have negx : -x ≤ 0 := by simpa only [AddCommGroup.neg_zero] using negRev h
    exact aux x h hx.1 (Std.le_trans (negRev hx.2) (Std.le_trans negx h))
      (Std.le_trans hx.2 (castLe (by dsimp [f]; omega)))
  | inr h =>
    have negx : 0 ≤ -x := by simpa only [AddCommGroup.neg_zero] using negRev h
    rw [← negSquare x]
    apply aux (-x) negx (Std.le_trans hx.1 (Std.le_trans h negx)) (negRev hx.2)
    have cap : ((-a.lo:Int):F) ≤ (f:F) := castLe (by dsimp [f]; omega)
    rw [Ring.intCast_neg] at cap
    exact Std.le_trans (negRev hx.1) cap

theorem Rect.plus_has {a b : Rect} {x y : Pair F} (hx : a.Has x) (hy : b.Has y) :
    (a.plus b).Has (x.plus y) := ⟨Span.plus_has hx.1 hy.1,Span.plus_has hx.2 hy.2⟩
theorem Rect.times_has {a b : Rect} {x y : Pair F} (hx : a.Has x) (hy : b.Has y) :
    (a.times b).Has (x.times y) :=
  ⟨Span.plus_has (Span.times_has hx.1 hy.1) (Span.neg_has (Span.times_has hx.2 hy.2)),
   Span.plus_has (Span.times_has hx.1 hy.2) (Span.times_has hx.2 hy.1)⟩
theorem Rect.norm_has {b : Rect} {x : Pair F} (hx : b.Has x) : b.normSq.Has x.normSq :=
  Span.plus_has (Span.square_has hx.1) (Span.square_has hx.2)
theorem Span.misses_sound {s : Span} {x : F} {l h : Int} (hm : s.misses l h = true)
    (hx : s.Has x) : ¬ (Span.mk l h).Has x := by
  simp only [misses,Bool.or_eq_true,decide_eq_true_eq] at hm
  intro target
  cases hm with
  | inl m => exact Std.not_lt_of_ge (Std.le_trans target.1 hx.2) (castLt m)
  | inr m => exact Std.not_lt_of_ge (Std.le_trans hx.1 target.2) (castLt m)
end DitaTorus
