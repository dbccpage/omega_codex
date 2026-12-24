import Std

namespace DitaTorus

/-- Closed real interval with integer endpoints. All scales are explicit in the theorem. -/
structure Span where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

structure Rect where
  re : Span
  im : Span
  deriving Repr, DecidableEq

def Span.plus (a b : Span) : Span := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Span.neg (a : Span) : Span := ⟨-a.hi, -a.lo⟩
def Span.times (a b : Span) : Span :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let s := a.hi*b.hi
  ⟨min (min p q) (min r s), max (max p q) (max r s)⟩
def Span.square (a : Span) : Span :=
  let near := max 0 (max a.lo (-a.hi))
  let far := max (-a.lo) a.hi
  ⟨near*near, far*far⟩
def Span.misses (a : Span) (lo hi : Int) : Bool := a.hi < lo || hi < a.lo
def Rect.plus (a b : Rect) : Rect := ⟨a.re.plus b.re, a.im.plus b.im⟩
def Rect.times (a b : Rect) : Rect :=
  ⟨(a.re.times b.re).plus (a.im.times b.im).neg,
   (a.re.times b.im).plus (a.im.times b.re)⟩
def Rect.normSq (a : Rect) : Span := a.re.square.plus a.im.square

/-- The coefficient is conjugated. Phase indices count twelfths of a turn. -/
def cosBox (phase : Nat) : Span :=
  match phase % 12 with
  | 0 => ⟨1000,1000⟩ | 1 | 11 => ⟨866,867⟩ | 2 | 10 => ⟨500,500⟩
  | 3 | 9 => ⟨0,0⟩ | 4 | 8 => ⟨-500,-500⟩ | 5 | 7 => ⟨-867,-866⟩
  | _ => ⟨-1000,-1000⟩
def Span.pad (s : Span) : Span := ⟨s.lo-3,s.hi+3⟩
def coeff (phase : Nat) : Rect := ⟨(cosBox phase).pad, (cosBox (phase+9)).pad⟩

/-- Column phases of I, F₆(16,16), Y₂ ⊗ Q₁ after dropping I and conjugating.
    F₆'s minus block uses the chirp −j² and its plus block uses no chirp. -/
def phase (col row : Nat) : Nat :=
  let j := row % 3
  let t := row / 3
  let m := col % 3
  let f := 8*j*m
  (if col < 3 then f else if col < 6 then f+4*j*j+6*t
   else if col < 9 then f+8*j*j+9*t else f+8*j*j+3*t) % 12

structure Five (α : Type) where
  a : α
  b : α
  c : α
  d : α
  e : α

inductive Slot | a | b | c | d | e deriving DecidableEq, Repr

def Five.get (v : Five α) : Slot → α
  | .a => v.a | .b => v.b | .c => v.c | .d => v.d | .e => v.e
def Five.put (v : Five α) : Slot → α → Five α
  | .a, x => {v with a := x} | .b, x => {v with b := x} | .c, x => {v with c := x}
  | .d, x => {v with d := x} | .e, x => {v with e := x}
def Five.map (f : α → β) (v : Five α) : Five β := ⟨f v.a,f v.b,f v.c,f v.d,f v.e⟩

def fixed : Rect := ⟨⟨1000,1000⟩,⟨0,0⟩⟩
def circle : Rect := ⟨⟨-1000,1000⟩,⟨-1000,1000⟩⟩
def off (v : Rect) := v.normSq.misses 1000000 1000000

/-- The two cuts forming a smaller interval discard closed rectangles only if their
    squared radii miss 1000². The midpoint itself belongs to both half boxes. -/
def trimOK (raw small : Rect) : Bool :=
  (small.re.lo ≤ raw.re.lo || off ⟨⟨raw.re.lo, small.re.lo⟩,raw.im⟩) &&
  (raw.re.hi ≤ small.re.hi || off ⟨⟨small.re.hi,raw.re.hi⟩,raw.im⟩) &&
  (small.im.lo ≤ raw.im.lo || off ⟨raw.re,⟨raw.im.lo,small.im.lo⟩⟩) &&
  (raw.im.hi ≤ small.im.hi || off ⟨raw.re,⟨small.im.hi,raw.im.hi⟩⟩)
def half (p : Rect) (vertical right : Bool) (cut : Int) : Rect :=
  let side (s : Span) := if right then {s with lo := cut} else {s with hi := cut}
  if vertical then {p with re := side p.re} else {p with im := side p.im}

/-- The twelve outward products for this arc are checked once and reused at leaves. -/
structure Frame where
  box : Rect
  product : Nat → Rect
def Frame.good (f : Frame) := (List.range 12).all fun j =>
  decide (f.product j = (coeff j).times f.box)

inductive Arc
  | tip (f : Frame)
  | fork (f : Frame) (vertical : Bool) (cut : Int) (left right : Arc)
def Arc.frame : Arc → Frame | .tip f | .fork f .. => f
def Arc.box (a : Arc) : Rect := a.frame.box
def Arc.good : Arc → Bool
  | .tip f => f.good
  | .fork f v k l r =>
    f.good && trimOK (half f.box v false k) l.box && trimOK (half f.box v true k) r.box && l.good && r.good

inductive Plan | hit (column : Nat) | split (slot : Slot) (left right : Plan)

def imageBox (j : Nat) (v : Five Arc) : Rect :=
  ((((((coeff 0).times fixed).plus (v.a.frame.product (phase j 1))).plus
      (v.b.frame.product (phase j 2))).plus (v.c.frame.product (phase j 3))).plus
      (v.d.frame.product (phase j 4))).plus (v.e.frame.product (phase j 5))

-- The integer interval [6·10¹² − 36·10¹²/40000, 6·10¹² + 36·10¹²/40000].
def gapLow : Int := 5999100000000
def gapHigh : Int := 6000900000000

def check : Plan → Five Arc → Bool
  | .hit j, v => j < 12 && (imageBox j v).normSq.misses gapLow gapHigh
  | .split s l r, v => match v.get s with
    | .tip _ => false
    | .fork _ _ _ a b => check l (v.put s a) && check r (v.put s b)

/-- A checked subtree or the two checked halves of a larger region. -/
inductive Certified : Five Arc → Prop
  | checked {v} (p : Plan) (h : check p v = true) : Certified v
  | split {v} (s : Slot) {f axis k a b} (h : v.get s = .fork f axis k a b)
    (left : Certified (v.put s a)) (right : Certified (v.put s b)) : Certified v

end DitaTorus
