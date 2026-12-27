import AlephCore.«1.0.Core»

/-! Rounds 4–5. All weights are integer numerators. Clearing a common
denominator covers finite rational mixtures. No complex Hilbert-space
or field reconstruction is claimed. AuthorityEffect: None. -/
namespace AlephCore.ContextualBounds
set_option autoImplicit false

def sq (x : Int) := x*x

theorem sq_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have q := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at q
    exact q

-- A rational joint law is a weighted list of predetermined responses.
abbrev Row := Bool × Bool × Bool × Bool
def win (x y a b : Bool) : Nat := if (a ^^ b) = (x && y) then 1 else 0

def wins (r : Row) : Nat :=
  let (a,b,c,d) := r
  win false false a c + win false true a d + win true false b c + win true true b d

theorem classicalBound (r : Row) : wins r ≤ 3 := by
  obtain ⟨a,b,c,d⟩ := r
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {α : Type}
def weighted (f : α → Nat) : List (Nat × α) → Nat
  | [] => 0
  | (w,a)::xs => w * f a + weighted f xs

def mass (xs : List (Nat × α)) := weighted (fun _ => 1) xs

theorem bound (f : α → Nat) (k : Nat) (h : ∀ a, f a ≤ k) (xs : List (Nat × α)) :
    weighted f xs ≤ mass xs * k := by
  unfold mass
  induction xs with
  | nil => simp [weighted]
  | cons p xs ih =>
    obtain ⟨w,a⟩ := p
    simp only [weighted, Nat.mul_one, Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left w (h a)) ih

-- Four probabilities per context, each with denominator 100.
def corr (x y : Bool) : Int :=
  if x then (if y then -15 else 20) else (if y then 20 else 15)
def pr (x y : Bool) : Int := if x && y then -25 else 25
def cell (e : Bool → Bool → Int) (x y a b : Bool) :=
  25 + if a = b then e x y else -(e x y)

def localLaw (e : Bool → Bool → Int) : Prop :=
  ∀ x y a b, 0 ≤ cell e x y a b ∧
    cell e x y a false + cell e x y a true = 50 ∧
    cell e x y false b + cell e x y true b = 50

def score (e : Bool → Bool → Int) := e false false + e false true + e true false - e true true

def winTotal (e : Bool → Bool → Int) : Int :=
  2 * (cell e false false false false + cell e false true false false +
    cell e true false false false + cell e true true false true)

theorem tables : localLaw corr ∧ localLaw pr ∧ score corr = 70 ∧ score pr = 100 ∧
    winTotal corr = 340 ∧ winTotal pr = 400 ∧ sq (score pr) > 8 * sq 25 := by
  unfold localLaw
  decide

-- Any joint realization must in particular reproduce the sum of the four
-- winning event probabilities. Positivity of total mass is essential.
theorem noJoint (xs : List (Nat × Row)) (pos : 0 < mass xs)
    (e : Bool → Bool → Int) (high : winTotal e > 300) :
    100 * (weighted wins xs : Int) ≠ winTotal e * (mass xs : Int) := by
  have h := bound wins 3 classicalBound xs
  have k : 0 < (winTotal e - 300) * (mass xs : Int) :=
    Int.mul_pos (by omega) (by omega)
  rw [Int.sub_mul] at k
  omega

-- Push the same joint list to each context before testing compatibility.
def event (x y : Bool) (r : Row) :=
  win x y (if x then r.2.1 else r.1) (if y then r.2.2.2 else r.2.2.1)

def compatible (xs : List (Nat × Row)) (e : Bool → Bool → Int) : Prop :=
  ∀ x y, 100 * (weighted (event x y) xs : Int) =
    2 * cell e x y false (x && y) * (mass xs : Int)

theorem splitWins (xs : List (Nat × Row)) :
    weighted wins xs = weighted (event false false) xs + weighted (event false true) xs +
      weighted (event true false) xs + weighted (event true true) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨w,a,b,c,d⟩ := p
    simp only [weighted, ih]
    simp [wins, event, Nat.mul_add]
    omega

theorem incompatible (xs : List (Nat × Row)) (pos : 0 < mass xs)
    (e : Bool → Bool → Int) (high : winTotal e > 300) : ¬ compatible xs e := by
  intro h
  apply noJoint xs pos e high
  rw [splitWins]
  have h00 := h false false
  have h01 := h false true
  have h10 := h true false
  have h11 := h true true
  simp only [Bool.false_and, Bool.true_and] at h00 h01 h10 h11
  have lin (a b c d n : Int) :
      2 * (a+b+c+d) * n = 2*a*n + 2*b*n + 2*c*n + 2*d*n := by grind
  unfold winTotal
  rw [lin]
  omega

theorem noPositiveJoint (xs : List (Nat × Row)) (pos : 0 < mass xs) :
    ¬ compatible xs corr ∧ ¬ compatible xs pr :=
  ⟨incompatible xs pos corr (by decide), incompatible xs pos pr (by decide)⟩

abbrev Vec := Int × Int
def dot (a b : Vec) := a.1*b.1 + a.2*b.2
def left (x : Bool) : Vec := if x then (0,5) else (5,0)
def right (y : Bool) : Vec := if y then (4,-3) else (3,4)

theorem readouts : ∀ x y : Bool, dot (left x) (left x) = 25 ∧
    dot (right y) (right y) = 25 ∧ dot (left x) (right y) = corr x y := by decide

theorem polarization (u v : Vec) :
    sq (u.1+v.1) + sq (u.2+v.2) - sq (u.1-v.1) - sq (u.2-v.2) = 4*dot u v := by
  unfold sq dot
  grind

-- Supply the two Cauchy bounds and the parallelogram budget in one scale.
theorem tsirelson (p q u v n : Int) (hp : sq p ≤ u) (hq : sq q ≤ v)
    (par : u + v = 4 * sq n) : sq (p+q) ≤ 8 * sq n := by
  have h : sq (p+q) + sq (p-q) = 2 * (sq p + sq q) := by unfold sq; grind
  have := sq_nonneg (p-q)
  omega

theorem sharpTest : sq (score corr) ≤ 8 * sq 25 :=
  tsirelson 35 35 1250 1250 25 (by decide) (by decide) (by decide)

-- Real bipartite tomography control. The skew factor J contracts to zero
-- on symmetric local probes, whereas its imaginary multiple is Hermitian.
def skew (upper lower : Int) := upper-lower
theorem realBlind (a b : Int) : skew a a * skew b b = 0 ∧ skew 1 (-1) = 2 := by
  simp [skew]

namespace Process

-- W20 = 5I + 3 IZZI + 4 ZIXZ. Fix AI,AO,BO, vary BI.
-- Eight independent 2x2 blocks. The form below is twice a square.
def block (ao phase : Bool) (u v : Int) : Int :=
  (if ao then 2 else 8)*sq u + (if phase then -8 else 8)*u*v +
    (if ao then 8 else 2)*sq v

theorem gram (ao phase : Bool) (u v : Int) :
    block ao phase u v =
      2 * sq ((if ao then 1 else 2)*u +
        (if phase then -1 else 1)*(if ao then 2 else 1)*v) := by
  cases ao <;> cases phase <;> simp [block, sq] <;> grind

theorem positive (ao phase : Bool) (u v : Int) : 0 ≤ block ao phase u v := by
  rw [gram]
  exact Int.mul_nonneg (by decide) (sq_nonneg _)

abbrev Choi := Bool → Bool → Bool → Bool → Int
def tp (m : Choi) (s : Int) : Prop :=
  ∀ i j, m i false j false + m i true j true = if i = j then s else 0
def tr (m : Choi) (i : Bool) := m i false i false + m i true i true
def zz (m : Choi) := m false false false false - m false true false true -
    m true false true false + m true true true true
def iz (m : Choi) := m false false false false - m false true false true +
    m true false true false - m true true true true
def xz (m : Choi) := m false false true false + m true false false false -
    m false true true true - m true true false true

-- Pauli contraction with an arbitrary pair of local Choi matrices.
def contract (a b : Choi) :=
  5 * (tr a false + tr a true) * (tr b false + tr b true) +
  3 * iz a * (tr b false - tr b true) + 4 * (tr a false - tr a true) * xz b

theorem normalize (a b : Choi) (s t : Int) (ha : tp a s) (hb : tp b t) :
    contract a b = 20*s*t := by
  have ea (i) : tr a i = s := by simpa [tr] using ha i i
  have eb (i) : tr b i = t := by simpa [tr] using hb i i
  unfold contract
  simp only [ea, eb]
  grind

-- Negative control 5(I + ZZZZ), scaled by 20, on dephasing copy/NOT.
def wire (flip : Bool) : Choi := fun i o j p =>
  if i = j ∧ o = p ∧ o = (i ^^ flip) then 1 else 0

theorem forbidden : tp (wire false) 1 ∧ tp (wire true) 1 ∧
    20 + 5 * zz (wire false) * zz (wire true) = 0 := by
  unfold tp
  decide

-- With uniform independent bits, the earlier party can guess the unseen
-- bit correctly once per two inputs. Give the other task all four wins.
def guesses (a b : Bool) : Nat :=
  4 + (if a then 1 else 0) + (if a then 0 else 1) +
      (if b then 1 else 0) + (if b then 0 else 1)

theorem orderBound (xs : List (Nat × (Bool × Bool × Bool))) :
    weighted (fun r => guesses r.2.1 r.2.2) xs ≤ mass xs * 6 := by
  apply bound
  rintro ⟨_,a,b⟩
  cases a <;> cases b <;> decide +revert

-- The strategy contraction is independently expanded in check_rounds.py.
-- For task false A guesses y, for true B guesses x.
def prob320 (x y task a b : Bool) : Int :=
  if task then (if b = x then 128 else 32) else (if a = y then 144 else 16)

def roundWins (x y task : Bool) :=
  if task then prob320 x y task false x + prob320 x y task true x
  else prob320 x y task y false + prob320 x y task y true

theorem game : (∀ x y, roundWins x y false = 288 ∧ roundWins x y true = 256) ∧ (∀ x y t a b, 0 ≤ prob320 x y t a b) ∧
    (∀ x y t, prob320 x y t false false + prob320 x y t false true +
      prob320 x y t true false + prob320 x y t true true = 320) ∧
    4 * (2*128 + 2*144) = 2176 ∧ 2176 * 4 > 2560 * 3 := by decide

end Process
end AlephCore.ContextualBounds
