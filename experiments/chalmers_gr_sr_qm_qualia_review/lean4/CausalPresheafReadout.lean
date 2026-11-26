/-!
# CausalPresheafReadout: 3-Skeleton Non-Abelian Incidence-Cochain DGA (`OWE-3042`–`OWE-3054`), Sorkin `I_3 = 0`, and Causal-Poset Holonomy Functor (`DER-16576` Bridge)

Synthesized and verified from the multi-provider derivation blast (`PKT_D3`, `U6`, `U7`:
`gpt-6.2-astra`, `gpt-6.2-sol`, `fugu-ultra-v2.0`, `fugu-max`).

Constructive Lean 4.33.0 core module (`set_option autoImplicit false`, zero Mathlib,
zero `Classical.choice`, zero `sorry`, `#print axioms` within `{propext, Quot.sound}`).

Formalizes:
1. **3-Skeleton Non-Abelian Incidence-Cochain DGA (`OWE-3042`–`OWE-3054`):**
   On any strict poset `Pos` with coefficients in `M_2(Z)`:
   - `b_sq_zero : b (b x) = zeroC P` (`OWE-3044`, `3046`, `3049`, `3053`)
   - `cup_assoc : cup (cup x y) z = cup x (cup y z)` (`OWE-3048`)
   - `b_leibniz : b (cup x y) = plus (cup (b x) y) (cup (parity x) (b y))` (`OWE-3045`, `3051`, `3052`)
   - `covariant_sq_eq_comm_curvature : cov a (cov a x) = minus (cup (F a) x) (cup x (F a))` (`OWE-3043`, `3047`, `3050`, `3054`)
   - `bianchi_identity : cov a (F a) = zeroC P` (`OWE-3042`)
   - `triangle_defect` & `ex_closed`, `ex_receipt`, `ex_nonflat`: transport map `T = I + a` satisfies
     `T_{ij} T_{jk} - T_{ik} = F_{ijk}`, and exhibits an explicit 1-cochain `ex` with `b ex = 0`
     (abelian coboundary vanishes) yet `F ex = ex ∪ ex ≠ 0` (`gradedSelfComm = 2 (ex ∪ ex) ≠ 0`).
2. **Sesquilinear Gaussian-Integer Path Decoherence & Sorkin `I_3 = 0` (`interference_two`, `sorkin`):**
   Over `G = Z[i]`, pairwise disjoint path supports (`Apart A B`, `Apart A Cc`, `Apart B Cc`) satisfy
   `iTwo w ts A B = (deco w ts A B).re + (deco w ts B A).re` and `sorkin : I_3(A, B, C) = 0`.
3. **Typed Endpoint-to-Endpoint Causal-Poset Holonomy Functor (`read_cat`, `hol_gauge`, `normal_form`, `class_controls_cross_term`):**
   Maps a height-1 causal poset's sign-line presheaf (`L_i < U_j`) to a typed walk category `Walk : Corner → Corner → Type`
   where loop evaluation `hol` is gauge-invariant (`hol_gauge`), admits a choice-free spanning-tree normal form
   (`normal_form`), and directly controls the two-chain interference cross-term `iTwo (amp4 s) paths armA armB = if hol s then -2 else 2`.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

namespace OmegaCodex.ChalmersSurvival.CausalPresheafReadout

-- ============================================================================
-- 1. 3-Skeleton Non-Abelian Incidence-Cochain DGA (`OWE-3042`..`OWE-3054`)
-- ============================================================================

structure Pos where
  V : Type
  r : V → V → Prop
  irr : ∀ i, ¬ r i i
  comp : ∀ {i j k}, r i j → r j k → r i k

abbrev M := Bool → Bool → Int
def mz : M := fun _ _ => 0
def mi : M := fun i j => if i = j then 1 else 0
def ma (x y : M) : M := fun i j => x i j + y i j
def ms (x y : M) : M := fun i j => x i j - y i j
def mn (x : M) : M := fun i j => -(x i j)
def mm (x y : M) : M := fun i j =>
  x i false * y false j + x i true * y true j

abbrev Edge (P : Pos) := (i j : P.V) → P.r i j → M

structure C (P : Pos) where
  v : P.V → M
  e : Edge P
  t : (i j k : P.V) → P.r i j → P.r j k → M
  s : (i j k l : P.V) → P.r i j → P.r j k → P.r k l → M

theorem same {P : Pos} {x y : C P}
    (v : x.v = y.v) (e : x.e = y.e)
    (t : x.t = y.t) (s : x.s = y.s) : x = y := by
  cases x
  cases y
  cases v
  cases e
  cases t
  cases s
  rfl

def zeroC (P : Pos) : C P where
  v := fun _ => mz
  e := fun _ _ _ => mz
  t := fun _ _ _ _ _ => mz
  s := fun _ _ _ _ _ _ _ => mz

def lin {P : Pos} (a : Edge P) : C P :=
  { zeroC P with e := a }

def plus {P : Pos} (x y : C P) : C P where
  v := fun i => ma (x.v i) (y.v i)
  e := fun i j h => ma (x.e i j h) (y.e i j h)
  t := fun i j k h g => ma (x.t i j k h g) (y.t i j k h g)
  s := fun i j k l h g f => ma (x.s i j k l h g f) (y.s i j k l h g f)

def minus {P : Pos} (x y : C P) : C P where
  v := fun i => ms (x.v i) (y.v i)
  e := fun i j h => ms (x.e i j h) (y.e i j h)
  t := fun i j k h g => ms (x.t i j k h g) (y.t i j k h g)
  s := fun i j k l h g f => ms (x.s i j k l h g f) (y.s i j k l h g f)

def parity {P : Pos} (x : C P) : C P :=
  { x with
    e := fun i j h => mn (x.e i j h)
    s := fun i j k l h g f => mn (x.s i j k l h g f) }

def b {P : Pos} (x : C P) : C P where
  v := fun _ => mz
  e := fun i j _ => ms (x.v j) (x.v i)
  t := fun i j k h g =>
    ma (ms (x.e j k g) (x.e i k (P.comp h g))) (x.e i j h)
  s := fun i j k l h g f =>
    ms (ma (ms (x.t j k l g f) (x.t i k l (P.comp h g) f))
           (x.t i j l h (P.comp g f))) (x.t i j k h g)

def cup {P : Pos} (x y : C P) : C P where
  v := fun i => mm (x.v i) (y.v i)
  e := fun i j h =>
    ma (mm (x.v i) (y.e i j h)) (mm (x.e i j h) (y.v j))
  t := fun i j k h g =>
    ma (ma (mm (x.v i) (y.t i j k h g)) (mm (x.e i j h) (y.e j k g)))
       (mm (x.t i j k h g) (y.v k))
  s := fun i j k l h g f =>
    ma (ma (mm (x.v i) (y.s i j k l h g f))
           (mm (x.e i j h) (y.t j k l g f)))
       (ma (mm (x.t i j k h g) (y.e k l f))
           (mm (x.s i j k l h g f) (y.v l)))

def F {P : Pos} (a : Edge P) : C P :=
  let A := lin (P := P) a
  plus (b A) (cup A A)

def cov {P : Pos} (a : Edge P) (x : C P) : C P :=
  let A := lin (P := P) a
  minus (plus (b x) (cup A x)) (cup (parity x) A)

macro "entriesD3" : tactic =>
  `(tactic|
    (apply same <;> funext <;>
      simp [cov, F, lin, zeroC, plus, minus, b, cup, parity,
            ma, ms, mn, mm, mz, Int.add_mul, Int.mul_add,
            Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
            Int.mul_assoc] <;> omega))

theorem b_sq_zero {P : Pos} (x : C P) : b (b x) = zeroC P := by
  entriesD3

theorem cup_assoc {P : Pos} (x y z : C P) :
    cup (cup x y) z = cup x (cup y z) := by
  entriesD3

theorem b_leibniz {P : Pos} (x y : C P) :
    b (cup x y) = plus (cup (b x) y) (cup (parity x) (b y)) := by
  entriesD3

theorem covariant_sq_eq_comm_curvature {P : Pos} (a : Edge P) (x : C P) :
    cov a (cov a x) = minus (cup (F (P := P) a) x) (cup x (F (P := P) a)) := by
  entriesD3

theorem bianchi_identity {P : Pos} (a : Edge P) :
    cov a (F (P := P) a) = zeroC P := by
  entriesD3

def transport {P : Pos} (a : Edge P) (i j : P.V) (h : P.r i j) : M :=
  ma mi (a i j h)

theorem triangle_defect {P : Pos} (a : Edge P) (i j k : P.V)
    (h : P.r i j) (g : P.r j k) :
    ms (mm (transport (P := P) a i j h) (transport (P := P) a j k g))
       (transport (P := P) a i k (P.comp h g)) =
    (F (P := P) a).t i j k h g := by
  funext u v
  cases u <;> cases v <;>
    simp [transport, F, lin, zeroC, b, cup, plus, ms, mm, ma, mi, mz,
          Int.add_mul, Int.mul_add] <;> omega

def N : Pos where
  V := Nat
  r := Nat.lt
  irr := Nat.lt_irrefl
  comp := Nat.lt_trans

def unitM (r s : Bool) : M := fun i j =>
  if i = r ∧ j = s then 1 else 0

def potential : Nat → M
  | 0 => mz
  | 1 => unitM false true
  | _ + 2 => ma (unitM false true) (unitM true false)

def ex : Edge N := fun i j _ => ms (potential j) (potential i)

theorem ex_closed : b (lin (P := N) ex) = zeroC N := by
  unfold ex
  entriesD3

def probe (x : C N) : Int :=
  x.t (0 : Nat) (1 : Nat) (2 : Nat) (by change (0 : Nat) < 1; decide) (by change (1 : Nat) < 2; decide) false false

theorem ex_receipt :
    let A := lin (P := N) ex
    probe (F (P := N) ex) = 1 ∧
    probe (cup A A) = 1 ∧
    probe (plus (cup A A) (cup A A)) = 2 ∧
    mm (ex (1 : Nat) (2 : Nat) (by change (1 : Nat) < 2; decide)) (ex (0 : Nat) (1 : Nat) (by change (0 : Nat) < 1; decide)) false false = 0 := by
  decide

theorem ex_nonflat : F (P := N) ex ≠ zeroC N := by
  intro h
  have h1 : probe (F (P := N) ex) = 1 := rfl
  have h0 : probe (zeroC N) = 0 := rfl
  have bad : (1 : Int) = 0 := h1.symm.trans ((congrArg probe h).trans h0)
  exact (by decide : (1 : Int) ≠ 0) bad

-- ============================================================================
-- 2. Gaussian-Integer Decoherence Functional & Sorkin `I_3 = 0`
-- ============================================================================

structure G where
  re : Int
  im : Int
  deriving DecidableEq

def gz : G := ⟨0, 0⟩
def ga (u v : G) : G := ⟨u.re + v.re, u.im + v.im⟩
def ker (u v : G) : G :=
  ⟨u.re * v.re + u.im * v.im, u.im * v.re - u.re * v.im⟩

theorem geq {x y : G} (r : x.re = y.re) (i : x.im = y.im) : x = y := by
  cases x
  cases y
  cases r
  cases i
  rfl

theorem ker_left (u v z : G) :
    ker (ga u v) z = ga (ker u z) (ker v z) := by
  apply geq <;> simp [ker, ga, Int.add_mul] <;> omega

theorem ker_right (u v z : G) :
    ker u (ga v z) = ga (ker u v) (ker u z) := by
  apply geq <;> simp [ker, ga, Int.mul_add] <;> omega

abbrev Mask (T : Type) := T → Bool
def joinE {T : Type} (A B : Mask T) : Mask T := fun t => A t || B t
def Apart {T : Type} (A B : Mask T) : Prop :=
  ∀ t, A t = true → B t = true → False

def mass {T : Type} (w : T → G) (A : Mask T) : List T → G
  | [] => gz
  | t :: ts => ga (if A t then w t else gz) (mass w A ts)

theorem mass_join {T : Type} (w : T → G) {A B : Mask T} (h : Apart A B)
    (ts : List T) :
    mass w (joinE A B) ts = ga (mass w A ts) (mass w B ts) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ha : A t <;> cases hb : B t
    all_goals first
      | exact False.elim (h t ha hb)
      | (simp only [mass, ih]
         apply geq <;> simp [joinE, ha, hb, gz, ga] <;> omega)

def deco {T : Type} (w : T → G) (ts : List T) (A B : Mask T) : G :=
  ker (mass w A ts) (mass w B ts)

def weight {T : Type} (w : T → G) (ts : List T) (A : Mask T) : Int :=
  (deco w ts A A).re

def iTwo {T : Type} (w : T → G) (ts : List T) (A B : Mask T) : Int :=
  weight w ts (joinE A B) - weight w ts A - weight w ts B

theorem interference_two {T : Type} (w : T → G) (ts : List T)
    {A B : Mask T} (h : Apart A B) :
    iTwo w ts A B = (deco w ts A B).re + (deco w ts B A).re := by
  dsimp [iTwo, weight, deco]
  rw [mass_join w h ts, ker_left, ker_right, ker_right]
  dsimp [ga]
  omega

theorem sorkin {T : Type} (w : T → G) (ts : List T) {A B Cc : Mask T}
    (ab : Apart A B) (ac : Apart A Cc) (bc : Apart B Cc) :
    weight w ts (joinE (joinE A B) Cc)
    - weight w ts (joinE A B) - weight w ts (joinE A Cc)
    - weight w ts (joinE B Cc)
    + weight w ts A + weight w ts B + weight w ts Cc = 0 := by
  have abc : Apart (joinE A B) Cc := by
    intro t ht hc
    cases ha : A t with
    | false => exact bc t (by simpa [joinE, ha] using ht) hc
    | true => exact ac t ha hc
  dsimp [weight, deco]
  rw [mass_join w abc ts, mass_join w ab ts, mass_join w ac ts, mass_join w bc ts]
  repeat rw [ker_left]
  repeat rw [ker_right]
  dsimp [ga]
  omega

-- ============================================================================
-- 3. Typed Endpoint Causal-Poset Presheaf to Walk Holonomy Functor (`DER-16576`)
-- ============================================================================

def bit (x y : Bool) : Bool := if x then !y else y

theorem bit_assoc (a b c : Bool) :
    bit (bit a b) c = bit a (bit b c) := by
  cases a <;> cases b <;> cases c <;> rfl

structure Signs where
  a : Bool
  b : Bool
  c : Bool
  d : Bool

def tensorS (s t : Signs) : Signs :=
  ⟨bit s.a t.a, bit s.b t.b, bit s.c t.c, bit s.d t.d⟩

def boundary (l m u v : Bool) : Signs :=
  ⟨bit l u, bit l v, bit m u, bit m v⟩

def cell (s : Signs) : Bool → Bool → Bool
  | false, false => s.a
  | false, true  => s.b
  | true, false  => s.c
  | true, true   => s.d

inductive Corner where
  | low (i : Bool)
  | high (j : Bool)

inductive Arc : Corner → Corner → Type where
  | up (i j : Bool) : Arc (.low i) (.high j)
  | down (i j : Bool) : Arc (.high j) (.low i)

def arcBit (s : Signs) {x y : Corner} : Arc x y → Bool
  | .up i j => cell s i j
  | .down i j => cell s i j

inductive Walk : Corner → Corner → Type where
  | stop (x : Corner) : Walk x x
  | cons {x y z : Corner} : Arc x y → Walk y z → Walk x z

def cat {x y z : Corner} : Walk x y → Walk y z → Walk x z
  | .stop _, q => q
  | .cons e p, q => .cons e (cat p q)

def readW (s : Signs) {x y : Corner} : Walk x y → Bool
  | .stop _ => false
  | .cons e p => bit (arcBit s e) (readW s p)

theorem read_cat (s : Signs) {x y z : Corner} (p : Walk x y) (q : Walk y z) :
    readW s (cat p q) = bit (readW s p) (readW s q) := by
  induction p with
  | stop => rfl
  | cons e p ih => simp [cat, readW, ih, bit_assoc]

def roundW : Walk (.low false) (.low false) :=
  .cons (.up false false)
    (.cons (.down true false)
      (.cons (.up true true)
        (.cons (.down false true) (.stop (.low false)))))

def hol (s : Signs) : Bool := readW s roundW

theorem hol_tensor (s t : Signs) :
    hol (tensorS s t) = bit (hol s) (hol t) := by
  rcases s with ⟨a, b, c, d⟩
  rcases t with ⟨e, f, g, h⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> cases g <;> cases h <;> rfl

theorem hol_boundary_zero (l m u v : Bool) : hol (boundary l m u v) = false := by
  cases l <;> cases m <;> cases u <;> cases v <;> rfl

theorem hol_gauge (s : Signs) (l m u v : Bool) :
    hol (tensorS s (boundary l m u v)) = hol s := by
  rw [hol_tensor, hol_boundary_zero]
  cases hol s <;> rfl

theorem normal_form (s : Signs) :
    tensorS s (boundary false (bit s.c s.a) s.a s.b) =
    ⟨false, false, false, hol s⟩ := by
  rcases s with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

inductive Path4 where
  | p00 | p01 | p10 | p11
  deriving DecidableEq

def paths : List Path4 := [.p00, .p01, .p10, .p11]

def armA : Mask Path4 := fun p => decide (p = .p00)
def armB : Mask Path4 := fun p => decide (p = .p10)

theorem arm_apart : Apart armA armB := by
  intro t
  cases t <;> decide

def amp4 (s : Signs) (p : Path4) : G :=
  let prep := bit s.b s.d
  let post := bit s.b s.a
  let phase := match p with
    | .p00 => s.a
    | .p01 => bit s.b post
    | .p10 => bit prep s.c
    | .p11 => bit (bit prep s.d) post
  ⟨if phase then -1 else 1, 0⟩

theorem class_controls_cross_term (s : Signs) :
    iTwo (amp4 s) paths armA armB = (if hol s then -2 else 2) := by
  rcases s with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem cross_nonzero (s : Signs) : iTwo (amp4 s) paths armA armB ≠ 0 := by
  rw [class_controls_cross_term]
  cases hol s <;> decide

#print axioms same
#print axioms b_sq_zero
#print axioms cup_assoc
#print axioms b_leibniz
#print axioms covariant_sq_eq_comm_curvature
#print axioms bianchi_identity
#print axioms triangle_defect
#print axioms ex_closed
#print axioms ex_receipt
#print axioms ex_nonflat
#print axioms geq
#print axioms ker_left
#print axioms ker_right
#print axioms mass_join
#print axioms interference_two
#print axioms sorkin
#print axioms bit_assoc
#print axioms read_cat
#print axioms hol_tensor
#print axioms hol_boundary_zero
#print axioms hol_gauge
#print axioms normal_form
#print axioms arm_apart
#print axioms class_controls_cross_term
#print axioms cross_nonzero

end OmegaCodex.ChalmersSurvival.CausalPresheafReadout
