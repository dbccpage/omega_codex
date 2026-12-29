import Reasoning.WalkHolonomy

set_option autoImplicit false
namespace T03
open OmegaCodex.Reasoning.WalkHolonomy

structure Rate where
  dx5 : Int
  tau5 : Nat
  positive : 0 < tau5
  metric : (tau5 : Int) * (tau5 : Int) + dx5 * dx5 = 25

def restRate : Rate := ⟨0, 5, by decide, by decide⟩
def outRate  : Rate := ⟨3, 4, by decide, by decide⟩
def homeRate : Rate := ⟨-3, 4, by decide, by decide⟩

def ticks (r : Rate) (k : Nat) : Nat := r.tau5 * k

theorem subdivide (r : Rate) (i j : Nat) :
    ticks r (i + j) = ticks r i + ticks r j :=
  Nat.mul_add r.tau5 i j

/-- The positive denominator records the supplied unit convention. The histories,
raw tick tallies and signed comparisons below use only the graph and edge ticks.
Converting those tallies to physical durations would require a calibrated readout. -/
structure Terms (n m : Nat) where
  D : Nat
  Dpos : 0 < D
  src : Fin m → Fin n
  dst : Fin m → Fin n
  t : Fin n → Int
  x : Fin n → Int
  rate : Fin m → Rate
  k : Fin m → Nat
  kpos : ∀ e, 0 < k e
  timeFit : ∀ e, t (dst e) - t (src e) = 5 * (k e : Int)
  spaceFit : ∀ e, x (dst e) - x (src e) = (rate e).dx5 * (k e : Int)

variable {n m : Nat}

def Terms.graph (T : Terms n m) : Graph n m where
  src := T.src
  tgt := T.dst
  w := fun e => Int.ofNat (ticks (T.rate e) (T.k e))

def OnlyFwd {G : Graph n m} : {a b : Fin n} → Walk G a b → Prop
  | _, _, .nil _   => True
  | _, _, .fwd _ p => OnlyFwd p
  | _, _, .bwd _ _ => False

abbrev History (T : Terms n m) (a b : Fin n) :=
  {p : Walk T.graph a b // OnlyFwd p}

theorem fwd_nonneg (T : Terms n m) {a b : Fin n} (p : Walk T.graph a b) :
    OnlyFwd p → 0 ≤ Walk.tally p := by
  induction p with
  | nil v => intro _; exact Int.le_refl 0
  | fwd e p ih =>
      intro h
      have ht : 0 ≤ Walk.tally p := ih h
      have hd : (0 : Int) ≤ (ticks (T.rate e) (T.k e) : Int) := Int.natCast_nonneg _
      change 0 ≤ ((ticks (T.rate e) (T.k e) : Nat) : Int) + Walk.tally p
      omega
  | bwd e p ih => intro h; exact False.elim h

def elapsed (T : Terms n m) {a b : Fin n} (p : History T a b) :
    {z : Int // 0 ≤ z} :=
  ⟨Walk.tally p.1, fwd_nonneg T p.1 p.2⟩

theorem fwd_append {G : Graph n m} {a b : Fin n} (p : Walk G a b) :
    ∀ {c : Fin n} (q : Walk G b c),
      OnlyFwd p → OnlyFwd q → OnlyFwd (Walk.append p q) := by
  induction p with
  | nil v => intro c q _ hq; exact hq
  | fwd e p ih => intro c q hp hq; exact ih q hp hq
  | bwd e p ih => intro c q hp _; exact False.elim hp

def join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) : History T a c :=
  ⟨Walk.append p.1 q.1, fwd_append p.1 q.1 p.2 q.2⟩

theorem elapsed_join (T : Terms n m) {a b c : Fin n}
    (p : History T a b) (q : History T b c) :
    (elapsed T (join T p q)).1 = (elapsed T p).1 + (elapsed T q).1 :=
  Walk.tally_append p.1 q.1

def loopWalk (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk T.graph a a :=
  Walk.append p.1 (Walk.reverse q.1)

theorem comparison_ticks (T : Terms n m) {a b : Fin n} (p q : History T a b) :
    Walk.tally (loopWalk T p q) = (elapsed T p).1 - (elapsed T q).1 := by
  change Walk.tally (Walk.append p.1 (Walk.reverse q.1)) =
    Walk.tally p.1 - Walk.tally q.1
  rw [Walk.tally_append, Walk.tally_reverse] <;> omega

-- t and x below are numerators in units of 1/5.
def demo : Terms 3 3 where
  D := 1
  Dpos := by decide
  src := reunion.src
  dst := reunion.tgt
  t := fun v => if v.val = 0 then 0 else if v.val = 1 then 25 else 50
  x := fun v => if v.val = 1 then 15 else 0
  rate := fun e => if e.val = 2 then restRate else
                   if e.val = 0 then outRate else homeRate
  k := fun e => if e.val = 2 then 10 else 5
  kpos := by decide
  timeFit := by decide
  spaceFit := by decide

def refH : History demo 0 2 :=
  ⟨Walk.fwd (G := demo.graph) 2 (Walk.nil 2), True.intro⟩
def outH : History demo 0 1 :=
  ⟨Walk.fwd (G := demo.graph) 0 (Walk.nil 1), True.intro⟩
def homeH : History demo 1 2 :=
  ⟨Walk.fwd (G := demo.graph) 1 (Walk.nil 2), True.intro⟩
def tripH : History demo 0 2 := join demo outH homeH

theorem demo_values :
    (elapsed demo outH).1 = 20 ∧
    (elapsed demo homeH).1 = 20 ∧
    Walk.tally (Walk.reverse outH.1) = -20 ∧
    (elapsed demo tripH).1 = 40 ∧
    (elapsed demo refH).1 = 50 ∧
    Walk.tally (loopWalk demo refH tripH) = 10 ∧
    Walk.tally (loopWalk demo tripH refH) = -10 := by
  decide

#print axioms subdivide
#print axioms fwd_nonneg
#print axioms fwd_append
#print axioms elapsed_join
#print axioms comparison_ticks
#print axioms demo_values

end T03
