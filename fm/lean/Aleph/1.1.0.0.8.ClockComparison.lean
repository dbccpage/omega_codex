import Aleph.«1.1.0.0.28.FiniteHermitianization»
import Aleph.«1.1.0.0.120.Observer»
import Aleph.«1.1.0.0.168.Succession»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/ClockComparison.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Local clock presentations and comparison offsets

The observer, registered succession and comparison event pairs are inputs.
The comparison graph concerns clock origins. Its reversible edges are separate
from the directed succession paths within each clock.
-/
namespace WitnessedDifference.ClockComparison

open WitnessedDifference.FiniteHermitianization

structure ClockPresentation (Event Trace Verdict : Type) where
  observer : ObserverPacket Event Q Trace Verdict
  next : Event → Event → Prop
  advances : ∀ {a b}, next a b → observer.report a < observer.report b

theorem tick_retained {Event Trace Verdict : Type}
    (clock : ClockPresentation Event Trace Verdict) (event : Event) :
    clock.observer.memory.retrieve (clock.observer.memory.store (clock.observer.report event)) =
      some (clock.observer.report event) :=
  clock.observer.report_reaccessible event

/-- A witness of one registered tick names its two events and its local succession edge. -/
structure Tick {Event Trace Verdict : Type} (clock : ClockPresentation Event Trace Verdict) where
  before : Event
  after : Event
  registered : clock.next before after

theorem Tick.readout_advances {Event Trace Verdict : Type}
    {clock : ClockPresentation Event Trace Verdict} (tick : Tick clock) :
    clock.observer.report tick.before < clock.observer.report tick.after :=
  clock.advances tick.registered

/-- The two local events are a declared match. The type supplies no global event ID. -/
structure EventMatch (Left Right : Type) where
  left : Left
  right : Right

/-- Add this correction on the right relative to the left to equalize the matched readings. -/
def EventMatch.offset {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) : Q :=
  left.observer.report m.left - right.observer.report m.right

private theorem sub_add_cancel {a b : Q} : a - b + b = a := by rat_ring
private theorem add_sub_cancel {a b : Q} : a + b - b = a := by rat_ring
private theorem neg_sub (a b : Q) : -(a - b) = b - a := by rat_ring

private theorem add_right_cancel {a b : Q} (c : Q) (equal : a + c = b + c) : a = b := by
  have cancelled := congrArg (fun z : Q => z - c) equal
  simpa only [add_sub_cancel] using cancelled

private theorem rat_add_right_comm (a b c : Q) : a + b + c = a + c + b := by
  rw [Q.add_assoc, Q.add_assoc, Q.add_comm b c]

theorem EventMatch.equalized_iff {L LT LV R RT RV : Type} (m : EventMatch L R)
    (left : ClockPresentation L LT LV) (right : ClockPresentation R RT RV) (u v : Q) :
    left.observer.report m.left + u = right.observer.report m.right + v ↔
      v - u = m.offset left right := by
  unfold EventMatch.offset
  let l := left.observer.report m.left
  let r := right.observer.report m.right
  change l + u = r + v ↔ v - u = l - r
  have left_eq : (v - u + u) + r = r + v := by
    rw [sub_add_cancel, Q.add_comm]
  have right_eq : (l - r + u) + r = l + u := by
    rw [Q.sub_eq_add_neg, rat_add_right_comm l (-r) u, Q.add_assoc,
      Q.neg_add_cancel, Q.add_zero]
  constructor
  · intro h
    exact add_right_cancel u (add_right_cancel r
      (left_eq.trans (h.symm.trans right_eq.symm)))
  · intro h
    exact right_eq.symm.trans ((congrArg (fun z : Q => (z + u) + r) h.symm).trans left_eq)

private theorem rat_telescope (a b c : Q) : (b - a) + (c - b) = c - a := by
  simp only [Q.sub_eq_add_neg]
  rw [Q.add_comm b (-a), Q.add_comm c (-b), Q.add_assoc, ← Q.add_assoc b (-b) c,
    Q.add_neg_cancel, Q.zero_add, Q.add_comm (-a) c]

private local instance : AddCommGroup Q where
  add_assoc := Q.add_assoc
  zero_add := Q.zero_add
  add_zero := Q.add_zero
  add_comm := Q.add_comm
  sub_eq_add_neg := Q.sub_eq_add_neg
  add_neg_cancel := Q.add_neg_cancel
  sub_self := Q.sub_self
  telescope := rat_telescope
  triangle_zero := by
    intro a b c
    rw [Q.sub_eq_add_neg (c - b), neg_sub, rat_add_right_comm,
      Q.add_comm (c - b), rat_telescope, rat_telescope, Q.sub_self]

structure Graph (V : Type) where
  edge : V → V → Prop
  reverse : ∀ {a b}, edge a b → edge b a
  offset : ∀ {a b}, edge a b → Q
  antisym : ∀ {a b} (e : edge a b), offset (reverse e) = -offset e

abbrev Graph.Walk {V : Type} (g : Graph V) := FinitePath g.edge

def Graph.sum {V : Type} (g : Graph V) {a b : V} (w : g.Walk a b) : Q :=
  w.duration g.offset

/-- Explicit selected root walks avoid any choice principle. A finite connected graph can supply them by a search. -/
abbrev Graph.RootWalks {V : Type} (g : Graph V) (root : V) := ∀ v, g.Walk root v

def Graph.Potential {V : Type} (g : Graph V) (p : V → Q) : Prop :=
  ∀ {a b} (e : g.edge a b), g.offset e = p b - p a

/-- The model fits exactly the supplied event matches when the edge weights come from their readouts. -/
theorem matched_readouts_iff_potential {V : Type} {Event Trace Verdict : V → Type}
    (g : Graph V) (clock : ∀ v, ClockPresentation (Event v) (Trace v) (Verdict v))
    (matched : ∀ {a b}, g.edge a b → EventMatch (Event a) (Event b))
    (recorded : ∀ {a b} (e : g.edge a b), g.offset e = (matched e).offset (clock a) (clock b))
    (p : V → Q) :
    (∀ {a b} (e : g.edge a b),
      (clock a).observer.report (matched e).left + p a =
        (clock b).observer.report (matched e).right + p b) ↔ g.Potential p := by
  constructor
  · intro equalized a b e
    exact (recorded e).trans
      (((matched e).equalized_iff (clock a) (clock b) (p a) (p b)).mp (equalized e)).symm
  · intro hp a b e
    exact ((matched e).equalized_iff (clock a) (clock b) (p a) (p b)).mpr
      ((hp e).symm.trans (recorded e))

private theorem sum_append {V : Type} (g : Graph V) {a b c : V}
    (p : g.Walk a b) (q : g.Walk b c) :
    g.sum (p.append q) = g.sum p + g.sum q :=
  FinitePath.duration_append g.offset p q

def Graph.reverseWalk {V : Type} (g : Graph V) : {a b : V} → g.Walk a b → g.Walk b a
  | _, _, .nil v => .nil v
  | _, _, .cons e tail => (g.reverseWalk tail).append (.cons (g.reverse e) (.nil _))

private theorem sum_reverse {V : Type} (g : Graph V) {a b : V} (p : g.Walk a b) :
    g.sum (g.reverseWalk p) = -g.sum p := by
  induction p with
  | nil => exact Q.neg_zero.symm
  | cons e tail ih =>
    rw [Graph.reverseWalk, sum_append, ih]
    change -g.sum tail + (g.offset (g.reverse e) + 0) = -(g.offset e + g.sum tail)
    rw [g.antisym, Q.add_zero, Q.neg_add, Q.add_comm]

theorem sum_of_potential {V : Type} (g : Graph V) (p : V → Q) (hp : g.Potential p)
    {a b : V} (w : g.Walk a b) : g.sum w = p b - p a := by
  have eq : @Graph.offset V g = @FinitePath.potentialWeight V Q g.edge _ p := by
    funext a b e
    exact hp e
  unfold Graph.sum
  rw [eq]
  exact FinitePath.duration_potential p w

theorem potential_iff_closed_sums_zero {V : Type} (g : Graph V) {root : V}
    (paths : g.RootWalks root) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0 := by
  constructor
  · intro ⟨p, hp⟩ v w
    rw [sum_of_potential g p hp w, Q.sub_self]
  · intro flat
    refine ⟨fun v => g.sum (paths v), ?_⟩
    intro a b e
    let w := (paths a).append (.cons e (g.reverseWalk (paths b)))
    have zero := flat root w
    change g.sum ((paths a).append (.cons e (g.reverseWalk (paths b)))) = 0 at zero
    rw [sum_append] at zero
    change g.sum (paths a) + (g.offset e + g.sum (g.reverseWalk (paths b))) = 0 at zero
    rw [sum_reverse, ← Q.add_assoc, ← Q.sub_eq_add_neg] at zero
    have h := congrArg (fun z : Q => z + g.sum (paths b)) zero
    simp only [sub_add_cancel, Q.zero_add] at h
    change g.offset e = g.sum (paths b) - g.sum (paths a)
    rw [← h, Q.add_comm (g.sum (paths a)), add_sub_cancel]

private theorem select_fin_walks {n : Nat} (F : Fin n → Type)
    (existsWalk : ∀ v, Nonempty (F v)) : Nonempty (∀ v, F v) := by
  induction n with
  | zero => exact ⟨fun v => Fin.elim0 v⟩
  | succ n ih =>
    obtain ⟨first⟩ := existsWalk 0
    obtain ⟨rest⟩ := ih (fun v : Fin n => F v.succ) (fun v => existsWalk v.succ)
    exact ⟨Fin.cases first rest⟩

theorem finite_connected_potential_iff {n : Nat} (g : Graph (Fin n)) {root : Fin n}
    (connected : ∀ v, Nonempty (g.Walk root v)) :
    (∃ p, g.Potential p) ↔ ∀ v (w : g.Walk v v), g.sum w = 0 := by
  obtain ⟨paths⟩ := select_fin_walks (g.Walk root) connected
  exact potential_iff_closed_sums_zero g paths

theorem nonzero_cycle_obstructs {V : Type} (g : Graph V) {v : V} (w : g.Walk v v)
    (nonzero : g.sum w ≠ 0) : ¬ ∃ p, g.Potential p := by
  intro ⟨p, hp⟩
  exact nonzero ((sum_of_potential g p hp w).trans (Q.sub_self _))

theorem potentials_differ_by_constant {V : Type} (g : Graph V) {root : V}
    (connected : ∀ v, Nonempty (g.Walk root v)) {p q : V → Q}
    (hp : g.Potential p) (hq : g.Potential q) :
    ∀ v, q v = p v + (q root - p root) := by
  intro v
  obtain ⟨path⟩ := connected v
  have eq := (sum_of_potential g p hp path).symm.trans (sum_of_potential g q hq path)
  rw [← sub_add_cancel (a := q v) (b := q root), ← eq, Q.sub_eq_add_neg,
    Q.add_assoc, Q.add_comm (-p root), ← Q.sub_eq_add_neg]

private theorem add_differences (a b c d : Q) : (a - b) + (c - d) = (a + c) - (b + d) := by
  simp only [Q.sub_eq_add_neg, Q.neg_add]
  rw [Q.add_assoc, Q.add_left_comm (-b) c, ← Q.add_assoc a c]

/-- If every local readout at v increases by origin v, its correction decreases by origin v. -/
def Graph.shiftOrigin {V : Type} (g : Graph V) (origin : V → Q) : Graph V where
  edge := g.edge
  reverse := g.reverse
  offset := fun {a b} e => g.offset e + (origin a - origin b)
  antisym := by
    intro a b e
    change g.offset (g.reverse e) + (origin b - origin a) = -(g.offset e + (origin a - origin b))
    rw [g.antisym, Q.neg_add, neg_sub]

theorem origin_shift_of_readouts (left right u v : Q) :
    (left + u) - (right + v) = (left - right) + (u - v) :=
  (add_differences left right u v).symm

theorem potential_add_constant {V : Type} (g : Graph V) {p : V → Q}
    (hp : g.Potential p) (constant : Q) :
    g.Potential (fun v => p v + constant) := by
  intro a b e
  change g.offset e = (p b + constant) - (p a + constant)
  rw [origin_shift_of_readouts, Q.sub_self, Q.add_zero, hp e]

theorem sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {a b : V} (w : g.Walk a b) :
    (g.shiftOrigin origin).sum w = g.sum w + (origin a - origin b) := by
  induction w with
  | nil => simp only [Graph.sum, FinitePath.duration, Q.sub_self, Q.add_zero]
  | @cons a b c e tail ih =>
    change (g.offset e + (origin a - origin b)) + (g.shiftOrigin origin).sum tail =
      (g.offset e + g.sum tail) + (origin a - origin c)
    rw [ih, Q.add_assoc, Q.add_left_comm (origin a - origin b),
      Q.add_comm (origin a - origin b), rat_telescope, ← Q.add_assoc]

theorem closed_sum_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {v : V} (w : g.Walk v v) : (g.shiftOrigin origin).sum w = g.sum w := by
  rw [sum_shiftOrigin, Q.sub_self, Q.add_zero]

theorem potential_shiftOrigin {V : Type} (g : Graph V) (origin : V → Q)
    {p : V → Q} (hp : g.Potential p) :
    (g.shiftOrigin origin).Potential (fun v => p v - origin v) := by
  intro a b e
  change g.offset e + (origin a - origin b) = p b - origin b - (p a - origin a)
  rw [hp e]
  simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_assoc]
  rw [Q.add_left_comm (-origin b) (-p a), Q.add_comm (-origin b) (origin a)]

theorem exactness_shiftOrigin_iff {V : Type} (g : Graph V) (origin : V → Q)
    {root : V} (paths : g.RootWalks root) :
    (∃ p, (g.shiftOrigin origin).Potential p) ↔ ∃ p, g.Potential p := by
  rw [potential_iff_closed_sums_zero (g.shiftOrigin origin) paths, potential_iff_closed_sums_zero g paths]
  constructor
  · intro shifted v w
    exact (closed_sum_shiftOrigin g origin w).symm.trans (shifted v w)
  · intro original v w
    exact (closed_sum_shiftOrigin g origin w).trans (original v w)

private def triangleWeight (a b : Fin 3) : Q :=
  if a = 0 ∧ b = 1 then 1 / 2
  else if a = 1 ∧ b = 2 then 1 / 3
  else if a = 2 ∧ b = 0 then 1 / 4
  else if a = 1 ∧ b = 0 then -(1 / 2)
  else if a = 2 ∧ b = 1 then -(1 / 3)
  else if a = 0 ∧ b = 2 then -(1 / 4)
  else 0

def triangle : Graph (Fin 3) where
  edge := fun a b => a ≠ b
  reverse := Ne.symm
  offset := fun {a b} _ => triangleWeight a b
  antisym := by
    have antisym : ∀ a b : Fin 3, triangleWeight b a = -triangleWeight a b := by decide +kernel
    intro a b _
    exact antisym a b

def triangleWalk : triangle.Walk 0 0 :=
  .cons (b := 1) (by change (0 : Fin 3) ≠ 1; decide)
    (.cons (b := 2) (by change (1 : Fin 3) ≠ 2; decide)
      (.cons (by change (2 : Fin 3) ≠ 0; decide) (.nil 0)))

theorem triangle_cycle_sum : triangle.sum triangleWalk = 13 / 12 := by decide +kernel

theorem each_pair_satisfiable {a b : Fin 3} (e : triangle.edge a b) :
    ∃ p : Fin 3 → Q, triangle.offset e = p b - p a ∧
      triangle.offset (triangle.reverse e) = p a - p b := by
  refine ⟨fun v => if v = b then triangle.offset e else 0, ?_⟩
  have h : a ≠ b := e
  constructor
  · simp only [if_true, if_neg h, Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
  · rw [triangle.antisym e]
    simp only [if_true, if_neg h, Q.sub_eq_add_neg, Q.zero_add]

theorem triangle_inconsistent : ¬ ∃ p, triangle.Potential p :=
  nonzero_cycle_obstructs triangle triangleWalk (by rw [triangle_cycle_sum]; decide +kernel)

end WitnessedDifference.ClockComparison
