import Aleph.«0.0.0.0.3.Obstruction»
import Aleph.«0.2.3.1.1.TransformationDescent»
import Aleph.«0.2.3.1.3.FiberDescent»

/-!
# Fiber descent examples

AuthorityEffect: None.

Finite examples for the consolidated paper. Canonical declarations are applied,
not restated. The indefinite form is the integer specialization of
`B((x, y), (u, v)) = xu - yv`. The disposition type is an abstract report
fixture; it does not mechanize the Python machine dynamics. The stage
configuration below is a separate induction on the declared productive and
silent transitions.

No new axiom is introduced.
-/

namespace FiberDescentExamples

abbrev X := Bool × Bool

def report (x : X) : Bool := x.1

def sectionMap (a : Bool) : X := (a, false)

def hiddenToggle (x : X) : X := (x.1, !x.2)

def hiddenLeak (x : X) : X := (Bool.xor x.1 x.2, x.2)

def visibleToggle (x : X) : X := (!x.1, x.2)

def quarterTurn (x : X) : X := (x.2, !x.1)

def selected (t : X → X) (a : Bool) : Bool :=
  report (t (sectionMap a))

theorem hiddenToggle_adequate :
    Aleph.Discovery.TransformationDescent.Adequate report hiddenToggle := by
  intro x y hxy
  exact hxy

theorem hiddenToggle_descends_explicit :
    ∃ Tbar : Bool → Bool, ∀ x, Tbar (report x) = report (hiddenToggle x) :=
  ⟨id, fun _ => rfl⟩

theorem hiddenToggle_descent_iff :
    (∃ Tbar : Bool → Bool, ∀ x, Tbar (report x) = report (hiddenToggle x))
      ↔ ∀ a b, report a = report b → report (hiddenToggle a) = report (hiddenToggle b) :=
  Aleph.Discovery.FiberDescent.exists_descent_iff_fiber_law report hiddenToggle

theorem hiddenLeak_obstruction :
    Aleph.Obstruction.O report (fun x => report (hiddenLeak x)) (false, false) (false, true) := by
  decide

theorem hiddenLeak_no_descent :
    ¬ Aleph.Obstruction.Factors report (fun x => report (hiddenLeak x)) :=
  Aleph.Obstruction.O_blocks_factors report (fun x => report (hiddenLeak x)) hiddenLeak_obstruction

theorem hiddenToggle_escapes (a : Bool) :
    hiddenToggle (sectionMap a) ≠
      sectionMap (report (hiddenToggle (sectionMap a))) := by
  cases a <;> decide

theorem hiddenToggle_report_fixed (x : X) :
    report (hiddenToggle x) = report x := rfl

theorem selected_independent_of_adequate
    (T : X → X)
    (hT : Aleph.Discovery.TransformationDescent.Adequate report T)
    (i j : Bool → X)
    (hi : ∀ a, report (i a) = a)
    (hj : ∀ a, report (j a) = a)
    (a : Bool) :
    report (T (i a)) = report (T (j a)) :=
  hT (i a) (j a) ((hi a).trans (hj a).symm)

theorem visibleToggle_adequate :
    Aleph.Discovery.TransformationDescent.Adequate report visibleToggle := by
  intro x y hxy
  exact congrArg not hxy

theorem visibleToggle_selected_composes (V : X → X) (a : Bool) :
    report (visibleToggle (sectionMap (report (V (sectionMap a))))) =
      report ((visibleToggle ∘ V) (sectionMap a)) :=
  Aleph.Discovery.TransformationDescent.projected_comp
    report sectionMap (fun _ => rfl) visibleToggle V visibleToggle_adequate a

theorem quarterTurn_selected_constant (a : Bool) :
    selected quarterTurn a = false := by
  cases a <;> rfl

theorem quarterTurn_square_selected (a : Bool) :
    selected (quarterTurn ∘ quarterTurn) a = !a := by
  cases a <;> rfl

theorem quarterTurn_selected_not_compose :
    selected (quarterTurn ∘ quarterTurn) false ≠
      selected quarterTurn (selected quarterTurn false) := by
  decide

/-- Equality of selected composites for every inner map forces the fiber law.

`projected_comp` is the other direction and does not by itself state this
quantified converse. The section law is part of the selected-map reading;
the fiber-law extraction uses the family of equalities.
-/
theorem composition_all_inner_implies_adequate
    (U : X → X)
    (i : Bool → X)
    (hi : ∀ r, report (i r) = r)
    (hEq : ∀ V : X → X, ∀ r,
      report (U (i (report (V (i r))))) = report (U (V (i r))))
    : Aleph.Discovery.TransformationDescent.Adequate report U := by
  intro x y hxy
  have _section_at_x : report (i (report x)) = report x := hi (report x)
  have step (z : X) : report (U z) = report (U (i (report z))) := by
    simpa using (hEq (fun _ => z) (report z)).symm
  exact (step x).trans ((congrArg (fun r => report (U (i r))) hxy).trans (step y).symm)

theorem hiddenLeak_square_agrees_on_standard_section (a : Bool) :
    selected (hiddenLeak ∘ hiddenLeak) a =
      selected hiddenLeak (selected hiddenLeak a) := by
  cases a <;> rfl

def bilinear (v w : Int × Int) : Int :=
  v.1 * w.1 - v.2 * w.2

def nullReport (v : Int × Int) : Int :=
  v.1 - v.2

def nullSection (t : Int) : Int × Int :=
  (t, 0)

def nonnullReport (v : Int × Int) : Int :=
  v.2

def nonnullSection (t : Int) : Int × Int :=
  (0, t)

def vadd (v w : Int × Int) : Int × Int :=
  (v.1 + w.1, v.2 + w.2)

theorem nullSection_recovers (t : Int) : nullReport (nullSection t) = t := by
  simp [nullReport, nullSection]

theorem null_form_eq_report (v : Int × Int) :
    bilinear v (1, 1) = nullReport v := by
  simp [bilinear, nullReport]

theorem no_orthogonal_null_section :
    ¬ ∃ i : Int → Int × Int,
      (∀ t, nullReport (i t) = t) ∧
      (∀ t, bilinear (i t) (1, 1) = 0) := by
  intro ⟨i, recovers, horizontal⟩
  have hz : nullReport (i 1) = 0 := (null_form_eq_report (i 1)).symm.trans (horizontal 1)
  have ho : nullReport (i 1) = 1 := recovers 1
  exact absurd (ho.symm.trans hz) (by decide : (1 : Int) ≠ 0)

theorem nonnullSection_recovers (t : Int) : nonnullReport (nonnullSection t) = t := rfl

theorem nonnullSection_horizontal (t : Int) :
    bilinear (nonnullSection t) (1, 0) = 0 := by
  simp [bilinear, nonnullSection]

theorem null_sum_misses_axis :
    ¬ ∃ a b : Int, vadd (a, a) (b, b) = ((1 : Int), 0) := by
  intro ⟨a, b, h⟩
  have hpair : (a + b, a + b) = ((1 : Int), 0) := by
    simpa [vadd] using h
  exact absurd
    ((congrArg Prod.fst hpair).symm.trans (congrArg Prod.snd hpair))
    (by decide : (1 : Int) ≠ 0)

theorem axis_splits (x y : Int) : vadd (x, 0) (0, y) = (x, y) := by
  simp [vadd]

theorem axis_intersection (a : Int) (h : bilinear (a, 0) (1, 0) = 0) : a = 0 := by
  simpa [bilinear] using h

inductive Disposition where
  | completed
  | refused
  | cyclic
  | productive
  deriving DecidableEq, Repr

def stopBit : Disposition → Bool
  | .completed => true
  | .refused => true
  | .cyclic => false
  | .productive => false

def encode : Disposition → Bool × Bool
  | .completed => (false, false)
  | .refused => (false, true)
  | .cyclic => (true, false)
  | .productive => (true, true)

def decode : Bool × Bool → Disposition
  | (false, false) => .completed
  | (false, true) => .refused
  | (true, false) => .cyclic
  | (true, true) => .productive

theorem stopBit_stopped_obstruction :
    Aleph.Obstruction.O stopBit id Disposition.completed Disposition.refused := by
  decide

theorem stopBit_running_obstruction :
    Aleph.Obstruction.O stopBit id Disposition.cyclic Disposition.productive := by
  decide

theorem stopBit_blocked :
    ¬ Aleph.Obstruction.Factors stopBit (id : Disposition → Disposition) :=
  Aleph.Obstruction.O_blocks_factors stopBit id stopBit_stopped_obstruction

theorem encode_roundtrip (d : Disposition) : decode (encode d) = d := by
  cases d <;> rfl

theorem encode_factors :
    Aleph.Obstruction.Factors encode (id : Disposition → Disposition) :=
  ⟨decode, encode_roundtrip⟩

theorem four_values_need_more_than_three (pi : Fin 4 → Fin 3) :
    ∃ a b, Aleph.Obstruction.O pi (id : Fin 4 → Fin 4) a b
      ∧ ¬ Aleph.Obstruction.Factors pi (id : Fin 4 → Fin 4) :=
  Aleph.Discovery.FiberDescent.stop_bit_obstruction pi id (fun _ _ h => h)

theorem overrefined_not_kernel :
    InstitutionalReasoning.FiberConstant (id : Fin 3 → Fin 3)
        (fun x : Fin 3 => if x = 2 then (1 : Nat) else 0)
      ∧ ¬ Aleph.Discovery.FiberDescent.Refines
          (fun x : Fin 3 => if x = 2 then (1 : Fin 2) else 0)
          (id : Fin 3 → Fin 3) :=
  Aleph.Discovery.FiberDescent.sufficient_not_constant_within_answer_classes

theorem empty_source_singleton_unique :
    Aleph.Discovery.FiberDescent.UniqueDescent
        (fun (_ : Empty) => ()) (fun e : Empty => e)
      ∧ ¬ Function.Surjective (fun (_ : Empty) => ()) :=
  Aleph.Discovery.FiberDescent.descent_unique_empty_unit

theorem unrealized_mark_not_unique :
    ¬ Aleph.Discovery.FiberDescent.UniqueDescent
        (fun _ : Unit => true) (id : Unit → Unit) :=
  Aleph.Discovery.FiberDescent.descent_not_unique_unrealized

/-- Stage configuration for the productive and silent transitions.

State `0` is the running control state. This is not the Python object.
-/
structure StageConfig where
  state : Nat
  tapeLength : Nat
  deriving DecidableEq

def productiveStep (c : StageConfig) : StageConfig :=
  { state := c.state, tapeLength := c.tapeLength + 1 }

def productiveAt : Nat → StageConfig
  | 0 => { state := 0, tapeLength := 0 }
  | n + 1 => productiveStep (productiveAt n)

def silentAt : Nat → StageConfig
  | 0 => { state := 0, tapeLength := 0 }
  | n + 1 => silentAt n

theorem productive_invariant (n : Nat) :
    (productiveAt n).state = 0 ∧ (productiveAt n).tapeLength = n := by
  induction n with
  | zero => simp [productiveAt]
  | succ n ih =>
    simp [productiveAt, productiveStep, ih]

theorem silent_invariant (n : Nat) :
    (silentAt n).state = 0 ∧ (silentAt n).tapeLength = 0 := by
  induction n with
  | zero => simp [silentAt]
  | succ n ih =>
    simp [silentAt, ih]

theorem silent_tape_differs (n : Nat) (hn : n ≠ 0) :
    (silentAt n).tapeLength ≠ (productiveAt n).tapeLength := by
  rw [(silent_invariant n).2, (productive_invariant n).2]
  exact Ne.symm hn

def delayedAt (n : Nat) : StageConfig :=
  if n = 0 then { state := 0, tapeLength := 0 }
  else if n = 1 then { state := 1, tapeLength := 0 }
  else if n = 2 then { state := 2, tapeLength := 0 }
  else if n = 3 then { state := 3, tapeLength := 0 }
  else { state := 4, tapeLength := 0 }

def hasHalted (c : StageConfig) : Prop :=
  c.state = 4

theorem delayed_not_halted_at_two : ¬ hasHalted (delayedAt 2) := by
  simp [hasHalted, delayedAt]

theorem delayed_halted_at_four : hasHalted (delayedAt 4) := by
  simp [hasHalted, delayedAt]

#print axioms hiddenToggle_adequate
#print axioms hiddenToggle_descends_explicit
#print axioms hiddenToggle_descent_iff
#print axioms hiddenLeak_obstruction
#print axioms hiddenLeak_no_descent
#print axioms hiddenToggle_escapes
#print axioms selected_independent_of_adequate
#print axioms visibleToggle_adequate
#print axioms visibleToggle_selected_composes
#print axioms quarterTurn_selected_constant
#print axioms quarterTurn_square_selected
#print axioms quarterTurn_selected_not_compose
#print axioms composition_all_inner_implies_adequate
#print axioms hiddenLeak_square_agrees_on_standard_section
#print axioms nullSection_recovers
#print axioms null_form_eq_report
#print axioms no_orthogonal_null_section
#print axioms nonnullSection_horizontal
#print axioms null_sum_misses_axis
#print axioms axis_intersection
#print axioms stopBit_blocked
#print axioms encode_factors
#print axioms four_values_need_more_than_three
#print axioms overrefined_not_kernel
#print axioms empty_source_singleton_unique
#print axioms unrealized_mark_not_unique
#print axioms productive_invariant
#print axioms silent_invariant
#print axioms silent_tape_differs
#print axioms delayed_not_halted_at_two
#print axioms delayed_halted_at_four

end FiberDescentExamples
