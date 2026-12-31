/- Apeiron I. Core Lean only: the three imports below use `Init` and nothing else.
   They are existing Aleph modules. Section `Agree` specializes them instead of
   restating them; see the change log for the build commands. -/
import Aleph.«1.1.0.0.204.BehavioralQuotient»
import Aleph.ContextualCongruence
import Aleph.Core.«1.6.DemandRelativeElimination»

namespace Apeiron

open WitnessedDifference.BehavioralQuotient
  (run BehavioralEq greatest_invariant_relation behavioralSetoid BehavioralState
    quotient_eq_iff_behavioral_eq behavioral_eq_observation behavioral_eq_action)

/-! ## Agreement after every continuation

The first draft defined its own `Terms.run`, `Terms.Same`, `Terms.coarsest`,
`Terms.Row`, `Terms.view` and `Terms.act`. They duplicate Aleph's
`BehavioralQuotient` (and `DRE.obsEq`, `Aleph.IR.equivD`), and are removed.
What stays is what Aleph does not already state. -/

namespace Agree
variable {X A O R T : Type} (act : A → X → X) (read : X → O)

/-- Aleph itself carries three copies of finite-word execution. They agree. -/
theorem run_copies (w : List A) (x : X) :
    run act w x = DRE.run act w x ∧ run act w x = Aleph.IR.evalWord act w x := by
  induction w generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons a w ih => exact ih (act a x)

/-- A demand with one reading. -/
def single : Aleph.IR.Demand X := ⟨Unit, fun _ => O, fun _ => read⟩

/-- The three Aleph agreement relations coincide for one reading. -/
theorem same_copies (x y : X) :
    (BehavioralEq act read x y ↔ DRE.obsEq act read x y) ∧
    (BehavioralEq act read x y ↔ Aleph.IR.equivD act (single read) x y) := by
  refine ⟨⟨fun h w => ?_, fun h w => ?_⟩, ⟨fun h _ w => ?_, fun h w => ?_⟩⟩
  · rw [← (run_copies act w x).1, ← (run_copies act w y).1]; exact h w
  · rw [(run_copies act w x).1, (run_copies act w y).1]; exact h w
  · rw [← (run_copies act w x).2, ← (run_copies act w y).2]; exact h w
  · rw [(run_copies act w x).2, (run_copies act w y).2]; exact h () w

/-- The kernel of a proposed record. It need not be stable under `act`. -/
def kernel (record : X → R) : Setoid X where
  r x y := record x = record y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/-- Forgetting down to a record is safe for prediction iff its kernel lies
    inside agreement. Unlike `comparisonMap`, no stability is assumed: the
    record need not be updatable in place. -/
theorem factors (record : X → R) :
    (∃ g : Quotient (kernel record) → BehavioralState act read,
      ∀ x, g (Quotient.mk _ x) = Quotient.mk (behavioralSetoid act read) x) ↔
    ∀ ⦃x y⦄, record x = record y → BehavioralEq act read x y := by
  constructor
  · rintro ⟨g, hg⟩ x y h
    apply (quotient_eq_iff_behavioral_eq act read x y).mp
    exact (hg x).symm.trans ((congrArg g (Quotient.sound (s := kernel record) h)).trans (hg y))
  · intro h
    exact ⟨Quotient.lift (Quotient.mk _) (fun _ _ e => Quotient.sound (h e)), fun _ => rfl⟩

/-- One added operation `b` and one added reading `t`. -/
def extAct (b : X → X) : Option A → X → X
  | none => b
  | some a => act a

def extRead (t : X → T) (x : X) : O × T := (read x, t x)

variable (b : X → X) (t : X → T)

theorem refines {x y : X} (h : BehavioralEq (extAct act b) (extRead read t) x y) :
    BehavioralEq act read x y :=
  greatest_invariant_relation act read (BehavioralEq (extAct act b) (extRead read t))
    (fun _ _ e => congrArg Prod.fst (behavioral_eq_observation e))
    (fun a _ _ e => behavioral_eq_action e (some a)) x y h

/-- Revision. `Aleph.IR.equivD_union` covers the added reading; the added
    operation is the extra content. Two local tests decide all mixed words. -/
theorem revision :
    (∀ x y, BehavioralEq (extAct act b) (extRead read t) x y ↔ BehavioralEq act read x y) ↔
    (∀ ⦃x y⦄, BehavioralEq act read x y → t x = t y) ∧
    (∀ ⦃x y⦄, BehavioralEq act read x y → BehavioralEq act read (b x) (b y)) := by
  constructor
  · intro h
    exact ⟨fun x y e => congrArg Prod.snd (behavioral_eq_observation ((h x y).mpr e)),
      fun x y e => refines act read b t (behavioral_eq_action ((h x y).mpr e) none)⟩
  · rintro ⟨ht, hb⟩ x y
    refine ⟨refines act read b t,
      fun e => greatest_invariant_relation _ _ (BehavioralEq act read) ?_ ?_ x y e⟩
    · intro u v h
      exact Prod.ext (behavioral_eq_observation (action := act) h) (ht h)
    · intro c u v h
      cases c with
      | none => exact hb h
      | some i => exact behavioral_eq_action h i

/-! ### Two carriers -/

variable {Y : Type} (act' : A → Y → Y) (read' : Y → O)

/-- Shared instructions, each implemented on its own carrier. -/
def Match (x : X) (y : Y) : Prop :=
  ∀ w, read (run act w x) = read' (run act' w y)

/-- Preservation of every old match is decided by two cross-carrier tests. -/
theorem bilingual (c : Y → Y) (u : Y → T) :
    (∀ x y, Match act read act' read' x y →
      Match (extAct act b) (extRead read t) (extAct act' c) (extRead read' u) x y) ↔
    (∀ ⦃x y⦄, Match act read act' read' x y → t x = u y) ∧
    (∀ ⦃x y⦄, Match act read act' read' x y → Match act read act' read' (b x) (c y)) := by
  constructor
  · intro h
    refine ⟨fun x y e => congrArg Prod.snd (h x y e []), ?_⟩
    intro x y e w
    have old : ∀ z v, Match (extAct act b) (extRead read t) (extAct act' c) (extRead read' u) z v →
        Match act read act' read' z v := by
      intro z v k l
      induction l generalizing z v with
      | nil => exact congrArg Prod.fst (k [])
      | cons a l ih => exact ih (act a z) (act' a v) (fun s => k (some a :: s))
    exact old (b x) (c y) (fun s => h x y e (none :: s)) w
  · rintro ⟨ht, hb⟩ x y e w
    induction w generalizing x y with
    | nil => exact Prod.ext (e []) (ht e)
    | cons a w ih =>
      cases a with
      | none => exact ih _ _ (hb e)
      | some i => exact ih (act i x) (act' i y) (fun s => e (i :: s))

/-- The review's finding, made exact: with no old match, `bilingual` certifies
    any proposal whatever. A use of it must exhibit a matched pair. -/
theorem bilingual_vacuous (none_match : ∀ x y, ¬ Match act read act' read' x y)
    (c : Y → Y) (u : Y → T) :
    (∀ x y, Match act read act' read' x y →
      Match (extAct act b) (extRead read t) (extAct act' c) (extRead read' u) x y) ∧
    (∀ ⦃x y⦄, Match act read act' read' x y → t x = u y) ∧
    (∀ ⦃x y⦄, Match act read act' read' x y → Match act read act' read' (b x) (c y)) :=
  ⟨fun x y e => (none_match x y e).elim, fun x y e => (none_match x y e).elim,
    fun x y e => (none_match x y e).elim⟩

end Agree

namespace Words
variable {A O : Type} (f : List A → O)

/-- Histories as positions; an instruction appends itself. -/
def append (a : A) (h : List A) : List A := h ++ [a]

theorem append_run (h w : List A) : run append w h = h ++ w := by
  induction w generalizing h with
  | nil => exact (List.append_nil h).symm
  | cons a w ih =>
    change run append w (h ++ [a]) = _
    rw [ih, List.append_assoc]
    rfl

/-- Standard: rows multiply iff agreement is a two-sided congruence. -/
theorem product_iff :
    (∃ mul : BehavioralState append f → BehavioralState append f → BehavioralState append f,
      ∀ h k, mul (Quotient.mk _ h) (Quotient.mk _ k) = Quotient.mk (behavioralSetoid append f) (h ++ k)) ↔
    ∀ p x y, BehavioralEq append f x y → BehavioralEq append f (p ++ x) (p ++ y) := by
  have eqv := fun x y => quotient_eq_iff_behavioral_eq (append (A := A)) f x y
  constructor
  · rintro ⟨mul, hm⟩ p x y h
    apply (eqv _ _).mp
    rw [← hm, ← hm, (eqv x y).mpr h]
  · intro left
    have right (x y : List A) (h : BehavioralEq append f x y) (p : List A) :
        BehavioralEq append f (x ++ p) (y ++ p) := by
      intro w
      have e := h (p ++ w)
      rw [append_run, append_run, List.append_assoc, List.append_assoc]
      rw [append_run, append_run] at e
      exact e
    refine ⟨Quotient.lift₂ (fun x y => Quotient.mk (behavioralSetoid append f) (x ++ y)) ?_,
      fun _ _ => rfl⟩
    intro x y x' y' ex ey
    apply (eqv _ _).mpr
    intro w
    exact (right x x' ex y w).trans (left x' y y' ey w)

/-- The letters a and b are false and true respectively. -/
def endsAB (xs : List Bool) := xs.reverse.take 2 == [true, false]

/-- The empty word and b agree after every continuation. Prefixing a separates them,
so the left stability required by `product_iff` fails. -/
theorem suffixAB :
    BehavioralEq append endsAB [] [true] ∧
    ¬ BehavioralEq append endsAB [false] [false, true] := by
  constructor
  · intro w
    rw [append_run, append_run]
    simp only [endsAB, List.reverse_append, List.nil_append]
    cases w.reverse with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | nil => cases x <;> rfl
      | cons => rfl
  · intro h
    have e := h []
    rw [append_run, append_run] at e
    cases e

end Words

namespace Pulse

/-- A strictly weaker input than the six observed bits. -/
def Prefix (f : Nat → Bool) : Prop :=
  f 0 = true ∧ f 1 = false ∧ f 2 = false ∧ f 3 = true

variable {R : Type} {f : Nat → Bool} {r : Nat → R}

structure Tracks (r : Nat → R) (f : Nat → Bool) : Prop where
  read : ∀ ⦃i j⦄, r i = r j → f i = f j
  step : ∀ ⦃i j⦄, r i = r j → r (i+1) = r (j+1)

theorem three (h : Prefix f) (k : Tracks r f) :
    r 0 ≠ r 1 ∧ r 0 ≠ r 2 ∧ r 1 ≠ r 2 := by
  obtain ⟨h0,h1,h2,h3⟩ := h
  exact ⟨fun e => Bool.noConfusion (h0.symm.trans ((k.read e).trans h1)),
    fun e => Bool.noConfusion (h0.symm.trans ((k.read e).trans h2)),
    fun e => Bool.noConfusion (h2.symm.trans ((k.read (k.step e)).trans h3))⟩

def AtMostThree (r : Nat → R) : Prop :=
  ∀ i j k l, r i = r j ∨ r i = r k ∨ r j = r k ∨ r l = r i ∨ r l = r j ∨ r l = r k

theorem forced (h : Prefix f) (k : Tracks r f) (cap : AtMostThree r) :
    ∀ n, r (n+3) = r n ∧ f (n+3) = f n := by
  obtain ⟨a,b,c⟩ := three h k
  have start : r 3 = r 0 := by
    rcases cap 0 1 2 3 with e|e|e|e|e|e
    · exact (a e).elim
    · exact (b e).elim
    · exact (c e).elim
    · exact e
    · exact Bool.noConfusion (h.2.2.2.symm.trans ((k.read e).trans h.2.1))
    · exact Bool.noConfusion (h.2.2.2.symm.trans ((k.read e).trans h.2.2.1))
  intro n
  induction n with
  | zero => exact ⟨start, k.read start⟩
  | succ n ih => exact ⟨k.step ih.1, k.read (k.step ih.1)⟩

/-- An implementation constructed after the lower bound. -/
inductive Phase where
  | flash | early | late
  deriving DecidableEq
open Phase

def tick : Phase → Phase
  | flash => early
  | early => late
  | late => flash

def lamp : Phase → Bool
  | flash => true
  | _ => false

def orbit (step : Phase → Phase) : Nat → Phase
  | 0 => flash
  | n+1 => step (orbit step n)

def pulse (n : Nat) := lamp (orbit tick n)

theorem attained :
    Prefix pulse ∧ Tracks (orbit tick) pulse ∧ AtMostThree (orbit tick) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨fun _ _ h => congrArg lamp h,
    fun _ _ h => congrArg tick h⟩, ?_⟩
  intro i j k l
  generalize orbit tick i = a, orbit tick j = b, orbit tick k = c, orbit tick l = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def foil (n : Nat) := if n < 6 then pulse n else false

theorem finite_ambiguity :
    (∀ n, n < 6 → foil n = pulse n) ∧ foil 6 ≠ pulse 6 :=
  ⟨fun n h => ite_eq_left h, by decide⟩

theorem Tracks.shift (k : Tracks r f) {i j : Nat} (e : r i = r j) (d : Nat) :
    r (i+d) = r (j+d) := by
  induction d with
  | zero => exact e
  | succ _ ih => exact k.step ih

def window (f : Nat → Bool) (d i : Nat) : Fin d → Bool :=
  fun z => f (i + z.val)

/-- The first failure of a fixed window rule forces distinct records through
    the start of the failed window. There is no periodicity hypothesis. -/
theorem first_failure {d k : Nat} (predict : (Fin d → Bool) → Bool)
    (past : ∀ i, i < k → predict (window f d i) = f (i+d))
    (fail : predict (window f d k) ≠ f (k+d)) (tr : Tracks r f)
    {i j : Nat} (lt : i < j) (le : j ≤ k) : r i ≠ r j := by
  intro e
  have shifted := tr.shift e (k-j)
  rw [Nat.add_sub_of_le le] at shifted
  have w : window f d (i+(k-j)) = window f d k :=
    funext fun z => tr.read (tr.shift shifted z.val)
  apply fail
  rw [← w, past _ (by omega)]
  exact tr.read (tr.shift shifted d)

def nextBit (w : Fin 2 → Bool) : Bool := !(w 0 || w 1)

theorem pulse_law (n : Nat) : nextBit (window pulse 2 n) = pulse (n+2) := by
  change (!(lamp (orbit tick n) || lamp (tick (orbit tick n)))) =
    lamp (tick (tick (orbit tick n)))
  cases orbit tick n <;> rfl

/-- Dissent from the pulse at index k+2 needs at least k+1 records. -/
theorem dissent {k : Nat} (h : ∀ n, n < k+2 → f n = pulse n)
    (miss : f (k+2) ≠ pulse (k+2)) (tr : Tracks r f)
    {i j : Nat} (lt : i < j) (le : j ≤ k) : r i ≠ r j := by
  have w (n : Nat) (hn : n ≤ k) : window f 2 n = window pulse 2 n :=
    funext fun z => h _ (by omega)
  apply first_failure nextBit _ _ tr lt le
  · intro n hn
    rw [w n (by omega), h _ (by omega), pulse_law]
  · rw [w k (Nat.le_refl _), pulse_law]
    exact Ne.symm miss

/-- Sharp whenever the first missed output is a flash. Freeze at its first
    preceding dark position, so the last record repeats indefinitely. -/
theorem freeze (k : Nat) (flash_due : pulse (k+2) = true) :
    let r := fun n => min n k
    let g := fun n => pulse (r n)
    Tracks r g ∧ (∀ n, r n ≤ k) ∧ (∀ n, n < k+2 → g n = pulse n) ∧
      g (k+2) = false := by
  have dark : pulse k = false ∧ pulse (k+1) = false := by
    rw [← pulse_law] at flash_due
    change (!(pulse k || pulse (k+1))) = true at flash_due
    cases e : pulse k <;> cases d : pulse (k+1) <;> simp_all
  dsimp only
  refine ⟨⟨fun _ _ h => congrArg pulse h, ?_⟩, fun n => Nat.min_le_right n k, ?_, ?_⟩
  · intro i j e
    change min i k = min j k at e
    change min (i+1) k = min (j+1) k
    omega
  · intro n hn
    by_cases hn' : n ≤ k
    · rw [Nat.min_eq_left hn']
    · have : n = k+1 := by omega
      rw [this, Nat.min_eq_right (by omega), dark.1, dark.2]
  · rw [Nat.min_eq_right (by omega), dark.1]

theorem five (h : ∀ n, n < 6 → f n = pulse n) (miss : f 6 = false)
    (tr : Tracks r f) {i j : Nat} (lt : i < j) (le : j ≤ 4) : r i ≠ r j :=
  dissent (k := 4) h (by change f 6 ≠ true; rw [miss]; decide) tr lt le

/-- Native operations of the second language. Words execute left to right. -/
def p : Phase → Phase
  | flash => early
  | early => flash
  | late => late

def q : Phase → Phase
  | flash => flash
  | early => late
  | late => early

def pq (x : Phase) := q (p x)
def qp (x : Phase) := p (q x)

theorem alignment :
    ∀ x, pq (q x) = q (tick x) ∧ qp x = tick x ∧ lamp (q x) = lamp x := by
  intro x
  cases x <;> decide

theorem translations (n : Nat) :
    lamp (orbit pq n) = pulse n ∧ lamp (orbit qp n) = pulse n := by
  have e : orbit pq n = q (orbit tick n) ∧ orbit qp n = orbit tick n := by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      exact ⟨(congrArg pq ih.1).trans (alignment _).1,
        (congrArg qp ih.2).trans (alignment _).2.1⟩
  exact ⟨(congrArg lamp e.1).trans (alignment _).2.2, congrArg lamp e.2⟩

theorem separator :
    lamp (p (orbit pq 1)) ≠ lamp (p (orbit qp 1)) := by decide

theorem no_shorter :
    lamp (orbit id 1) ≠ pulse 1 ∧ lamp (orbit p 2) ≠ pulse 2 ∧
    lamp (orbit q 1) ≠ pulse 1 ∧ lamp (orbit (p ∘ p) 1) ≠ pulse 1 ∧
    lamp (orbit (q ∘ q) 1) ≠ pulse 1 := by decide


/-! ### Fixtures for the hypotheses -/

/-- `bilingual` is not vacuous on the worked example: both translations match
    the left device at reset for every number of uses. -/
theorem reset_match :
    Agree.Match (fun (_ : Unit) => tick) lamp (fun _ => qp) lamp flash flash ∧
    Agree.Match (fun (_ : Unit) => tick) lamp (fun _ => pq) lamp flash flash := by
  have hqp : ∀ (w : List Unit) x, run (fun _ => qp) w x = run (fun _ => tick) w x := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons _ w ih => intro x; exact (congrArg _ (alignment x).2.1).trans (ih _)
  have hpq : ∀ (w : List Unit) x, run (fun _ => pq) w (q x) = q (run (fun _ => tick) w x) := by
    intro w
    induction w with
    | nil => intro _; rfl
    | cons _ w ih => intro x; exact (congrArg (run _ w) (alignment x).1).trans (ih _)
  refine ⟨fun w => by rw [hqp], fun w => ?_⟩
  have e := hpq w flash
  change run (fun _ => pq) w flash = _ at e
  rw [e, (alignment _).2.2]

def isLate : Phase → Bool
  | late => true
  | _ => false

/-- Two learners on one device: the first may press `q` and read the lamp,
    the second has no instruction and reads `isLate`. Neither one's
    distinctions contain the other's. -/
theorem learners_incomparable :
    BehavioralEq (fun (_ : Unit) => q) lamp early late ∧
    ¬ BehavioralEq (fun (_ : Unit) => q) lamp flash early ∧
    BehavioralEq (fun (e : Empty) => e.elim) isLate flash early ∧
    ¬ BehavioralEq (fun (e : Empty) => e.elim) isLate early late := by
  refine ⟨?_, fun h => Bool.noConfusion (h []), ?_, fun h => Bool.noConfusion (h [])⟩
  · apply greatest_invariant_relation _ lamp
      (fun x y => (x = early ∨ x = late) ∧ (y = early ∨ y = late))
    · rintro x y ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> rfl
    · rintro _ x y ⟨hx | hx, hy | hy⟩ <;> subst hx <;> subst hy <;> decide
    · exact ⟨Or.inl rfl, Or.inr rfl⟩
  · intro w
    cases w with
    | nil => rfl
    | cons e _ => exact e.elim

end Pulse
end Apeiron
#print axioms Apeiron.Agree.run_copies
#print axioms Apeiron.Agree.same_copies
#print axioms Apeiron.Agree.factors
#print axioms Apeiron.Agree.refines
#print axioms Apeiron.Agree.revision
#print axioms Apeiron.Agree.bilingual
#print axioms Apeiron.Agree.bilingual_vacuous
#print axioms Apeiron.Words.append_run
#print axioms Apeiron.Words.product_iff
#print axioms Apeiron.Words.suffixAB
#print axioms Apeiron.Pulse.three
#print axioms Apeiron.Pulse.forced
#print axioms Apeiron.Pulse.attained
#print axioms Apeiron.Pulse.finite_ambiguity
#print axioms Apeiron.Pulse.Tracks.shift
#print axioms Apeiron.Pulse.first_failure
#print axioms Apeiron.Pulse.pulse_law
#print axioms Apeiron.Pulse.dissent
#print axioms Apeiron.Pulse.freeze
#print axioms Apeiron.Pulse.five
#print axioms Apeiron.Pulse.alignment
#print axioms Apeiron.Pulse.translations
#print axioms Apeiron.Pulse.separator
#print axioms Apeiron.Pulse.no_shorter
#print axioms Apeiron.Pulse.reset_match
#print axioms Apeiron.Pulse.learners_incomparable
