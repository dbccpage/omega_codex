/-
Slice C adversarial controls for PR #1513 (experiments 003/004/005).
STANDALONE REFERENCE MODELS ONLY: these restated definitions do NOT
exercise canonical Aleph implementations. Import-based owner controls are
in AlephOwnerControls.lean (requires the fm/lean Aleph closure).
Standalone Lean 4.33.0, core only: no imports, no Mathlib.

Design rule: no verdict is hardcoded. Every finite verdict below is either
(a) a generic theorem quantified over all carriers/reports/decoders, or
(b) the output of an explicit search/checker (decoder-table search,
obstructed-pair search, trace replay checker, bounded checker) evaluated
by `decide`/`rfl` on enumerated inputs, paired with a positive control so
the checker is shown able to accept as well as reject.
-/

namespace SliceC

/-! ## Core notions (restated minimally; this file imports nothing) -/

/-- `f` factors through report `q`: a total decoder on report values. -/
def Factors {X R Q : Type} (q : X → R) (f : X → Q) : Prop :=
  ∃ d : R → Q, ∀ x, d (q x) = f x

/-- A witnessed obstruction pair. -/
def Obstructed {X R Q : Type} (q : X → R) (f : X → Q) (a b : X) : Prop :=
  q a = q b ∧ f a ≠ f b

theorem obstructed_no_decoder {X R Q : Type} {q : X → R} {f : X → Q} {a b : X}
    (h : Obstructed q f a b) : ¬ Factors q f := by
  rintro ⟨d, hd⟩
  exact h.2 ((hd a).symm.trans ((congrArg d h.1).trans (hd b)))

/-! ## C1/C2. Constant report: nonconstant demand obstructs, constant demand factors

The pair is the control: invariance of the constant report is not by itself
adequacy (C1), and obstruction is not vacuous for constant reports (C2). -/

theorem constant_report_invariant {X : Type} (c : Bool) (τ : X → X) (x : X) :
    (fun _ : X => c) (τ x) = (fun _ : X => c) x := rfl

theorem constant_report_nonconstant_demand {X : Type} {f : X → Bool} {a b : X}
    (h : f a ≠ f b) : ¬ Factors (fun _ : X => false) f :=
  obstructed_no_decoder ⟨rfl, h⟩

theorem constant_demand_factors {X R : Type} (q : X → R) (c : Bool) :
    Factors q (fun _ : X => c) :=
  ⟨fun _ => c, fun _ => rfl⟩

/- Decoder-table search over Bool → Bool: tables are (value at false, value at
true), generated as a product, not listed by hand as verdicts. -/
def bools : List Bool := [false, true]

def allTables : List (Bool × Bool) :=
  bools.flatMap fun u => bools.map fun v => (u, v)

def applyTable (t : Bool × Bool) (x : Bool) : Bool := if x then t.2 else t.1

/-- Search: does some decoder table decode `f` from `q` on every input? -/
def searchDecoder (q f : Bool → Bool) : Bool :=
  allTables.any fun t => bools.all fun x => applyTable t (q x) == f x

/-- The table search is complete: every Bool → Bool is represented. -/
theorem table_complete (d : Bool → Bool) :
    ∃ t ∈ allTables, ∀ x, applyTable t x = d x := by
  refine ⟨(d false, d true), ?_, fun x => by cases x <;> rfl⟩
  simp [allTables, bools]
  cases d false <;> cases d true <;> simp

theorem search_c1_constant_report_id_demand :
    searchDecoder (fun _ => false) id = false := by decide

theorem search_c2_constant_report_constant_demand :
    searchDecoder (fun _ => false) (fun _ => true) = true := by decide

theorem search_positive_id_id : searchDecoder id id = true := by decide

/-! ## C3. Invertible presentation change preserves factorization and obstruction -/

structure Bij (A B : Type) where
  fwd : A → B
  bwd : B → A
  fwd_bwd : ∀ y, fwd (bwd y) = y
  bwd_fwd : ∀ x, bwd (fwd x) = x

theorem bij_injective {A B : Type} (e : Bij A B) : Function.Injective e.fwd := by
  intro x y h
  have h' := congrArg e.bwd h
  rwa [e.bwd_fwd x, e.bwd_fwd y] at h'

/-- Re-presenting report values through a bijection neither creates nor
destroys a decoder. Both directions are proved; neither is assumed. -/
theorem factors_transport_bij {X R R' Q : Type} (e : Bij R R')
    (q : X → R) (f : X → Q) :
    Factors (fun x => e.fwd (q x)) f ↔ Factors q f := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨fun r => d (e.fwd r), hd⟩
  · rintro ⟨d, hd⟩
    refine ⟨fun r' => d (e.bwd r'), fun x => ?_⟩
    show d (e.bwd (e.fwd (q x))) = f x
    rw [e.bwd_fwd (q x)]
    exact hd x

theorem obstructed_transport_bij {X R R' Q : Type} (e : Bij R R')
    (q : X → R) (f : X → Q) (a b : X) :
    Obstructed (fun x => e.fwd (q x)) f a b ↔ Obstructed q f a b := by
  constructor
  · intro h
    exact ⟨bij_injective e h.1, h.2⟩
  · intro h
    exact ⟨congrArg e.fwd h.1, h.2⟩

/-- Exact recovery (left inverse) retains the equality criterion. -/
theorem exact_recovery_retains {X Y : Type} (enc : X → Y) (dec : Y → X)
    (h : ∀ x, dec (enc x) = x) (a b : X) (hab : a = b) :
    dec (enc a) = dec (enc b) := by rw [h a, h b]; exact hab

def notBij : Bij Bool Bool :=
  ⟨Bool.not, Bool.not, fun y => by cases y <;> rfl, fun x => by cases x <;> rfl⟩

/-- Computed: identity report re-presented by negation still decodes `id`
(the search finds the negation table); constant report re-presented by
negation still does not decode `id`. -/
theorem search_c3_invertible_positive :
    searchDecoder (fun x => notBij.fwd (id x)) id = true := by decide

theorem search_c3_invertible_obstructed_stays :
    searchDecoder (fun _ => notBij.fwd false) id = false := by decide

/-! ## C4. Noninvertible collapse destroys factorization and exact recovery -/

/-- Any post-processing that identifies the report values at `a, b` while the
demand separates them destroys every decoder, whatever factored before. -/
theorem collapse_destroys {X R S Q : Type} (q : X → R) (c : R → S) (f : X → Q)
    {a b : X} (hc : c (q a) = c (q b)) (hf : f a ≠ f b) :
    ¬ Factors (fun x => c (q x)) f :=
  obstructed_no_decoder ⟨hc, hf⟩

/-- A collapsing encoding has no retraction at all (quantified over decoders). -/
theorem collapse_no_retraction {X Y : Type} (enc : X → Y) {a b : X}
    (hab : a ≠ b) (henc : enc a = enc b) :
    ¬ ∃ dec : Y → X, ∀ x, dec (enc x) = x := by
  rintro ⟨dec, hdec⟩
  exact hab ((hdec a).symm.trans ((congrArg dec henc).trans (hdec b)))

/-- Computed instance: `id` factors through `id` (search accepts), but after
the constant collapse the same search rejects every table. -/
theorem search_c4_before_collapse : searchDecoder id id = true := by decide

theorem search_c4_after_collapse :
    searchDecoder (fun x => (fun _ : Bool => false) (id x)) id = false := by decide

theorem collapse_bool_no_retraction :
    ¬ ∃ dec : Bool → Bool, ∀ x, dec ((fun _ : Bool => false) x) = x :=
  collapse_no_retraction _ (by decide : (false : Bool) ≠ true) rfl

/-! ## C5/C6. Joint reports: sufficient, and insufficient

Carrier `Bool × Bool`, demand = first coordinate. Parity report and second
coordinate are each insufficient alone; jointly they suffice, and neither
joint component is the demand itself (contrast C10). -/

def parity (p : Bool × Bool) : Bool := xor p.1 p.2

theorem parity_alone_insufficient : ¬ Factors parity Prod.fst :=
  obstructed_no_decoder (a := (false, true)) (b := (true, false)) ⟨by decide, by decide⟩

theorem second_alone_insufficient :
    ¬ Factors (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool) :=
  obstructed_no_decoder (a := (false, false)) (b := (true, false)) ⟨rfl, by decide⟩

theorem joint_parity_second_sufficient :
    Factors (fun p : Bool × Bool => (parity p, p.2)) Prod.fst :=
  ⟨fun r => xor r.1 r.2, fun p => by cases p with | mk u v => cases u <;> cases v <;> rfl⟩

/-- Joint insufficiency: duplicating a report adds nothing. -/
theorem joint_duplicate_insufficient :
    ¬ Factors (fun p : Bool × Bool => (p.1, p.1)) Prod.snd :=
  obstructed_no_decoder (a := (false, false)) (b := (false, true)) ⟨rfl, by decide⟩

/-- Generic form: joint factorization is exactly constancy on joint fibers
(necessity direction, choice-free; sufficiency is the realized decoder, C7). -/
theorem factors_joint_imp_joint_fiber_const {X R S Q : Type}
    {q : X → R} {s : X → S} {f : X → Q}
    (h : Factors (fun x => (q x, s x)) f) :
    ∀ a b, q a = q b → s a = s b → f a = f b := by
  obtain ⟨d, hd⟩ := h
  intro a b hq hs
  rw [← hd a, ← hd b]
  show d (q a, s a) = d (q b, s b)
  rw [hq, hs]

/-- Note the joint condition is strictly weaker than constancy on each
report's fibers separately: parity and second-coordinate each fail alone
(above) yet jointly suffice. Any ledger wording "constant on the fibers of
each" for the joint theorem is therefore false as stated. -/
theorem joint_weaker_than_each :
    (¬ Factors parity Prod.fst) ∧ (¬ Factors (Prod.snd : Bool × Bool → Bool) (Prod.fst : Bool × Bool → Bool)) ∧
      Factors (fun p : Bool × Bool => (parity p, p.2)) Prod.fst :=
  ⟨parity_alone_insufficient, second_alone_insufficient, joint_parity_second_sufficient⟩

/- Obstructed-pair search over the enumerated carrier: computed witnesses. -/
def pairs4 : List (Bool × Bool) :=
  bools.flatMap fun u => bools.map fun v => (u, v)

def obstructedPairExists {R Q : Type} [DecidableEq R] [DecidableEq Q]
    (q : Bool × Bool → R) (f : Bool × Bool → Q) : Bool :=
  pairs4.any fun a => pairs4.any fun b => decide (q a = q b) && decide (f a ≠ f b)

theorem search_c5_parity_obstructed :
    obstructedPairExists parity Prod.fst = true := by decide

theorem search_c6_duplicate_joint_obstructed :
    obstructedPairExists (fun p => (p.1, p.1)) Prod.snd = true := by decide

/-- Positive control for the pair search: a demand that is a function of the
report has no obstructed pair. -/
theorem search_pair_positive_control :
    obstructedPairExists Prod.fst Prod.fst = false := by decide

/-! ## C7. Realized decoder vs ambient total decoder

A decoder on the realized image (kernel quotient) exists exactly under fiber
constancy. It does NOT in general yield a canonical ambient total decoder:
(i) with empty codomain no total decoder on ambient report values exists at
all, although the realized decoder does; (ii) off the realized image a total
extension, when one exists, is not determined by the realized data. -/

def kernelSetoid {X R : Type} (q : X → R) : Setoid X where
  r a b := q a = q b
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The realized image of `q`, as its kernel quotient. -/
def Realized {X R : Type} (q : X → R) : Type := Quotient (kernelSetoid q)

theorem realized_decoder_of_fiber_const {X R Q : Type} (q : X → R) (f : X → Q)
    (h : ∀ a b, q a = q b → f a = f b) :
    ∃ decode : Realized q → Q, ∀ x, decode (Quotient.mk (kernelSetoid q) x) = f x :=
  ⟨Quotient.lift f (fun a b hab => h a b hab), fun _ => rfl⟩

theorem fiber_const_of_realized_decoder {X R Q : Type} (q : X → R) (f : X → Q)
    (h : ∃ decode : Realized q → Q,
      ∀ x, decode (Quotient.mk (kernelSetoid q) x) = f x) :
    ∀ a b, q a = q b → f a = f b := by
  obtain ⟨decode, hd⟩ := h
  intro a b hab
  rw [← hd a, ← hd b]
  exact congrArg decode (Quotient.sound hab)

/-- (i) Realized decoder exists, ambient total decoder does not. -/
theorem realized_without_ambient_total :
    (∃ decode : Realized (fun _e : Empty => ()) → Empty,
      ∀ x, decode (Quotient.mk _ x) = x) ∧
    ¬ ∃ d : Unit → Empty, ∀ x : Empty, d ((fun _e : Empty => ()) x) = x := by
  constructor
  · exact realized_decoder_of_fiber_const _ _ (fun a => a.elim)
  · rintro ⟨d, _⟩
    exact (d ()).elim

/-- (ii) Two ambient total decoders agree on the realized image (here only
`false` is realized) and both factor the demand, yet differ off-image:
realized data does not determine an ambient total decoder. -/
theorem ambient_extension_not_determined :
    (∀ x : Bool, (fun _ : Bool => false) ((fun _ : Bool => false) x)
        = (fun _ : Bool => false) x) ∧
    (∀ x : Bool, id ((fun _ : Bool => false) x) = (fun _ : Bool => false) x) ∧
    (fun _ : Bool => false) ≠ id := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro h
  have := congrFun h true
  exact Bool.false_ne_true this

/-! ## C8/C13. Correct answer without checked derivation; invalid replay certs

A small executable proof checker. A certificate is a trace of claimed facts;
each step must be a theory fact or a rule conclusion whose premises occur
earlier in the trace. Soundness is proved, so acceptance is evidence;
rejection of the tampered certificates below is computed by the checker. -/

inductive Derivable (facts : List Nat) (rules : List (List Nat × Nat)) : Nat → Prop where
  | fact (a : Nat) (h : a ∈ facts) : Derivable facts rules a
  | rule (premises : List Nat) (conclusion : Nat)
      (h : (premises, conclusion) ∈ rules)
      (hp : ∀ p ∈ premises, Derivable facts rules p) :
      Derivable facts rules conclusion

def memB (a : Nat) (l : List Nat) : Bool := l.any (· == a)

theorem memB_iff {a : Nat} {l : List Nat} : memB a l = true ↔ a ∈ l := by
  simp [memB, List.any_eq_true]

/-- Replay checker: fold the trace, admitting a step only if it is a fact or
follows by a rule from already-admitted steps. -/
def checkFrom (facts : List Nat) (rules : List (List Nat × Nat)) :
    List Nat → List Nat → Bool
  | _, [] => true
  | known, x :: xs =>
      (memB x facts ||
        rules.any fun r => (r.2 == x) && r.1.all fun p => memB p known) &&
      checkFrom facts rules (x :: known) xs

def replayCert (facts : List Nat) (rules : List (List Nat × Nat))
    (goal : Nat) (cert : List Nat) : Bool :=
  checkFrom facts rules [] cert && memB goal cert

/-- Soundness: every step of an accepted trace is derivable. -/
theorem checkFrom_sound {facts : List Nat} {rules : List (List Nat × Nat)} :
    ∀ (known trace : List Nat),
      (∀ k ∈ known, Derivable facts rules k) →
      checkFrom facts rules known trace = true →
      ∀ x ∈ trace, Derivable facts rules x := by
  intro known trace
  induction trace generalizing known with
  | nil => intro _ _ x hx; cases hx
  | cons y ys ih =>
      intro hknown hcheck x hx
      simp only [checkFrom, Bool.and_eq_true, Bool.or_eq_true] at hcheck
      have hy : Derivable facts rules y := by
        rcases hcheck.1 with hfact | hrule
        · exact Derivable.fact y (memB_iff.mp hfact)
        · rw [List.any_eq_true] at hrule
          obtain ⟨r, hr, hrx⟩ := hrule
          rw [Bool.and_eq_true] at hrx
          have hconcl : r.2 = y := by simpa using hrx.1
          have hprem : ∀ p ∈ r.1, Derivable facts rules p := by
            intro p hp
            rw [List.all_eq_true] at hrx
            exact hknown p (memB_iff.mp (hrx.2 p hp))
          have := Derivable.rule r.1 r.2 hr hprem
          rwa [hconcl] at this
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hy
      · exact ih (y :: known)
          (fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hk'
            · exact hy
            · exact hknown k hk')
          hcheck.2 x hx'

theorem replayCert_sound {facts : List Nat} {rules : List (List Nat × Nat)}
    {goal : Nat} {cert : List Nat}
    (h : replayCert facts rules goal cert = true) :
    Derivable facts rules goal := by
  simp only [replayCert, Bool.and_eq_true] at h
  exact checkFrom_sound [] cert (fun k hk => by cases hk) h.1 goal (memB_iff.mp h.2)

/-- C8: the hardcoded answer is correct and no certificate whatsoever is
accepted for it in the empty theory (quantified over all certs). -/
theorem correct_answer_no_checked_derivation (a : Nat) :
    ((fun _ : Unit => a) () = a) ∧
      ∀ cert : List Nat, replayCert [] [] a cert = false := by
  refine ⟨rfl, fun cert => ?_⟩
  cases cert with
  | nil => rfl
  | cons x xs => rfl

/-- Positive control: the genuine lesson is accepted and, by soundness,
derives the goal. -/
theorem valid_cert_accepted :
    replayCert [0] [([0], 1)] 1 [0, 1] = true := by decide

theorem valid_cert_derives : Derivable [0] [([0], 1)] 1 :=
  replayCert_sound valid_cert_accepted

/-- C13: invalid certificates are rejected by computation, including one
whose final entry is the correct answer with no valid step behind it,
a reordered trace, a wrong conclusion, and a goal the cert never reaches. -/
theorem invalid_certs_rejected :
    replayCert [0] [([0], 1)] 1 [1] = false ∧        -- correct answer, no derivation
    replayCert [0] [([0], 1)] 1 [1, 0] = false ∧     -- reordered steps
    replayCert [0] [([0], 1)] 2 [0, 2] = false ∧     -- tampered conclusion
    replayCert [0] [([0], 1)] 2 [0, 1] = false ∧     -- goal not in cert
    replayCert [0] [([0], 1)] 1 [] = false := by decide

/-- Exhaustive bounded search: all traces over {0,1,2} of length ≤ 2 are
generated and checked; none is accepted in the empty theory, and at least
one is accepted in the genuine theory. -/
def tracesUpTo2 : List (List Nat) :=
  [] :: ([0, 1, 2].flatMap fun a =>
    [a] :: ([0, 1, 2].map fun b => [a, b]))

theorem exhaustive_empty_theory_no_cert :
    tracesUpTo2.all (fun cert => !replayCert [] [] 1 cert) = true := by decide

theorem tracesUpTo2_includes_empty_and_count :
    ([] : List Nat) ∈ tracesUpTo2 ∧ tracesUpTo2.length = 13 := by decide

theorem exhaustive_genuine_theory_has_cert :
    tracesUpTo2.any (fun cert => replayCert [0] [([0], 1)] 1 cert) = true := by decide

/-! ## C9. Repetition success, transfer failure (exhaustive over surfaces/inputs) -/

/-- Target: identity on the rehearsed surface (`false`), negation on the
transfer surface (`true`). Shortcut memorizes the rehearsed surface;
structural rule implements the surface-dependent criterion. -/
def target (surface input : Bool) : Bool := if surface then !input else input
def shortcut (_surface input : Bool) : Bool := input
def structural (surface input : Bool) : Bool := if surface then !input else input

theorem repetition_success_transfer_fail :
    (∀ x : Bool, shortcut false x = target false x) ∧
    (∃ x : Bool, shortcut true x ≠ target true x) ∧
    (∀ s x : Bool, structural s x = target s x) := by decide

/-- Computed form: rehearsal success count over repeated trials is total,
transfer success count is not; the counts are computed, not asserted. -/
def successCount (rule : Bool → Bool → Bool) (surface : Bool)
    (trials : List Bool) : Nat :=
  (trials.filter fun x => rule surface x == target surface x).length

theorem repetition_counts :
    successCount shortcut false (List.replicate 10 true ++ List.replicate 10 false) = 20 ∧
    successCount shortcut true [false, true] = 0 ∧
    successCount structural true [false, true] = 2 := by decide

/-! ## C10/C11. Obstruction with repair; obstruction with exhausted pool

C10 is `joint_parity_second_sufficient` (repair by a side record that is not
the demand). The control below shows why that qualification is load-bearing:
adjoining the demand itself always "repairs", for every report and demand,
so a repair theorem of that shape is vacuous as curriculum evidence. -/

theorem joint_with_demand_always_factors {X R Q : Type} (q : X → R) (f : X → Q) :
    Factors (fun x => (q x, f x)) f :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- C11 generic: if every candidate in the pool agrees on the witnessed pair,
no pool member repairs the obstruction. -/
theorem exhausted_pool_no_repair {X R Q S : Type} {q : X → R} {f : X → Q}
    {a b : X} (hq : q a = q b) (hf : f a ≠ f b)
    (pool : List (X → S)) (hpool : ∀ s ∈ pool, s a = s b) :
    ∀ s ∈ pool, ¬ Factors (fun x => (q x, s x)) f := by
  intro s hs
  apply obstructed_no_decoder (a := a) (b := b)
  exact ⟨Prod.ext hq (hpool s hs), hf⟩

/-- Computed pool instance: constant, parity itself, conjunction, disjunction
all agree on the witnessed pair `(false,true)/(true,false)` for the parity
report / first-coordinate demand, so the pool is exhausted; the repairing
side record (second coordinate) is checked to separate the pair, showing
the pool check can distinguish. -/
def pool : List (Bool × Bool → Bool) :=
  [fun _ => false, parity, fun p => p.1 && p.2, fun p => p.1 || p.2]

theorem pool_exhausted_computed :
    pool.all (fun s => s (false, true) == s (true, false)) = true ∧
    Prod.snd (false, true) ≠ Prod.snd (true, false) := by decide

theorem pool_no_repair :
    ∀ s ∈ pool, ¬ Factors (fun p : Bool × Bool => (parity p, s p)) Prod.fst :=
  exhausted_pool_no_repair (a := (false, true)) (b := (true, false))
    (by decide) (by decide) pool (by
    intro s hs
    simp only [pool, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> rfl)

/-! ## C12. Budget refusal is not impossibility -/

inductive Verdict where
  | supported | refuted | refusedBudget | poolRefused
  deriving DecidableEq, Repr

def boundedCheck (budget needed : Nat) (targetHolds : Bool) : Verdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported else .refuted

/-- Refusal under short budget is independent of whether the target holds:
it carries no information about truth, hence is not a refutation. -/
theorem budget_refusal_no_information {budget needed : Nat}
    (h : budget < needed) (t : Bool) :
    boundedCheck budget needed t = .refusedBudget ∧
    boundedCheck budget needed t ≠ .refuted ∧
    boundedCheck budget needed t ≠ .supported := by
  simp [boundedCheck, h]

/-- The same task that is budget-refused has an existing decoder and is
supported once the budget suffices: refusal ≠ impossibility. -/
theorem budget_refusal_not_impossibility :
    boundedCheck 0 1 true = .refusedBudget ∧
    Factors (id : Bool → Bool) id ∧
    boundedCheck 1 1 true = .supported ∧
    boundedCheck 0 1 false = .refusedBudget ∧
    Verdict.refusedBudget ≠ Verdict.poolRefused ∧
    Verdict.refusedBudget ≠ Verdict.refuted := by
  refine ⟨by decide, ⟨id, fun _ => rfl⟩, by decide, by decide, by decide, by decide⟩

end SliceC

/- Axiom audit: expect no axioms, or only propext/Quot.sound where Quotient is used. -/
#print axioms SliceC.obstructed_no_decoder
#print axioms SliceC.constant_report_nonconstant_demand
#print axioms SliceC.constant_demand_factors
#print axioms SliceC.table_complete
#print axioms SliceC.factors_transport_bij
#print axioms SliceC.obstructed_transport_bij
#print axioms SliceC.collapse_destroys
#print axioms SliceC.collapse_no_retraction
#print axioms SliceC.joint_parity_second_sufficient
#print axioms SliceC.joint_weaker_than_each
#print axioms SliceC.realized_decoder_of_fiber_const
#print axioms SliceC.realized_without_ambient_total
#print axioms SliceC.ambient_extension_not_determined
#print axioms SliceC.checkFrom_sound
#print axioms SliceC.replayCert_sound
#print axioms SliceC.correct_answer_no_checked_derivation
#print axioms SliceC.valid_cert_derives
#print axioms SliceC.invalid_certs_rejected
#print axioms SliceC.repetition_success_transfer_fail
#print axioms SliceC.joint_with_demand_always_factors
#print axioms SliceC.exhausted_pool_no_repair
#print axioms SliceC.pool_no_repair
#print axioms SliceC.budget_refusal_no_information
#print axioms SliceC.budget_refusal_not_impossibility
