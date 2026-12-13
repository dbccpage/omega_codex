/-!
# Proposal fidelity core (Discovery/Pfp, piece 1)

Source: `atlas/papers/008_proposal_fidelity_protocol/` at
`cf80c893245e0de65906f4d519d406d766444569` — Paper 012 §3
(PFP-Shape-01 B/C), Paper 013 §2 (scope theorem), and
`non_pfp/010` (authority firewall, coproduct separation).
AuthorityEffect: None.

Terms: finite carriers and declared queries/checkers are supplied;
partial steps are `Option`-valued; checker soundness and any
authorization are separate supplied inputs, never constructed here.
No stochastic, continuum, empirical, or operational-authority claim
is made.  The static factorization criterion (012 §3A) is NOT
restated: it is already owned by
`1.1.0.0.141.ProposalAdmissionBridge`
(`factorization_iff_fiber_constancy`) and the operads ledger SW-01.
Preservation-under-report adequacy is owned by
`Discovery/TransformationDescent` and `Discovery/ObservationalAdequacy`;
authorization adequacy by `0.0.0.0.5.AuthIncompleteness`.  This file
states only the binding residue those owners do not state: pipeline
preservation for partial steps, receipt scope, terminal-sort
separation, and the countermodels showing checked evidence does not
construct authorization or unchecked claims.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Terminal-sort separation (non_pfp/010, AF-01/AF-02 shape)

Authority terminals and residual-evidence terminals are distinct
summands.  Constructor disjointness is the whole proof; no guard
predicate, replay, or operational certification is modelled here. -/

/-- A terminal is an authority terminal iff it lies in the left summand. -/
def IsAuthTerminal {Auth Res : Type} (t : Sum Auth Res) : Prop :=
  ∃ a, t = Sum.inl a

/-- Residual evidence never inhabits the authority summand. -/
theorem residual_not_auth {Auth Res : Type} (r : Res) :
    ¬ IsAuthTerminal (Sum.inr r : Sum Auth Res) := by
  rintro ⟨a, h⟩
  cases h

/-- No extractor promotes every residual terminal to authority,
    provided the residual layer is inhabited.  (Empty-residual
    degenerate case: the hypothesis `r` is exactly what fails.) -/
theorem no_residual_extractor {Auth Res : Type} (r : Res) :
    ¬ (∀ r' : Res, IsAuthTerminal (Sum.inr r' : Sum Auth Res)) :=
  fun h => residual_not_auth r (h r)

/-! ## 2. Pipeline preservation for partial steps (012 §3B)

One carrier `X`, one protected query `Q : X → Y`, partial steps
`f : X → Option X` (`none` = outside the declared domain / failure,
which remains failure).  Heterogeneous carriers and DAG joins are
priced Terms for a later piece, not claimed here. -/

/-- A step preserves the protected query wherever it is defined. -/
def StepPreserves {X Y : Type} (Q : X → Y) (f : X → Option X) : Prop :=
  ∀ x y, f x = some y → Q y = Q x

/-- Run a finite pipeline; failure at any step is terminal failure. -/
def run {X : Type} : List (X → Option X) → X → Option X
  | [], x => some x
  | f :: fs, x => match f x with
    | none => none
    | some y => run fs y

/-- Pipeline preservation: if every step preserves `Q` where defined
    and the pipeline reaches `y` from `x`, then `Q y = Q x`.
    This is sufficiency only; a preserving composite need not have
    preserving steps (see `preserving_composite_steps_may_violate`). -/
theorem run_preserves {X Y : Type} (Q : X → Y) :
    ∀ (steps : List (X → Option X)) (x y : X),
      (∀ f ∈ steps, StepPreserves Q f) → run steps x = some y → Q y = Q x := by
  intro steps
  induction steps with
  | nil => intro x y _ h; injection h with h; rw [← h]
  | cons f fs ih =>
    intro x y hsteps h
    have hf : StepPreserves Q f := hsteps f (List.mem_cons_self)
    have hfs : ∀ g ∈ fs, StepPreserves Q g :=
      fun g hg => hsteps g (List.mem_cons_of_mem f hg)
    simp only [run] at h
    cases hfx : f x with
    | none => rw [hfx] at h; cases h
    | some z =>
      rw [hfx] at h
      exact (ih z y hfs h).trans (hf x z hfx)

/-- Boundary check, empty pipeline: preserves trivially. -/
theorem run_nil {X : Type} (x : X) : run ([] : List (X → Option X)) x = some x :=
  rfl

/-- Boundary check, failure remains failure: a step undefined at the
    input makes the whole pipeline undefined, whatever follows. -/
theorem run_failure_terminal {X : Type} (f : X → Option X)
    (fs : List (X → Option X)) (x : X) (h : f x = none) :
    run (f :: fs) x = none := by
  simp only [run, h]

/-- Direction check: preservation of the composite does NOT imply
    preservation of each step.  Two query-flipping steps compose to
    a preserving pipeline on `Bool`. -/
theorem preserving_composite_steps_may_violate :
    ¬ StepPreserves (fun b : Bool => b) (fun b => some (!b)) ∧
    ∀ x y, run [fun b : Bool => some (!b), fun b => some (!b)] x = some y →
      y = x := by
  constructor
  · intro h
    have := h true false rfl
    exact Bool.noConfusion this
  · intro x y h
    cases x <;> cases y <;> simp [run] at h ⊢ <;> exact h.symm

/-! ### Positive detection: the violation checker fires

A checker that can return "clean" must be shown to fire where a
violation is present, on a declared finite input list. -/

/-- Decidable violation scan over a declared finite list of inputs.
    Returns `true` iff some listed input is defined and changes `Q`.
    Scope: listed inputs only; unlisted inputs are not checked. -/
def violatesOn {X Y : Type} [DecidableEq Y] (Q : X → Y)
    (f : X → Option X) (xs : List X) : Bool :=
  xs.any fun x => match f x with
    | none => false
    | some y => decide (Q y ≠ Q x)

/-- Soundness of the scan: firing exhibits a genuine violation. -/
theorem violatesOn_sound {X Y : Type} [DecidableEq Y] (Q : X → Y)
    (f : X → Option X) (xs : List X) (h : violatesOn Q f xs = true) :
    ∃ x ∈ xs, ∃ y, f x = some y ∧ Q y ≠ Q x := by
  unfold violatesOn at h
  rw [List.any_eq_true] at h
  obtain ⟨x, hx, hfx⟩ := h
  refine ⟨x, hx, ?_⟩
  cases hfy : f x with
  | none => rw [hfy] at hfx; exact Bool.noConfusion hfx
  | some y =>
    rw [hfy] at hfx
    exact ⟨y, rfl, of_decide_eq_true hfx⟩

/-- Positive-detection boundary case: the scan fires on a flipping
    step, and does not fire on the identity step or on an empty
    input list (empty list = no inputs checked, not "preserving"). -/
theorem violatesOn_fires :
    violatesOn (fun b : Bool => b) (fun b => some (!b)) [true, false] = true ∧
    violatesOn (fun b : Bool => b) (fun b => some b) [true, false] = false ∧
    violatesOn (fun b : Bool => b) (fun b => some (!b)) [] = false := by
  decide

/-! ## 3. Receipt scope (013 §2)

A receipt records exactly the checked index set.  Sound checkers
establish the conjunction over checked indices and nothing else. -/

/-- Scope theorem: if every checked index's predicate holds (the
    conclusion of checker soundness on the bound task/witness,
    supplied as a hypothesis), the receipt establishes each checked
    predicate.  Task identity binding is a priced Term: `R` here is
    already bound to one task and witness. -/
theorem receipt_scope {J : Type} (R : J → Prop) (checked : List J)
    (h : ∀ j ∈ checked, R j) : ∀ j ∈ checked, R j := h

/-- Countermodel: checked scope does not extend to an unchecked
    index.  Index `true` is checked and holds; `false` is unchecked
    and its predicate is false.  An additional checked implication
    would be a further Term, not a consequence of the receipt. -/
theorem scope_does_not_extend :
    (∀ j ∈ [true], (fun j : Bool => j = true) j) ∧
    ¬ (fun j : Bool => j = true) false := by
  constructor
  · intro j hj
    simp at hj
    rw [hj]
  · simp

/-- Degenerate case: an empty checked set establishes no predicate,
    even a false one is consistent with the empty receipt. -/
theorem empty_receipt_establishes_nothing :
    (∀ j ∈ ([] : List Bool), (fun _ : Bool => False) j) ∧
    ¬ (fun _ : Bool => False) true := by
  constructor
  · intro j hj; simp at hj
  · exact id

/-! ## 4. Host acceptance and the authorization countermodel (012 §3C)

Proposal, checked evidence, and authorization are separate sorts.
Sound checking plus pipeline preservation yields soundness for the
original task; authorization remains an independent input. -/

/-- A packet keeps the three sorts in distinct fields; no field is
    computed from another by this structure. -/
structure Packet (Proposal Evidence Authorization : Type) where
  proposal : Proposal
  evidence : Evidence
  authorization : Authorization

/-- Field independence: fixing proposal and evidence leaves every
    authorization value attainable.  Hence no function of
    (proposal, evidence) alone recovers authorization in general. -/
theorem authorization_not_determined {P E A : Type}
    (p : P) (e : E) (a₁ a₂ : A) :
    ∃ pkt₁ pkt₂ : Packet P E A,
      pkt₁.proposal = p ∧ pkt₁.evidence = e ∧ pkt₁.authorization = a₁ ∧
      pkt₂.proposal = p ∧ pkt₂.evidence = e ∧ pkt₂.authorization = a₂ :=
  ⟨⟨p, e, a₁⟩, ⟨p, e, a₂⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Concrete countermodel: same proposal, same accepting receipt,
    opposite authorization.  Any decoder from receipt-acceptance to
    authorization is wrong in one of the two worlds. -/
theorem receipt_does_not_construct_authorization :
    ¬ ∃ decode : Bool → Bool,
      decode true = true ∧ decode true = false := by
  rintro ⟨decode, h₁, h₂⟩
  rw [h₁] at h₂
  exact Bool.noConfusion h₂

/-- Host acceptance, finite core: a sound terminal checker
    (acceptance at the reached state implies the protected query
    value is the declared answer) composed with a preserving
    pipeline is sound for the original input.  Binding, join
    checks, and authorization are separate supplied Terms; this
    theorem constructs none of them and claims no completeness:
    a refuse-everything checker satisfies soundness vacuously
    (`refuse_all_sound_but_useless`). -/
theorem host_acceptance_sound {X Y : Type} (Q : X → Y) (answer : Y)
    (steps : List (X → Option X)) (x y : X)
    (hsteps : ∀ f ∈ steps, StepPreserves Q f)
    (hreach : run steps x = some y)
    (hcheck : Q y = answer) :
    Q x = answer :=
  (run_preserves Q steps x y hsteps hreach).symm.trans hcheck

/-- Boundary check: refuse-everything is sound and useless.
    Soundness alone therefore does not establish usefulness,
    completeness, or eventual solution. -/
theorem refuse_all_sound_but_useless :
    (∀ x : Bool, (fun _ : Bool => false) x = true → x = true) ∧
    (∀ x : Bool, (fun _ : Bool => false) x = false) := by
  constructor
  · intro x h; exact Bool.noConfusion h
  · intro x; rfl

/-! ## Axioms audit -/

#print axioms run_nil
#print axioms residual_not_auth
#print axioms no_residual_extractor
#print axioms run_preserves
#print axioms run_failure_terminal
#print axioms preserving_composite_steps_may_violate
#print axioms violatesOn_sound
#print axioms violatesOn_fires
#print axioms receipt_scope
#print axioms scope_does_not_extend
#print axioms empty_receipt_establishes_nothing
#print axioms authorization_not_determined
#print axioms receipt_does_not_construct_authorization
#print axioms host_acceptance_sound
#print axioms refuse_all_sound_but_useless

end Aleph.Discovery.Pfp
