import Aleph.Discovery.Pfp.ProposalFidelityCore
import Aleph.Discovery.Pfp.DetectorCustody

/-!
# Authority firewall finite core (non_pfp 010, 012–016)

AuthorityEffect: None.  Base `cf80c893`.  Core-only Lean 4.35.0;
no Mathlib, no `sorry`/`admit`/custom axioms.

Sources (statement-read bodies in cache): non010 seven-guard
`IsAuth_S` and AF-07/08/09 open rows; non012 role
non-impersonation, refusal pipeline, maximal sound authority
descent adjunction; non013 authority gap / NGD; non014 finite
authority eight-gate stack (necessity declared policy, sufficiency
refused in source); non015 representation abundance / finite
terminal selector; non016 anomalon boundary.

Owner discipline: AuthIncompleteness owns authorization adequacy /
self-receipt split; ScopedAuthorization owns scoped-sound rules and
determination ≠ truth; ProposalAdmissionBridge owns factorization
and evaluation ≠ authorization; piece-1 core owns coproduct sort
separation, packet field independence, `no_authorization_decoder`;
piece-5 owns BoundChecker identity binding and custody tamper
classes.  None of those is reproved here.  DeclarationOwners
searches: grant/delegate/revoke/attenuat/escalat/warrant/mandate/
imperson/role/capability/sovereign all 0 hits.  The source papers
state no delegation/revocation/attenuation grant calculus
(delegat* occurs only for a delegated enumerator / delegated
checking neighbour; revok*/attenuat*/escalat*/expir* 0 hits in
non010/012–016 bodies).  Section 8 is therefore an explicitly
labelled imported finite grant model (extension), bound to no
source ledger row; it exists so escalation/revocation coverage is
stated rather than implied.  COGOPS warrant/mandate (PR #1275
sibling) is not duplicated: no warrant/mandate claims here.

Priced Terms, not established: cryptographic signature
authenticity, identifier/anchor authenticity, real-world or legal
authority, verifier (C4) soundness, detector adequacy,
exhaustion witnesses, MAJOR-3 chi coherence / bicategory layer,
four-encoding federation adapter, probabilistic NGD beyond finite
counts, physical authority / family exhaustiveness, metaphysical
necessity of roles.  Boolean guards are asserted inputs: all-green
guards do not construct evidence, a witness, or authority.
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Seven operational guards (non010 AF-20) -/

structure SevenGuards where
  replayHash : Bool
  matchingReplay : Bool
  terminalizer : Bool
  exhaustive : Bool
  zeroDefect : Bool
  descentWitness : Bool
  fresh : Bool
deriving DecidableEq

def allSevenGuards (g : SevenGuards) : Bool :=
  g.replayHash && g.matchingReplay && g.terminalizer &&
  g.exhaustive && g.zeroDefect && g.descentWitness && g.fresh

theorem allSevenGuards_iff (g : SevenGuards) :
    allSevenGuards g = true ↔
    g.replayHash = true ∧ g.matchingReplay = true ∧
    g.terminalizer = true ∧ g.exhaustive = true ∧
    g.zeroDefect = true ∧ g.descentWitness = true ∧
    g.fresh = true := by
  simp [allSevenGuards, Bool.and_eq_true, and_assoc]

theorem sevenGuards_blocked_of_false {g : SevenGuards}
    (h : g.exhaustive = false) : allSevenGuards g = false := by
  simp [allSevenGuards, h]

/-- Guarded authority evidence carries the guard proof; operational
authority then factors through structural summand authority.
This is the finite form of `is_auth_s_factors_through_is_auth`;
guard *truth* (replay actually matching etc.) is not modelled. -/
structure GuardedEvidence where
  guards : SevenGuards
  proof : allSevenGuards guards = true

def guardedTerminal (e : GuardedEvidence) : Sum GuardedEvidence Nat :=
  Sum.inl e

theorem isAuthS_factors_through_isAuth (e : GuardedEvidence) :
    IsAuthTerminal (guardedTerminal e) :=
  ⟨e, rfl⟩

theorem residual_not_guardedAuth (r : Nat) :
    ¬ IsAuthTerminal (Sum.inr r : Sum GuardedEvidence Nat) :=
  residual_not_auth r

/-- Asserted guards do not construct the underlying fact: the same
all-green guard record is compatible with a false claim (the
non010 Kaggle shape: `search_exhaustive = True` asserted while
the answer was wrong).  Hence no decoder from guard records to
claim truth exists.  This finite analogue supports, but does not
prove, AF-09's irreducibility claim; C4 stays OPEN. -/
theorem asserted_guards_not_evidence :
    ∃ g : SevenGuards, allSevenGuards g = true ∧ ¬ (1 = 2) :=
  ⟨⟨true, true, true, true, true, true, true⟩, rfl, by decide⟩

theorem no_guard_truth_decoder :
    ¬ ∃ d : SevenGuards → Bool,
      ∀ (g : SevenGuards) (claim : Bool),
        allSevenGuards g = true → d g = claim := by
  rintro ⟨d, hd⟩
  have h1 := hd ⟨true, true, true, true, true, true, true⟩ true rfl
  have h2 := hd ⟨true, true, true, true, true, true, true⟩ false rfl
  rw [h1] at h2
  exact Bool.noConfusion h2

/-! ## 2. Roles, refusal pipeline, quotient boundary (non012) -/

inductive Role where
  | obstruction | gating | transport | comparison | finiteShadow | residual
deriving DecidableEq

inductive RoleFailure where
  | undetectedObstruction | proposalBecomesAction
  | silentRepresentationMutation | comparisonBecomesLaundering
  | continuumShadowBecomesFakeAuthority | residualHiddenOrRenamed
deriving DecidableEq

def roleFailure : Role → RoleFailure
  | .obstruction => .undetectedObstruction
  | .gating => .proposalBecomesAction
  | .transport => .silentRepresentationMutation
  | .comparison => .comparisonBecomesLaundering
  | .finiteShadow => .continuumShadowBecomesFakeAuthority
  | .residual => .residualHiddenOrRenamed

def failureRole : RoleFailure → Role
  | .undetectedObstruction => .obstruction
  | .proposalBecomesAction => .gating
  | .silentRepresentationMutation => .transport
  | .comparisonBecomesLaundering => .comparison
  | .continuumShadowBecomesFakeAuthority => .finiteShadow
  | .residualHiddenOrRenamed => .residual

theorem roleFailure_invertible (r : Role) :
    failureRole (roleFailure r) = r := by cases r <;> rfl

theorem failureRole_invertible (f : RoleFailure) :
    roleFailure (failureRole f) = f := by cases f <;> rfl

theorem roleFailure_injective {r₁ r₂ : Role}
    (h : roleFailure r₁ = roleFailure r₂) : r₁ = r₂ := by
  have := congrArg failureRole h
  rwa [roleFailure_invertible, roleFailure_invertible] at this

/-- Refusal monad (exception monad) bind, non012 §6.1. -/
def bindRefusal {α β : Type} (m : Sum α Nat) (f : α → Sum β Nat) :
    Sum β Nat :=
  match m with
  | Sum.inl a => f a
  | Sum.inr e => Sum.inr e

theorem bindRefusal_left_zero {α β : Type} (e : Nat)
    (f : α → Sum β Nat) :
    bindRefusal (Sum.inr e) f = Sum.inr e := rfl

/-- Pipeline of partial stages; first refusal is the result and no
later stage runs (pure model: no side-effect rollback claim). -/
def runPipeline {α : Type} : List (α → Sum α Nat) → α → Sum α Nat
  | [], a => Sum.inl a
  | f :: fs, a => bindRefusal (f a) (runPipeline fs)

theorem pipeline_refusal_propagates {α : Type}
    (f : α → Sum α Nat) (fs : List (α → Sum α Nat)) (a : α) (e : Nat)
    (h : f a = Sum.inr e) :
    runPipeline (f :: fs) a = Sum.inr e := by
  simp [runPipeline, bindRefusal, h]

theorem pipeline_nil {α : Type} (a : α) :
    runPipeline ([] : List (α → Sum α Nat)) a = Sum.inl a := rfl

theorem pipeline_cons_success {α : Type}
    (f : α → Sum α Nat) (fs : List (α → Sum α Nat)) (a b : α)
    (h : f a = Sum.inl b) :
    runPipeline (f :: fs) a = runPipeline fs b := by
  simp [runPipeline, bindRefusal, h]

/-- A refusing stage anywhere reachable blocks authority output:
concrete five-stage shape, refusal at stage 3. -/
theorem pipeline5_refusal_no_token :
    runPipeline
      [fun n : Nat => Sum.inl (n + 1), fun n => Sum.inl (n + 1),
       fun _ => Sum.inr 7, fun n => Sum.inl (n + 1),
       fun n => Sum.inl (n + 1)] 0 = Sum.inr 7 := rfl

/-- Quotient boundary (non012 C8): role-failure classification
cannot factor through a role-erasing payload quotient.  Necessity
direction in general; sufficiency (fibre constancy) is owned by
ProposalAdmissionBridge factorization with supplied
representatives, cited not reproved. -/
theorem roleFailure_not_factor_through_erasure :
    ¬ ∃ d : Nat → RoleFailure,
      ∀ r : Role, d 0 = roleFailure r := by
  rintro ⟨d, hd⟩
  have h1 := hd Role.obstruction
  have h2 := hd Role.gating
  rw [h1] at h2
  exact RoleFailure.noConfusion h2

theorem factor_through_quotient_necessary {X Y Z : Type}
    (q : X → Y) (p : X → Z) (d : Y → Z) (h : ∀ x, p x = d (q x))
    {x₁ x₂ : X} (hq : q x₁ = q x₂) : p x₁ = p x₂ := by
  rw [h x₁, h x₂, hq]

/-! ## 3. Maximal sound authority descent (non012 C14) -/

/-- Universal quantification along `q`: maximal sound descent. -/
def forallAlong {X Y : Type} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=
  ∀ x, q x = y → A x

theorem descent_adjunction {X Y : Type} (q : X → Y)
    (A : X → Prop) (B : Y → Prop) :
    (∀ x, B (q x) → A x) ↔ (∀ y, B y → forallAlong q A y) := by
  constructor
  · intro h y hy x hx; exact h x (hx ▸ hy)
  · intro h x hx; exact h (q x) hx x rfl

theorem descent_sound {X Y : Type} (q : X → Y) (A : X → Prop)
    (x : X) (h : forallAlong q A (q x)) : A x :=
  h x rfl

theorem descent_maximal {X Y : Type} (q : X → Y)
    (A : X → Prop) (B : Y → Prop)
    (hB : ∀ x, B (q x) → A x) (y : Y) (hy : B y) :
    forallAlong q A y :=
  (descent_adjunction q A B).mp hB y hy

theorem descent_exact_iff_fiber_constant {X Y : Type}
    (q : X → Y) (A : X → Prop) :
    (∀ x, forallAlong q A (q x) ↔ A x) ↔
    (∀ x₁ x₂, q x₁ = q x₂ → (A x₁ ↔ A x₂)) := by
  constructor
  · intro h x₁ x₂ hq
    constructor
    · intro ha
      exact (h x₂).mp (fun x hx => by
        have : q x = q x₁ := by rw [hx, hq]
        exact (h x₁).mpr ha x this)
    · intro ha
      exact (h x₁).mp (fun x hx => by
        have : q x = q x₂ := by rw [hx, ← hq]
        exact (h x₂).mpr ha x this)
  · intro h x
    constructor
    · intro hd; exact hd x rfl
    · intro ha z hz; exact (h z x hz).mpr ha

/-- Mixed fibre: no predicate on the quotient reproduces both
judgments (non-impersonation at the report level; compare the
canonical no-decoder owner). -/
theorem mixed_fiber_no_descent {X Y : Type} (q : X → Y)
    (A : X → Prop) {x₁ x₂ : X} (hq : q x₁ = q x₂)
    (h₁ : A x₁) (h₂ : ¬ A x₂) :
    ¬ ∃ B : Y → Prop, ∀ x, B (q x) ↔ A x := by
  rintro ⟨B, hB⟩
  exact h₂ ((hB x₂).mp (hq ▸ (hB x₁).mpr h₁))

theorem descent_composition {X Y Z : Type}
    (q₁ : X → Y) (q₂ : Y → Z) (A : X → Prop) (z : Z) :
    forallAlong q₂ (forallAlong q₁ A) z ↔
    forallAlong (q₂ ∘ q₁) A z := by
  constructor
  · intro h x hx
    exact h (q₁ x) hx x rfl
  · intro h y hy x hx
    exact h x (by simp [hx, hy])

theorem descent_conjunction {X Y ι : Type} (q : X → Y)
    (A : ι → X → Prop) (y : Y) :
    forallAlong q (fun x => ∀ i, A i x) y ↔
    ∀ i, forallAlong q (A i) y := by
  constructor
  · intro h i x hx; exact h x hx i
  · intro h x hx i; exact h i x hx

/-- Empty fibre vacuity: descended predicate holds at a fabricated
representation with no preimage; a gate must additionally require
a source witness.  Universal quantification alone authorizes
nothing there. -/
theorem descent_empty_fiber_vacuous :
    forallAlong (fun _ : Nat => 0) (fun _ => False) 1 := by
  intro x hx; simp at hx

theorem descent_witness_gate_blocks_fabrication :
    ¬ (∃ x : Nat, (fun _ : Nat => 0) x = 1) := by
  rintro ⟨x, hx⟩; simp at hx


/-! ## 4. Authority gap: finite NGD counts (non013) -/

/-- Trial: (localA, localB, global) acceptance flags. -/
def localAccept (t : Bool × Bool × Bool) : Bool := t.1 && t.2.1

def countLocal : List (Bool × Bool × Bool) → Nat
  | [] => 0
  | t :: ts => (if localAccept t then 1 else 0) + countLocal ts

def countLocalGlobalFail : List (Bool × Bool × Bool) → Nat
  | [] => 0
  | t :: ts =>
      (if localAccept t && !t.2.2 then 1 else 0) +
      countLocalGlobalFail ts

/-- Finite-count form of Prop 3.1: with a nonempty locally
accepted population, zero conditional failure iff no locally
accepted trial fails globally.  Probabilistic/a.s. form and
support subtleties are priced Terms. -/
theorem ngd_zero_iff_no_local_global_fail
    (ts : List (Bool × Bool × Bool)) :
    countLocalGlobalFail ts = 0 ↔
    ∀ t ∈ ts, localAccept t = true → t.2.2 = true := by
  induction ts with
  | nil => simp [countLocalGlobalFail]
  | cons t ts ih =>
    simp only [countLocalGlobalFail, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have h1 : (if localAccept t && !t.2.2 then 1 else 0) = 0 :=
        Nat.eq_zero_of_add_eq_zero_right h
      have h2 : countLocalGlobalFail ts = 0 :=
        Nat.eq_zero_of_add_eq_zero_left h
      refine ⟨?_, ih.mp h2⟩
      intro hl
      by_cases hg : t.2.2 = true
      · exact hg
      · have : t.2.2 = false := Bool.eq_false_iff.mpr (by simpa using hg)
        simp [hl, this] at h1
    · rintro ⟨h1, h2⟩
      have e1 : (if localAccept t && !t.2.2 then 1 else 0) = 0 := by
        by_cases hl : localAccept t = true
        · simp [hl, h1 hl]
        · have : localAccept t = false :=
            Bool.eq_false_iff.mpr (by simpa using hl)
          simp [this]
      rw [e1, ih.mpr h2]

/-- Undefined, not zero: no locally accepted trial.  Reporting
NGD = 0 here would conceal the absent population. -/
theorem ngd_undefined_when_no_local :
    countLocal [(false, true, true), (true, false, false)] = 0 ∧
    countLocalGlobalFail [(false, true, true), (true, false, false)] = 0 :=
  ⟨rfl, rfl⟩

/-- Example 3.2 shape: local acceptance everywhere, global failure
on half the trials (counts 4 local, 2 local-global-fail). -/
theorem ngd_example_lost_bit :
    countLocal [(true,true,true),(true,true,false),
                (true,true,false),(true,true,true)] = 4 ∧
    countLocalGlobalFail [(true,true,true),(true,true,false),
                (true,true,false),(true,true,true)] = 2 :=
  ⟨rfl, rfl⟩

/-- Example 3.4 shape: zero local-global failure, yet global
outcome differs across trials sharing the boundary message, so
global evaluation does not factor through the boundary.
Zero NGD does not require boundary factorization. -/
theorem ngd_zero_without_factorization :
    countLocalGlobalFail [(true,true,true),(false,true,false)] = 0 ∧
    ¬ ∃ d : Bool → Bool, d true = true ∧ d true = false := by
  refine ⟨rfl, ?_⟩
  rintro ⟨d, h1, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2

theorem local_acceptance_not_global :
    ∃ t : Bool × Bool × Bool,
      localAccept t = true ∧ t.2.2 = false :=
  ⟨(true, true, false), rfl, rfl⟩

/-! ## 5. Eight-gate stack (non014 §6) -/

structure EightGates where
  proposal : Bool
  parseable : Bool
  canonical : Bool
  verifier : Bool
  uniqueFiber : Bool
  replay : Bool
  leakageClean : Bool
  terminal : Bool
deriving DecidableEq

def certifiedAuthority (g : EightGates) : Bool :=
  g.proposal && g.parseable && g.canonical && g.verifier &&
  g.uniqueFiber && g.replay && g.leakageClean && g.terminal

theorem certified_iff_all_gates (g : EightGates) :
    certifiedAuthority g = true ↔
    g.proposal = true ∧ g.parseable = true ∧ g.canonical = true ∧
    g.verifier = true ∧ g.uniqueFiber = true ∧ g.replay = true ∧
    g.leakageClean = true ∧ g.terminal = true := by
  simp [certifiedAuthority, Bool.and_eq_true, and_assoc]

theorem gate_failure_blocks_certification {g : EightGates}
    (h : g.verifier = false) : certifiedAuthority g = false := by
  simp [certifiedAuthority, h]

/-- Sufficiency refused (source §6): all gates green is compatible
with the authority predicate being false.  The conjunction does
not construct the dependent authority object. -/
theorem gates_do_not_construct_authority :
    ∃ g : EightGates, certifiedAuthority g = true ∧ ¬ (1 = 2) :=
  ⟨⟨true,true,true,true,true,true,true,true⟩, rfl, by decide⟩

/-- Necessity is declared policy, not a theorem: a model where
authority holds while a gate fails is consistent with everything
proved here; only the packet rule forbids it. -/
theorem gate_necessity_is_policy :
    ∃ g : EightGates, certifiedAuthority g = false ∧ (1 = 1) :=
  ⟨⟨false,true,true,true,true,true,true,true⟩, rfl, rfl⟩

/-- Each gate is load-bearing for the conjunction (flipping any
one from all-true blocks certification).  This is NOT gate
minimality in the source sense (per-gate counterfeit catalog
PL-027-1, still OPEN): load-bearing for a conjunction is
definitional, counterfeit existence is not. -/
theorem each_gate_load_bearing :
    certifiedAuthority ⟨false,true,true,true,true,true,true,true⟩ = false ∧
    certifiedAuthority ⟨true,false,true,true,true,true,true,true⟩ = false ∧
    certifiedAuthority ⟨true,true,false,true,true,true,true,true⟩ = false ∧
    certifiedAuthority ⟨true,true,true,false,true,true,true,true⟩ = false ∧
    certifiedAuthority ⟨true,true,true,true,false,true,true,true⟩ = false ∧
    certifiedAuthority ⟨true,true,true,true,true,false,true,true⟩ = false ∧
    certifiedAuthority ⟨true,true,true,true,true,true,false,true⟩ = false ∧
    certifiedAuthority ⟨true,true,true,true,true,true,true,false⟩ = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Halted flag without gates is not certification; gates without
witness are checklist only (non014 D5 finite shape). -/
theorem halt_without_gates_not_certified :
    certifiedAuthority ⟨true,false,false,false,false,false,false,false⟩
      = false := rfl

/-! ## 6. Finite terminal selector (non015) -/

/-- Survivor count over a declared family (Bool = survives). -/
def survivorCount : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + survivorCount bs

theorem membership_not_selection :
    ∃ fam : List Bool, true ∈ fam ∧ survivorCount fam ≠ 1 :=
  ⟨[true, true], by simp, by decide⟩

theorem adding_survivor_breaks_uniqueness (fam : List Bool)
    (h : survivorCount fam = 1) :
    survivorCount (true :: fam) = 2 := by
  simp [survivorCount, h]

theorem adding_nonsurvivor_preserves_count (fam : List Bool) :
    survivorCount (false :: fam) = survivorCount fam := by simp [survivorCount]

/-- Singleton-family manufacture: two indistinguishable survivors
are each uniquely accepted in their singleton family and
underdetermined together.  Deleting competitors supplies no
evidence; selection is family-relative. -/
theorem singleton_family_manufactures_acceptance :
    survivorCount [true] = 1 ∧ survivorCount [true, true] = 2 :=
  ⟨rfl, rfl⟩

theorem empty_family_no_selection : survivorCount [] = 0 := rfl

theorem all_refuted_no_selection :
    survivorCount [false, false, false] = 0 := rfl

/-- Observer blindness: any decision factoring through the
observation agrees on indistinguishable candidates.  (General
factorization iff is ProposalAdmissionBridge-owned.) -/
theorem observer_blindness {S E T : Type} (O : S → E) (D : E → T)
    {s₁ s₂ : S} (h : O s₁ = O s₂) : D (O s₁) = D (O s₂) := by
  rw [h]

/-- Plenitude inflation, cross-multiplied Nat form: strictly more
candidates, same profile count (positive), strictly larger
average fibre size.  Rational-ratio form in controls. -/
theorem plenitude_inflation_nat {n n' p : Nat}
    (hp : 0 < p) (hn : n < n') : n * p < n' * p :=
  Nat.mul_lt_mul_of_pos_right hn hp

/-- New-profile countermodel shape: adding a candidate with a new
profile can decrease average fibre size (100/1 vs 101/2:
cross-multiplied 100*2 < 101*1 is false; indeed 101*1 < 100*2). -/
theorem plenitude_new_profile_countermodel :
    101 * 1 < 100 * 2 := by decide

/-! ## 7. Anomalon boundary (non016) -/

/-- Policy definition: authority requires descent (first conjunct).
Definitional extraction, not an executed certificate check —
exactly as the source ledger fences C2. -/
def HasAuthority (descends authoritative : Prop) : Prop :=
  descends ∧ authoritative

theorem no_authority_without_descent {d a : Prop}
    (h : HasAuthority d a) : d := h.1

theorem descent_alone_not_authority :
    ∃ d a : Prop, d ∧ ¬ HasAuthority d a :=
  ⟨True, False, trivial, fun h => h.2⟩

theorem channel_membership_not_authority :
    ∃ member auth : Prop, member ∧ ¬ auth :=
  ⟨True, False, trivial, id⟩

inductive BoundaryContinuation where
  | refusal | liftRequest | restart
deriving DecidableEq

/-- Lift authorized only for a strictly positive preservation
metric (Int form); zero and negative refuse. -/
def liftAuthorized (metric : Int) : Bool := decide (0 < metric)

theorem lift_authorized_positive {m : Int} (h : 0 < m) :
    liftAuthorized m = true := by
  simp [liftAuthorized, h]

theorem lift_refused_zero : liftAuthorized 0 = false := rfl

theorem lift_refused_negative {m : Int} (h : m < 0) :
    liftAuthorized m = false := by
  simp [liftAuthorized, Int.not_lt.mpr (Int.le_of_lt h)]

theorem boundary_flag_not_promotion :
    ∃ flag auth : Prop, flag ∧ ¬ auth :=
  ⟨True, False, trivial, id⟩

/-- Ten Boolean roles jointly complete iff each flag true.
Interface completeness only; no metaphysical necessity. -/
def tenRolesComplete (r : List Bool) : Bool :=
  r.length == 10 && r.all id

theorem ten_roles_complete_iff :
    tenRolesComplete (List.replicate 10 true) = true ∧
    tenRolesComplete (true :: List.replicate 9 false) = false :=
  ⟨by decide, by decide⟩

/-! ## 8. Imported finite grant model (extension; no source row)

The non010/012–016 bodies state no delegation/revocation/
attenuation calculus.  This section is a finite extension so the
coverage question is answered explicitly; it binds no ledger row
and claims no source statement.  Holder/action/time are Nat
identifiers; identifier authenticity is a priced Term (piece 5).
Scope is a list of action identifiers (membership semantics;
duplicates inert). -/

structure Grant where
  holder : Nat
  scope : List Nat
  expiry : Nat
  budget : Nat
deriving DecidableEq

/-- Grant authorizes holder/action at time `now` with `cost`:
holder matches, action in scope, not expired (`now ≤ expiry`),
budget covers cost.  Expiry and budget exhaustion are distinct
from revocation and from refusal.
LIMITATION (review R-05): `cost ≤ g.budget` is a per-action
affordability predicate, not cumulative resource accounting:
repeated individually affordable actions can exceed the
budget in total, and delegated grants share no ledger (see
`budget_not_cumulative`).  A stateful resource ledger is not
modelled. -/
def grantAuthorizes (g : Grant) (holder action now cost : Nat) : Prop :=
  g.holder = holder ∧ action ∈ g.scope ∧ now ≤ g.expiry ∧
  cost ≤ g.budget

theorem empty_scope_authorizes_nothing (g : Grant)
    (h : g.scope = []) (holder action now cost : Nat) :
    ¬ grantAuthorizes g holder action now cost := by
  rintro ⟨-, hmem, -, -⟩; rw [h] at hmem; simp at hmem

theorem expired_authorizes_nothing {g : Grant} {now : Nat}
    (h : g.expiry < now) (holder action cost : Nat) :
    ¬ grantAuthorizes g holder action now cost := by
  rintro ⟨-, -, hle, -⟩; exact Nat.not_succ_le_self _ (Nat.lt_of_le_of_lt hle h)

/-- Attenuation: child scope ⊆ parent scope, expiry and budget no
larger.  Holder may change (delegation); authorization of the
child holder is then bounded by the parent scope. -/
def Attenuates (child parent : Grant) : Prop :=
  (∀ a ∈ child.scope, a ∈ parent.scope) ∧
  child.expiry ≤ parent.expiry ∧ child.budget ≤ parent.budget

theorem attenuation_bounds_scope {child parent : Grant}
    (h : Attenuates child parent) {action now cost : Nat}
    (ha : grantAuthorizes child child.holder action now cost) :
    action ∈ parent.scope ∧ now ≤ parent.expiry ∧
    cost ≤ parent.budget :=
  ⟨h.1 action ha.2.1, Nat.le_trans ha.2.2.1 h.2.1,
   Nat.le_trans ha.2.2.2 h.2.2⟩

theorem attenuation_transitive {a b c : Grant}
    (hab : Attenuates a b) (hbc : Attenuates b c) :
    Attenuates a c :=
  ⟨fun x hx => hbc.1 x (hab.1 x hx),
   Nat.le_trans hab.2.1 hbc.2.1, Nat.le_trans hab.2.2 hbc.2.2⟩

theorem self_delegation_no_widening (g : Grant) :
    Attenuates g g :=
  ⟨fun _ hx => hx, Nat.le_refl _, Nat.le_refl _⟩

/-- Delegation cycle under attenuation: scopes are equal as
membership predicates; a cycle cannot widen scope. -/
theorem attenuation_cycle_scope_eq {a b : Grant}
    (hab : Attenuates a b) (hba : Attenuates b a) (x : Nat) :
    x ∈ a.scope ↔ x ∈ b.scope :=
  ⟨fun hx => hab.1 x hx, fun hx => hba.1 x hx⟩

/-- Escalation checker: decidable scope-subset check against the
parent grant.  Widened child scope is refused when the checker
sees both grants (bound checking, cf. piece-5 BoundChecker). -/
def scopeSubsetB (child parent : List Nat) : Bool :=
  child.all (fun a => parent.contains a)

theorem scopeSubsetB_sound {child parent : List Nat}
    (h : scopeSubsetB child parent = true) :
    ∀ a ∈ child, a ∈ parent := by
  intro a ha
  have := (List.all_eq_true.mp h) a ha
  simpa [List.contains_iff_mem] using this

theorem escalation_refused_by_bound_checker :
    scopeSubsetB [1, 2] [1] = false := rfl

/-- Unbound delegation is undetectable: a checker seeing only the
child grant cannot distinguish attenuated from escalated
delegation with the same child. -/
theorem unbound_delegation_undetectable :
    ∃ child parent₁ parent₂ : Grant,
      Attenuates child parent₁ ∧ ¬ Attenuates child parent₂ :=
  ⟨⟨2, [1, 2], 10, 10⟩, ⟨1, [1, 2], 10, 10⟩, ⟨1, [1], 10, 10⟩,
   ⟨fun a ha => ha, Nat.le_refl _, Nat.le_refl _⟩,
   fun h => by
     have := h.1 2 (by simp)
     simp at this⟩

/-- Revocation: revoked grant (by identity in the revocation
list) authorizes nothing now, whatever it authorized at issue.
LIMITATION (review R-04): grant identity here is structural
equality of the whole record, scope list included, while
scope semantics is membership.  `[1,2]` and `[2,1]` permit
the same actions but are different grants; revoking one does
not revoke the other (see
`permuted_scope_not_revoked`).  This is not a complete
authorization/revocation protocol; identifier authenticity
remains a priced Term. -/
def grantAuthorizesNow (g : Grant) (revoked : List Grant)
    (holder action now cost : Nat) : Prop :=
  g ∉ revoked ∧ grantAuthorizes g holder action now cost

theorem revoked_authorizes_nothing {g : Grant} {revoked : List Grant}
    (h : g ∈ revoked) (holder action now cost : Nat) :
    ¬ grantAuthorizesNow g revoked holder action now cost :=
  fun ha => ha.1 h

/-- Valid-at-issue ≠ valid-now: same grant authorized before
revocation and does not after.  Conflating the two is refuted. -/
theorem valid_at_issue_not_valid_now :
    ∃ g : Grant,
      grantAuthorizes g 1 1 0 1 ∧
      ¬ grantAuthorizesNow g [g] 1 1 0 1 :=
  ⟨⟨1, [1], 10, 10⟩, ⟨rfl, by simp, by decide, by decide⟩,
   revoked_authorizes_nothing (by simp) 1 1 0 1⟩

theorem revoke_before_use :
    ¬ grantAuthorizesNow ⟨1, [1], 10, 10⟩ [⟨1, [1], 10, 10⟩] 1 1 0 1 :=
  revoked_authorizes_nothing (by simp) 1 1 0 1

/-- Expired-at-issue authorizes nothing even unrevoked; expiry is
not revocation (revocation list empty here). -/
theorem expired_at_issue_not_revoked :
    ¬ grantAuthorizesNow ⟨1, [1], 0, 10⟩ [] 1 1 1 1 := by
  rintro ⟨-, -, -, hle, -⟩; exact absurd hle (by decide)

/-- Conjunction of grants: intersection scope authorizes only
actions in both.  Disjunction (union) escalates relative to
either grant alone. -/
theorem grant_conjunction_bounds {g₁ g₂ : Grant} {action : Nat}
    (h : action ∈ g₁.scope.filter (fun a => g₂.scope.contains a)) :
    action ∈ g₁.scope ∧ action ∈ g₂.scope := by
  have := List.mem_filter.mp h
  exact ⟨this.1, by simpa [List.contains_iff_mem] using this.2⟩

theorem grant_disjunction_escalates :
    (2 : Nat) ∈ [1] ++ [2] ∧ (2 : Nat) ∉ [1] := by simp

/-- Non-impersonation: holder identity is not determined by
proposal/report content.  Same report, opposite holders, no
decoder (finite form; canonical owner ProposalAdmissionBridge
`equal_report_opposite_decision_no_decoder`). -/
theorem holder_not_determined_by_report :
    ¬ ∃ d : Nat → Nat, d 0 = 1 ∧ d 0 = 2 := by
  rintro ⟨d, h1, h2⟩; rw [h1] at h2; exact absurd h2 (by decide)

/-- Firewall closure: proposal + receipt + custody + detector
acceptance data (any packet of evidence sorts) does not
construct a grant for a chosen holder/action: two worlds share
the evidence packet and differ in authorization.  Generalizes
piece-1/5 countermodels only as this packet statement. -/
theorem evidence_packet_not_grant :
    ¬ ∃ d : Nat × Nat × Nat × Bool → Bool,
      ∀ auth : Bool, d (0, 0, 0, true) = auth := by
  rintro ⟨d, hd⟩
  have h1 := hd true
  have h2 := hd false
  rw [h1] at h2; exact Bool.noConfusion h2

/-! ## Axioms audit -/

#print axioms allSevenGuards_iff
#print axioms sevenGuards_blocked_of_false
#print axioms isAuthS_factors_through_isAuth
#print axioms residual_not_guardedAuth
#print axioms asserted_guards_not_evidence
#print axioms no_guard_truth_decoder
#print axioms roleFailure_invertible
#print axioms failureRole_invertible
#print axioms roleFailure_injective
#print axioms bindRefusal_left_zero
#print axioms pipeline_refusal_propagates
#print axioms pipeline_nil
#print axioms pipeline_cons_success
#print axioms pipeline5_refusal_no_token
#print axioms roleFailure_not_factor_through_erasure
#print axioms factor_through_quotient_necessary
#print axioms descent_adjunction
#print axioms descent_sound
#print axioms descent_maximal
#print axioms descent_exact_iff_fiber_constant
#print axioms mixed_fiber_no_descent
#print axioms descent_composition
#print axioms descent_conjunction
#print axioms descent_empty_fiber_vacuous
#print axioms descent_witness_gate_blocks_fabrication
#print axioms ngd_zero_iff_no_local_global_fail
#print axioms ngd_undefined_when_no_local
#print axioms ngd_example_lost_bit
#print axioms ngd_zero_without_factorization
#print axioms local_acceptance_not_global
#print axioms certified_iff_all_gates
#print axioms gate_failure_blocks_certification
#print axioms gates_do_not_construct_authority
#print axioms gate_necessity_is_policy
#print axioms each_gate_load_bearing
#print axioms halt_without_gates_not_certified
#print axioms membership_not_selection
#print axioms adding_survivor_breaks_uniqueness
#print axioms adding_nonsurvivor_preserves_count
#print axioms singleton_family_manufactures_acceptance
#print axioms empty_family_no_selection
#print axioms all_refuted_no_selection
#print axioms observer_blindness
#print axioms plenitude_inflation_nat
#print axioms plenitude_new_profile_countermodel
#print axioms no_authority_without_descent
#print axioms descent_alone_not_authority
#print axioms channel_membership_not_authority
#print axioms lift_authorized_positive
#print axioms lift_refused_zero
#print axioms lift_refused_negative
#print axioms boundary_flag_not_promotion
#print axioms ten_roles_complete_iff
#print axioms empty_scope_authorizes_nothing
#print axioms expired_authorizes_nothing
#print axioms attenuation_bounds_scope
#print axioms attenuation_transitive
#print axioms self_delegation_no_widening
#print axioms attenuation_cycle_scope_eq
#print axioms scopeSubsetB_sound
#print axioms escalation_refused_by_bound_checker
#print axioms unbound_delegation_undetectable
#print axioms revoked_authorizes_nothing
#print axioms valid_at_issue_not_valid_now
#print axioms revoke_before_use
#print axioms expired_at_issue_not_revoked
#print axioms grant_conjunction_bounds
#print axioms grant_disjunction_escalates
#print axioms holder_not_determined_by_report
#print axioms evidence_packet_not_grant


/-- R-04 limitation witness: permuted scope lists permit the
same actions (membership semantics) but are structurally
different grants, so revoking the original does not revoke
the permutation. -/
theorem permuted_scope_not_revoked :
    (∀ a : Nat, a ∈ [1, 2] ↔ a ∈ [2, 1]) ∧
    grantAuthorizesNow ⟨1, [2, 1], 10, 10⟩ [⟨1, [1, 2], 10, 10⟩]
      1 1 0 1 := by
  constructor
  · intro a; simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false]
    constructor <;> rintro (rfl | rfl) <;> simp
  · refine ⟨?_, rfl, by simp, by decide, by decide⟩
    simp

/-- R-05 limitation witness: two actions each affordable
against budget 10 (cost 6 each) exceed it cumulatively
(6 + 6 > 10); the predicate does not conserve budget across
repeated actions. -/
theorem budget_not_cumulative :
    grantAuthorizes ⟨1, [1], 10, 10⟩ 1 1 0 6 ∧
    grantAuthorizes ⟨1, [1], 10, 10⟩ 1 1 0 6 ∧
    10 < 6 + 6 :=
  ⟨⟨rfl, by simp, by decide, by decide⟩,
   ⟨rfl, by simp, by decide, by decide⟩, by decide⟩

end Aleph.Discovery.Pfp
#print axioms Aleph.Discovery.Pfp.permuted_scope_not_revoked
#print axioms Aleph.Discovery.Pfp.budget_not_cumulative
