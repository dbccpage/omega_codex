/-!
# New Evidence, Adaptive Indistinguishability, and Experimental Apartness

Standalone Lean 4.33.0 (Init-only, no Mathlib, zero `sorry`, zero `admit`).
`AuthorityEffect: None`. Experimental formalization under `experiments/myasi/`.

Contents:
1. Fixed-evidence postprocessing invariance (preserving Part I accurately).
2. Separating action selection from experimental response on a finite lamp-and-button device.
3. Constructive quotient-level, section-backed, and classical total decoder criteria,
   plus evidence-refinement theorems.
4. Genuine adaptive preservation theorem (transition system with action availability,
   instrument building, invariant relations, and symmetry preservation).
5. Nonseparating new-evidence example (`ProbeState`) with instrument building (`buildMeter`)
   and an invariant-breaking extension (`coupleMeter`).
6. Careful connection to `fm/lean/Apartness.lean`: experimental apartness with constructive
   cotransitivity, partial-test counterexample to cotransitivity, empty-apartness counterexample,
   and larger-carrier counterexample to oriented-preserver uniqueness.
-/

namespace NewEvidence

/-! ## 1. Fixed-evidence postprocessing invariance -/

/-- Fixed-evidence postprocessing invariance: equal evidence implies equal outputs
for every function of that evidence alone. -/
theorem fixed_evidence_postprocessing {C R O : Type}
    (E : C → R) (p : R → O) {x y : C} (h : E x = E y) :
    p (E x) = p (E y) :=
  congrArg p h

/-- Class R (re-presenting E) is the identity special case of Class P. -/
theorem classR_is_classP {C R : Type} (E : C → R) :
    ∃ p : R → R, ∀ c, p (E c) = E c :=
  ⟨id, fun _ => rfl⟩

/-- Every fixed instance of Class Q (outside task index `q` answered by `g q (E c)`)
is a special case of Class P. -/
theorem classQ_fixed_is_classP {C R Q O : Type} (E : C → R) (g : Q → R → O) (q : Q) :
    ∃ p : R → O, ∀ c, p (E c) = g q (E c) :=
  ⟨fun e => g q e, fun _ => rfl⟩

/-! ## 2. Separating action selection from experimental response (lamp/button device) -/

/-- Finite lamp device: `wired` is the task target; `paint` is irrelevant variation. -/
structure LampConfig where
  wired : Bool
  paint : Bool
  deriving DecidableEq, Repr

inductive LampAction where
  | pressButton
  deriving DecidableEq, Repr

/-- Equal initial reports for all four configurations. -/
def lampInit (_c : LampConfig) : Unit := ()

/-- Evidence-dependent policy selecting the same action from equal initial reports. -/
def lampPolicy (_e : Unit) : LampAction := .pressButton

/-- Experimental response depends on the encountered configuration and action. -/
def lampObs (c : LampConfig) : LampAction → Bool
  | .pressButton => c.wired

/-- Retained report after executing the policy-selected action. -/
def lampRetained (c : LampConfig) : Unit × Bool :=
  (lampInit c, lampObs c (lampPolicy (lampInit c)))

theorem lamp_equal_initial_reports (c₁ c₂ : LampConfig) :
    lampInit c₁ = lampInit c₂ := rfl

theorem lamp_same_policy_action (c₁ c₂ : LampConfig) :
    lampPolicy (lampInit c₁) = lampPolicy (lampInit c₂) := rfl

theorem lamp_different_observations :
    let w : LampConfig := { wired := true, paint := false }
    let u : LampConfig := { wired := false, paint := false }
    lampInit w = lampInit u ∧
    lampPolicy (lampInit w) = lampPolicy (lampInit u) ∧
    lampObs w (lampPolicy (lampInit w)) ≠ lampObs u (lampPolicy (lampInit u)) := by
  decide

theorem lamp_target_unrecoverable_initially :
    ¬ ∃ dec : Unit → Bool, ∀ c : LampConfig, dec (lampInit c) = c.wired := by
  intro ⟨dec, hdec⟩
  have h1 := hdec { wired := true, paint := false }
  have h2 := hdec { wired := false, paint := false }
  have heq : true = false := h1.symm.trans h2
  exact Bool.noConfusion heq

theorem lamp_target_recoverable_after_press :
    ∃ dec : Unit × Bool → Bool, ∀ c : LampConfig, dec (lampRetained c) = c.wired :=
  ⟨Prod.snd, fun _ => rfl⟩

/-- Candidate identity remains unresolved (`paint` differs) even after the target `wired`
is recovered. -/
theorem lamp_identity_still_unresolved :
    let c₁ : LampConfig := { wired := true, paint := false }
    let c₂ : LampConfig := { wired := true, paint := true }
    c₁ ≠ c₂ ∧ lampRetained c₁ = lampRetained c₂ := by
  decide

/-! ## 3. Evidence-refinement and target-recovery results -/

/-- Fibre-constancy: `f` takes the same value on every fibre of `E`. -/
def FibreConstant {C R A : Type} (E : C → R) (f : C → A) : Prop :=
  ∀ x y, E x = E y → f x = f y

/-- The fibre equivalence relation induced by a report map `E`. -/
def FibreRel {C R : Type} (E : C → R) (x y : C) : Prop := E x = E y

/-- The realized-report quotient of `C` by equal `E`-values. -/
abbrev FibreQuot {C R : Type} (E : C → R) : Type := Quot (FibreRel E)

def fibreMk {C R : Type} (E : C → R) (c : C) : FibreQuot E := Quot.mk (FibreRel E) c

/-- Constructive quotient-level decoder existence (no `Classical.choice`). -/
theorem quotient_decoder_iff {C R A : Type} (E : C → R) (f : C → A) :
    FibreConstant E f ↔
      ∃ dec : FibreQuot E → A, ∀ c, dec (fibreMk E c) = f c := by
  constructor
  · intro hfc
    refine ⟨Quot.lift f (fun x y hxy => hfc x y hxy), fun _ => rfl⟩
  · intro ⟨dec, hdec⟩ x y hxy
    have hq : fibreMk E x = fibreMk E y := Quot.sound hxy
    calc
      f x = dec (fibreMk E x) := (hdec x).symm
      _   = dec (fibreMk E y) := congrArg dec hq
      _   = f y               := hdec y

/-- Uniqueness of the quotient decoder (constructive, no choice). -/
theorem quotient_decoder_unique {C R A : Type} (E : C → R) (f : C → A)
    (d₁ d₂ : FibreQuot E → A)
    (h₁ : ∀ c, d₁ (fibreMk E c) = f c)
    (h₂ : ∀ c, d₂ (fibreMk E c) = f c) :
    ∀ q, d₁ q = d₂ q := by
  intro q
  exact Quot.ind (β := fun q => d₁ q = d₂ q) (fun c => (h₁ c).trans (h₂ c).symm) q

/-- Constructive decoder on realized reports when an explicit preimage witness (section)
is supplied (zero axioms). -/
theorem section_backed_decoder_iff {C R A : Type} (E : C → R) (f : C → A)
    (sec : (r : R) → (∃ c, E c = r) → C)
    (hsec : ∀ r (h : ∃ c, E c = r), E (sec r h) = r) :
    FibreConstant E f ↔
      ∃ dec : { r : R // ∃ c, E c = r } → A,
        ∀ c, dec ⟨E c, ⟨c, rfl⟩⟩ = f c := by
  constructor
  · intro hfc
    refine ⟨fun r => f (sec r.1 r.2), fun c => ?_⟩
    exact hfc (sec (E c) ⟨c, rfl⟩) c (hsec (E c) ⟨c, rfl⟩)
  · intro ⟨dec, hdec⟩ x y hxy
    have hsub : (⟨E x, ⟨x, rfl⟩⟩ : { r : R // ∃ c, E c = r }) = ⟨E y, ⟨y, rfl⟩⟩ :=
      Subtype.ext hxy
    calc
      f x = dec ⟨E x, ⟨x, rfl⟩⟩ := (hdec x).symm
      _   = dec ⟨E y, ⟨y, rfl⟩⟩ := congrArg dec hsub
      _   = f y                 := hdec y

/-- Total decoder on all of `R` explicitly exposes `[Inhabited A]` (for unrealized reports)
and `Classical.choice` (to pick a preimage from `∃ c, E c = r`). -/
theorem total_decoder_iff {C R A : Type} [Inhabited A] (E : C → R) (f : C → A) :
    FibreConstant E f ↔ ∃ dec : R → A, ∀ c, dec (E c) = f c := by
  constructor
  · intro hfc
    classical
    refine ⟨fun r => if h : ∃ c, E c = r then f (Classical.choose h) else default, fun c => ?_⟩
    have hex : ∃ c', E c' = E c := ⟨c, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact hfc (Classical.choose hex) c (Classical.choose_spec hex)
  · intro ⟨dec, hdec⟩ x y hxy
    calc
      f x = dec (E x) := (hdec x).symm
      _   = dec (E y) := congrArg dec hxy
      _   = f y       := hdec y

/-- Retained report after adjoining new evidence `q`. -/
def retain {C R Q : Type} (E : C → R) (q : C → Q) (c : C) : R × Q :=
  (E c, q c)

/-- Equality of retained reports entails equality of the base reports. -/
theorem retain_eq_implies_base_eq {C R Q : Type} (E : C → R) (q : C → Q) {x y : C}
    (h : retain E q x = retain E q y) : E x = E y :=
  congrArg Prod.fst h

/-- On a pair unresolved by `E`, adjoining `q` separates the pair iff `q` differs on it. -/
theorem retain_separates_unresolved_iff {C R Q : Type} (E : C → R) (q : C → Q)
    {x y : C} (hE : E x = E y) :
    retain E q x ≠ retain E q y ↔ q x ≠ q y := by
  constructor
  · intro hne hq
    apply hne
    exact Prod.ext hE hq
  · intro hq heq
    exact hq (congrArg Prod.snd heq)

/-- Recovery of `f` from `retain E q` holds iff every remaining `E`-unresolved pair
with unequal `f`-values is separated by `q` (constructive with `[DecidableEq A]`). -/
theorem retain_recovery_iff {C R Q A : Type} [DecidableEq A]
    (E : C → R) (q : C → Q) (f : C → A) :
    FibreConstant (retain E q) f ↔
      ∀ x y, E x = E y → f x ≠ f y → q x ≠ q y := by
  constructor
  · intro hfc x y hE hne hq
    exact hne (hfc x y (Prod.ext hE hq))
  · intro hsep x y hret
    by_cases hfx : f x = f y
    · exact hfx
    · exfalso
      exact hsep x y (congrArg Prod.fst hret) hfx (congrArg Prod.snd hret)

/-- Constructive (choice-free) characterization of recovery from `retain E q`. -/
theorem retain_recovery_constructive_iff {C R Q A : Type} (E : C → R) (q : C → Q) (f : C → A) :
    FibreConstant (retain E q) f ↔
      ∀ x y, E x = E y → q x = q y → f x = f y := by
  constructor
  · intro hfc x y hE hq
    exact hfc x y (Prod.ext hE hq)
  · intro h x y hret
    exact h x y (congrArg Prod.fst hret) (congrArg Prod.snd hret)

/-- Adding evidence can resolve one target while leaving another obstructed. -/
theorem refinement_resolves_one_leaves_another :
    let E : Bool × Bool → Unit := fun _ => ()
    let q : Bool × Bool → Bool := Prod.fst
    let f₁ : Bool × Bool → Bool := Prod.fst
    let f₂ : Bool × Bool → Bool := Prod.snd
    ¬ FibreConstant E f₁ ∧
    FibreConstant (retain E q) f₁ ∧
    ¬ FibreConstant (retain E q) f₂ := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have htf : true = false := h (true, false) (false, false) rfl
    exact Bool.noConfusion htf
  · intro x y hret
    exact congrArg Prod.snd hret
  · intro h
    have htf : true = false := h (false, true) (false, false) rfl
    exact Bool.noConfusion htf

/-- Changing the target from `f` to `g` does not solve the original target `f`. -/
theorem target_change_does_not_solve_original :
    ∃ (E : Bool → Unit) (f g : Bool → Bool),
      FibreConstant E g ∧ ¬ FibreConstant E f := by
  refine ⟨fun _ => (), id, fun _ => false, fun _ _ _ => rfl, ?_⟩
  intro hf
  exact Bool.noConfusion (hf true false rfl)

/-! ## 4. Genuine adaptive preservation theorem -/

/-- Deterministic interactive transition system with explicit action availability,
observations, and configuration transitions (covering experiments, instrument building,
and witness recruitment). -/
structure AdaptiveSystem (S A O I : Type) where
  init  : S → I
  avail : S → A → Prop
  obs   : S → A → O
  step  : S → A → S

/-- Retained interaction history (oldest first). -/
abbrev Transcript (A O : Type) : Type := List (A × O)

/-- An adaptive policy selects the next action solely from initial evidence and retained transcript. -/
abbrev Policy (I A O : Type) : Type := I → Transcript A O → A

/-- Execution state after `n` bookkeeping steps.
Note: the finite index `n : Nat` is proof bookkeeping for finite transcripts,
not a claim that the universe possesses a global clock. -/
def runAux {S A O I : Type} (sys : AdaptiveSystem S A O I) (π : Policy I A O)
    (initEv : I) : Nat → S → Transcript A O → S × Transcript A O
  | 0, s, tr => (s, tr)
  | n + 1, s, tr =>
      let a := π initEv tr
      let o := sys.obs s a
      let s' := sys.step s a
      runAux sys π initEv n s' (tr ++ [(a, o)])

def runState {S A O I : Type} (sys : AdaptiveSystem S A O I) (π : Policy I A O)
    (s : S) (n : Nat) : S :=
  (runAux sys π (sys.init s) n s []).1

def runTranscript {S A O I : Type} (sys : AdaptiveSystem S A O I) (π : Policy I A O)
    (s : S) (n : Nat) : Transcript A O :=
  (runAux sys π (sys.init s) n s []).2

/-- Admissibility of an adaptive policy along an `n`-step run from `(s, tr)`:
every action chosen by `π` is actually available in the encountered configuration. -/
def PolicyAdmissibleAux {S A O I : Type} (sys : AdaptiveSystem S A O I) (π : Policy I A O)
    (initEv : I) : Nat → S → Transcript A O → Prop
  | 0, _, _ => True
  | n + 1, s, tr =>
      let a := π initEv tr
      sys.avail s a ∧
      PolicyAdmissibleAux sys π initEv n (sys.step s a) (tr ++ [(a, sys.obs s a)])

def PolicyAdmissible {S A O I : Type} (sys : AdaptiveSystem S A O I) (π : Policy I A O)
    (s : S) (n : Nat) : Prop :=
  PolicyAdmissibleAux sys π (sys.init s) n s []

/-- Bisimulation-style invariant relation `R` for an adaptive transition system.
The four obligations are checked against the independently defined system laws. -/
structure InvariantRel {S A O I : Type} (sys : AdaptiveSystem S A O I)
    (R : S → S → Prop) : Prop where
  init_eq   : ∀ s t, R s t → sys.init s = sys.init t
  avail_iff : ∀ s t a, R s t → (sys.avail s a ↔ sys.avail t a)
  obs_eq    : ∀ s t a, R s t → sys.avail s a → sys.obs s a = sys.obs t a
  step_pres : ∀ s t a, R s t → sys.avail s a → R (sys.step s a) (sys.step t a)

theorem runAux_invariance {S A O I : Type} {sys : AdaptiveSystem S A O I}
    {R : S → S → Prop} (hR : InvariantRel sys R)
    (π : Policy I A O) (initEv : I) :
    ∀ n s t tr,
      R s t →
      PolicyAdmissibleAux sys π initEv n s tr →
      PolicyAdmissibleAux sys π initEv n t tr ∧
      (runAux sys π initEv n s tr).2 = (runAux sys π initEv n t tr).2 ∧
      R (runAux sys π initEv n s tr).1 (runAux sys π initEv n t tr).1
  | 0, s, t, _, hst, _ => ⟨trivial, rfl, hst⟩
  | n + 1, s, t, tr, hst, ⟨havS, hadmNext⟩ => by
      let a := π initEv tr
      have havT : sys.avail t a := (hR.avail_iff s t a hst).mp havS
      have hobs : sys.obs s a = sys.obs t a := hR.obs_eq s t a hst havS
      have hstep : R (sys.step s a) (sys.step t a) := hR.step_pres s t a hst havS
      have ih := runAux_invariance hR π initEv n
        (sys.step s a) (sys.step t a) (tr ++ [(a, sys.obs s a)]) hstep hadmNext
      refine ⟨⟨havT, ?_⟩, ?_, ?_⟩
      · simpa [a, hobs] using ih.1
      · simpa [runAux, a, hobs] using ih.2.1
      · simpa [runAux, a, hobs] using ih.2.2

/-- **Adaptive Transcript Preservation Theorem**:
If `R` is an invariant relation on `sys` and `R s t`, then any admissible adaptive
policy based on initial evidence and retained transcript produces identical transcripts
from `s` and `t`, remains admissible from `t`, and leaves the resulting states `R`-related. -/
theorem adaptive_transcript_invariance {S A O I : Type} {sys : AdaptiveSystem S A O I}
    {R : S → S → Prop} (hR : InvariantRel sys R)
    (π : Policy I A O) {s t : S} (hst : R s t) (n : Nat)
    (hadm : PolicyAdmissible sys π s n) :
    PolicyAdmissible sys π t n ∧
    runTranscript sys π s n = runTranscript sys π t n ∧
    R (runState sys π s n) (runState sys π t n) := by
  have hinit : sys.init s = sys.init t := hR.init_eq s t hst
  have h := runAux_invariance hR π (sys.init s) n s t [] hst hadm
  refine ⟨?_, ?_, ?_⟩
  · simpa [PolicyAdmissible, hinit] using h.1
  · simpa [runTranscript, hinit] using h.2.1
  · simpa [runState, hinit] using h.2.2

/-- Task-specific limitation: if `R`-related starting configurations have different
target values, no transcript-based decoder can recover `target` after any admissible
adaptive policy of any finite length. -/
theorem adaptive_target_unrecoverable {S A O I T : Type} {sys : AdaptiveSystem S A O I}
    {R : S → S → Prop} (hR : InvariantRel sys R)
    (target : S → T) {s t : S} (hst : R s t) (hdiff : target s ≠ target t)
    (π : Policy I A O) (n : Nat) (hadm : PolicyAdmissible sys π s n)
    (dec : I → Transcript A O → T) :
    ¬ (dec (sys.init s) (runTranscript sys π s n) = target s ∧
       dec (sys.init t) (runTranscript sys π t n) = target t) := by
  intro ⟨hs, ht⟩
  have hinv := adaptive_transcript_invariance hR π hst n hadm
  have hinit : sys.init s = sys.init t := hR.init_eq s t hst
  have htr : runTranscript sys π s n = runTranscript sys π t n := hinv.2.1
  apply hdiff
  calc
    target s = dec (sys.init s) (runTranscript sys π s n) := hs.symm
    _        = dec (sys.init t) (runTranscript sys π t n) := by rw [hinit, htr]
    _        = target t                                   := ht

/-- Symmetry proof route: a configuration endomorphism preserving initial evidence,
action availability, observations, and commuting with transitions. -/
structure SystemSymmetry {S A O I : Type} (sys : AdaptiveSystem S A O I)
    (σ : S → S) : Prop where
  init_eq   : ∀ s, sys.init (σ s) = sys.init s
  avail_iff : ∀ s a, sys.avail (σ s) a ↔ sys.avail s a
  obs_eq    : ∀ s a, sys.avail s a → sys.obs (σ s) a = sys.obs s a
  step_comm : ∀ s a, sys.avail s a → sys.step (σ s) a = σ (sys.step s a)

/-- Any system symmetry immediately yields an `InvariantRel` via its graph `t = σ s`. -/
theorem symmetry_gives_invariant {S A O I : Type} {sys : AdaptiveSystem S A O I}
    {σ : S → S} (hσ : SystemSymmetry sys σ) :
    InvariantRel sys (fun s t => t = σ s) where
  init_eq := by
    intro s t h
    rw [h]
    exact (hσ.init_eq s).symm
  avail_iff := by
    intro s t a h
    rw [h]
    exact (hσ.avail_iff s a).symm
  obs_eq := by
    intro s t a h hav
    rw [h]
    exact (hσ.obs_eq s a hav).symm
  step_pres := by
    intro s t a h hav
    rw [h]
    exact hσ.step_comm s a hav

/-! ## 5. Nonseparating example with genuine new evidence & instrument building -/

/-- Configuration with hidden target `b`, initially unknown coordinate `r`,
and an instrument-building flag `hasMeter`. -/
structure ProbeState where
  b        : Bool
  r        : Bool
  hasMeter : Bool
  deriving DecidableEq, Repr

inductive ProbeAction where
  | buildMeter
  | readR
  | flipR
  deriving DecidableEq, Repr

/-- Base probe system: initial evidence is constant; `buildMeter` unlocks `readR`,
which genuinely reveals `r`; `flipR` toggles `r`. -/
def probeSystem : AdaptiveSystem ProbeState ProbeAction (Option Bool) Unit where
  init := fun _ => ()
  avail := fun s a =>
    match a with
    | .buildMeter => True
    | .readR      => s.hasMeter = true
    | .flipR      => True
  obs := fun s a =>
    match a with
    | .buildMeter => none
    | .readR      => some s.r
    | .flipR      => none
  step := fun s a =>
    match a with
    | .buildMeter => { s with hasMeter := true }
    | .readR      => s
    | .flipR      => { s with r := !s.r }

theorem probe_init_constant (s t : ProbeState) :
    probeSystem.init s = probeSystem.init t := rfl

/-- Genuine new evidence: the `readR` observation is NOT a function of initial evidence. -/
theorem probe_readR_not_function_of_init :
    ¬ ∃ f : Unit → Option Bool, ∀ s : ProbeState,
        probeSystem.avail s .readR → f (probeSystem.init s) = probeSystem.obs s .readR := by
  intro ⟨f, hf⟩
  have h1 : f () = some true := hf { b := false, r := true, hasMeter := true } rfl
  have h2 : f () = some false := hf { b := false, r := false, hasMeter := true } rfl
  have heq : some true = some false := h1.symm.trans h2
  exact Bool.noConfusion (Option.some.inj heq)

/-- Two-step adaptive policy: build the meter at step 0, then read `r` at step 1. -/
def policyBuildAndReadR : Policy Unit ProbeAction (Option Bool)
  | _, [] => .buildMeter
  | _, _  => .readR

def decodeRFromTranscript : Unit → Transcript ProbeAction (Option Bool) → Bool
  | _, [(_, _), (_, some v)] => v
  | _, _                     => false

/-- The actor genuinely acquires `r` by building the meter and reading it. -/
theorem probe_recovers_r_adaptively (s : ProbeState) :
    PolicyAdmissible probeSystem policyBuildAndReadR s 2 ∧
    decodeRFromTranscript (probeSystem.init s)
      (runTranscript probeSystem policyBuildAndReadR s 2) = s.r := by
  cases s with
  | mk b r hasMeter =>
    cases b <;> cases r <;> cases hasMeter <;>
      exact ⟨⟨trivial, rfl, trivial⟩, rfl⟩

/-- Symmetry exchanging the hidden target bit `b`. -/
def flipB (s : ProbeState) : ProbeState :=
  { s with b := !s.b }

theorem flipB_is_symmetry : SystemSymmetry probeSystem flipB where
  init_eq := fun _ => rfl
  avail_iff := by
    intro s a
    cases a <;> rfl
  obs_eq := by
    intro s a _
    cases a <;> rfl
  step_comm := by
    intro s a _
    cases a <;> rfl

theorem flipB_invariant : InvariantRel probeSystem (fun s t => t = flipB s) :=
  symmetry_gives_invariant flipB_is_symmetry

/-- Even though the actor builds an instrument and learns `r`, the hidden target `b`
remains unrecoverable under EVERY admissible adaptive policy of any finite length. -/
theorem probe_b_unrecoverable_adaptively
    (s : ProbeState) (π : Policy Unit ProbeAction (Option Bool)) (n : Nat)
    (hadm : PolicyAdmissible probeSystem π s n)
    (dec : Unit → Transcript ProbeAction (Option Bool) → Bool) :
    ¬ (dec (probeSystem.init s) (runTranscript probeSystem π s n) = s.b ∧
       dec (probeSystem.init (flipB s)) (runTranscript probeSystem π (flipB s) n) = (flipB s).b) := by
  have hdiff : s.b ≠ (flipB s).b := by
    cases hb : s.b <;> simp [flipB, hb]
  exact adaptive_target_unrecoverable flipB_invariant ProbeState.b rfl hdiff π n hadm dec

/-- Extended action alphabet adding an interaction that couples to `b` (`coupleMeter`). -/
inductive CoupledAction where
  | buildMeter
  | readR
  | flipR
  | coupleMeter
  deriving DecidableEq, Repr

def probeSystemCoupled : AdaptiveSystem ProbeState CoupledAction (Option Bool) Unit where
  init := fun _ => ()
  avail := fun s a =>
    match a with
    | .buildMeter  => True
    | .readR       => s.hasMeter = true
    | .flipR       => True
    | .coupleMeter => s.hasMeter = true
  obs := fun s a =>
    match a with
    | .buildMeter  => none
    | .readR       => some s.r
    | .flipR       => none
    | .coupleMeter => some (xor s.b s.r)
  step := fun s a =>
    match a with
    | .buildMeter  => { s with hasMeter := true }
    | .readR       => s
    | .flipR       => { s with r := !s.r }
    | .coupleMeter => s

/-- The added `coupleMeter` interaction breaks the `obs_eq` hypothesis of `InvariantRel`. -/
theorem coupleMeter_breaks_obs_eq :
    ¬ InvariantRel probeSystemCoupled (fun s t => t = flipB s) := by
  intro hInv
  let s : ProbeState := { b := false, r := false, hasMeter := true }
  have hobs := hInv.obs_eq s (flipB s) .coupleMeter rfl rfl
  have hne : probeSystemCoupled.obs s .coupleMeter ≠
      probeSystemCoupled.obs (flipB s) .coupleMeter := by decide
  exact hne hobs

/-- Three-step adaptive policy recovering `b` once `coupleMeter` is available. -/
def policyRecoverB : Policy Unit CoupledAction (Option Bool)
  | _, []          => .buildMeter
  | _, [_]         => .readR
  | _, _           => .coupleMeter

def decodeBFromCoupled : Unit → Transcript CoupledAction (Option Bool) → Bool
  | _, [(_, _), (_, some rVal), (_, some brVal)] => xor brVal rVal
  | _, _                                         => false

theorem coupled_recovers_b_adaptively (s : ProbeState) :
    PolicyAdmissible probeSystemCoupled policyRecoverB s 3 ∧
    decodeBFromCoupled (probeSystemCoupled.init s)
      (runTranscript probeSystemCoupled policyRecoverB s 3) = s.b := by
  cases s with
  | mk b r hasMeter =>
    cases b <;> cases r <;> cases hasMeter <;>
      exact ⟨⟨trivial, rfl, rfl, trivial⟩, rfl⟩

/-! ## 6. Connection to `fm/lean/Apartness.lean` -/

/-- Exact mirror of `Apartness.IsApart` from `fm/lean/Apartness.lean`. -/
structure IsApart {X : Type} (r : X → X → Prop) : Prop where
  irrefl  : ∀ x, ¬ r x x
  symm    : ∀ x y, r x y → r y x
  cotrans : ∀ x y, r x y → ∀ z, r x z ∨ r z y

/-- Exact mirror of `Apartness.Indist` from `fm/lean/Apartness.lean`. -/
def Indist {X : Type} (r : X → X → Prop) (x y : X) : Prop := ¬ r x y

/-- `IsApart` alone does NOT guarantee any positive witnessed pair: the empty relation
satisfies all three laws on any carrier (even `Unit` or `Empty`). -/
theorem empty_isApart (X : Type) : IsApart (fun _ _ : X => False) where
  irrefl  := fun _ h => h
  symm    := fun _ _ h => h
  cotrans := fun _ _ h _ => False.elim h

/-- Experimental apartness relative to a specified total experiment family `Exp`. -/
def ExpApart {X I Y : Type} (Exp : I → X → Y) (x y : X) : Prop :=
  ∃ i : I, Exp i x ≠ Exp i y

theorem expApart_irrefl {X I Y : Type} (Exp : I → X → Y) :
    ∀ x, ¬ ExpApart Exp x x :=
  fun _ ⟨_, hne⟩ => hne rfl

theorem expApart_symm {X I Y : Type} (Exp : I → X → Y) :
    ∀ x y, ExpApart Exp x y → ExpApart Exp y x :=
  fun _ _ ⟨i, hne⟩ => ⟨i, Ne.symm hne⟩

/-- Constructive cotransitivity for total tests with decidable output equality:
reuse the separating experiment `i` on the third candidate `z`. -/
theorem expApart_cotrans {X I Y : Type} [DecidableEq Y] (Exp : I → X → Y) :
    ∀ x y, ExpApart Exp x y → ∀ z, ExpApart Exp x z ∨ ExpApart Exp z y := by
  intro x y ⟨i, hxy⟩ z
  by_cases hxz : Exp i x = Exp i z
  · right
    refine ⟨i, ?_⟩
    intro hzy
    exact hxy (hxz.trans hzy)
  · left
    exact ⟨i, hxz⟩

theorem expApart_isApart {X I Y : Type} [DecidableEq Y] (Exp : I → X → Y) :
    IsApart (ExpApart Exp) where
  irrefl  := expApart_irrefl Exp
  symm    := expApart_symm Exp
  cotrans := expApart_cotrans Exp

/-- Proved non-apartness under `ExpApart` means agreement across the entire family `Exp`
(distinct from both "no witness yet recorded" and candidate identity `x = y`). -/
theorem expIndist_iff_all_equal {X I Y : Type} [DecidableEq Y] (Exp : I → X → Y) (x y : X) :
    Indist (ExpApart Exp) x y ↔ ∀ i : I, Exp i x = Exp i y := by
  constructor
  · intro hind i
    by_cases h : Exp i x = Exp i y
    · exact h
    · exact False.elim (hind ⟨i, h⟩)
  · intro hall ⟨i, hne⟩
    exact hne (hall i)

/-- Partial-test / incomplete witness ledger counterexample to cotransitivity:
candidate `2` has no recorded outcome (`none`). -/
def partialTest : Fin 3 → Option Bool
  | ⟨0, _⟩ => some false
  | ⟨1, _⟩ => some true
  | ⟨2, _⟩ => none

/-- Two candidates have a recorded separating witness iff both have recorded outcomes that differ. -/
def RecordedApart (x y : Fin 3) : Prop :=
  ∃ a b : Bool, partialTest x = some a ∧ partialTest y = some b ∧ a ≠ b

theorem recordedApart_irrefl : ∀ x, ¬ RecordedApart x x := by
  intro x ⟨a, b, hx1, hx2, hne⟩
  have hab : a = b := Option.some.inj (hx1.symm.trans hx2)
  exact hne hab

theorem recordedApart_symm : ∀ x y, RecordedApart x y → RecordedApart y x := by
  intro _ _ ⟨a, b, hx, hy, hne⟩
  exact ⟨b, a, hy, hx, Ne.symm hne⟩

theorem recordedApart_not_cotrans :
    RecordedApart 0 1 ∧ ¬ RecordedApart 0 2 ∧ ¬ RecordedApart 2 1 := by
  refine ⟨⟨false, true, rfl, rfl, by decide⟩, ?_, ?_⟩
  · intro ⟨_, _, _, h2, _⟩
    cases h2
  · intro ⟨_, _, h2, _, _⟩
    cases h2

theorem recordedIndist_not_trans :
    Indist RecordedApart 0 2 ∧ Indist RecordedApart 2 1 ∧ ¬ Indist RecordedApart 0 1 := by
  refine ⟨recordedApart_not_cotrans.2.1, recordedApart_not_cotrans.2.2, ?_⟩
  intro h
  exact h recordedApart_not_cotrans.1

/-- Counterexample against generalizing `Apartness.oriented_preserver_unique` from `Bool`
to larger carriers: on `Fin 4`, swapping `2` and `3` fixes the oriented witness `(0, 1)`
while differing from the identity. -/
def D4 (x y : Fin 4) : Prop := x = 0 ∧ y = 1

def swap23 : Fin 4 → Fin 4
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨3, by decide⟩
  | ⟨3, _⟩ => ⟨2, by decide⟩

theorem oriented_preserver_not_unique_on_fin4 :
    D4 (swap23 0) (swap23 1) ∧ swap23 ≠ id := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  intro h
  have h2 : swap23 2 = id 2 := congrFun h 2
  exact absurd h2 (by decide)

/-! ## Axiom reports for all main theorems -/

#print axioms fixed_evidence_postprocessing
#print axioms classR_is_classP
#print axioms classQ_fixed_is_classP
#print axioms lamp_different_observations
#print axioms lamp_target_unrecoverable_initially
#print axioms lamp_target_recoverable_after_press
#print axioms lamp_identity_still_unresolved
#print axioms quotient_decoder_iff
#print axioms quotient_decoder_unique
#print axioms section_backed_decoder_iff
#print axioms total_decoder_iff
#print axioms retain_eq_implies_base_eq
#print axioms retain_separates_unresolved_iff
#print axioms retain_recovery_constructive_iff
#print axioms retain_recovery_iff
#print axioms refinement_resolves_one_leaves_another
#print axioms target_change_does_not_solve_original
#print axioms adaptive_transcript_invariance
#print axioms adaptive_target_unrecoverable
#print axioms symmetry_gives_invariant
#print axioms probe_readR_not_function_of_init
#print axioms probe_recovers_r_adaptively
#print axioms flipB_invariant
#print axioms probe_b_unrecoverable_adaptively
#print axioms coupleMeter_breaks_obs_eq
#print axioms coupled_recovers_b_adaptively
#print axioms empty_isApart
#print axioms expApart_isApart
#print axioms expIndist_iff_all_equal
#print axioms recordedApart_not_cotrans
#print axioms recordedIndist_not_trans
#print axioms oriented_preserver_not_unique_on_fin4

end NewEvidence
