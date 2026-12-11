import InternalMetatheory
import Aleph.«0.0.2.1.0.PrimitiveDifference»
import WitnessedDifference.LawfulDiagonal

/-!
# Verdict-level interpreter boundary on the InternalMetatheory World

Core-only reconstruction of `research/interpreter_verdict/lean/ResearchInterpreterVerdict.lean` of
repository `19L57G1`, revision `217130a61a1c591d42f746f7508ffa27b6f7b03b`, on the root-library
carriers `OmegaCodex.InternalMetatheory.World`, `Event`, `ConstitutionDesc`, `interpStep`, `step`,
`genesis`, `supp`, `quiescentB`, `obstructedB`, `evalOpt`. Nothing of the legacy proof text is kept
beyond the statements; definitions and proofs are rewritten.

Layer: structural obstruction. It states that the interpreter `interpStep` is told apart from every
step function by one quiescence verdict, and relates that verdict-level separation to
support-level separation (`WitnessedDifference.LawfulDiagonal.Lawful`).

Carried, in the order of the first part: `quiescent_reads_guard`, `obstructed_reads_guard` (the
verdict at `(genesis, require 0 0)` reads the code's `guardRequire` bit); `interp_not_step`,
`coded_member_separated`, `coded_member_separated_obstructed`; `supp_ne_of_quiescent_ne` (a
quiescence difference is a support difference, through
`InternalMetatheory.effectual_outside_dichotomy`), `verdict_entails_supp`; on `RWorld`,
`lawful_unique_at`, `lawful_unique`, `rstep_interprets`, `rstep_quotes`, `liftStep_quotes`,
`liftStep_not_interprets`, `rstep_ne_lift`, `rstep_not_lift`; the apartness `VSep` (`vsep_irrefl`,
`vsep_symm`, `vsep_cotrans`, `vsep_uncoded`, `vsep_ne`); `collapse_obstructed`; the countermodel
`coded_pair_not_vsep`; the alignment consequences `aligned_trajectory`, `vsep_uncoded_iff`; the
guard lemmas `codes_agree_of_guardsPass`, `require_guard_irrelevant`, `codes_separated_needs_guard`,
`vsep_uncoded_needs_guard`. Link to the support-lawful notion of `WitnessedDifference.LawfulDiagonal`:
`interp_kernel_lawful`, `lawful_interp_forces_guard`.

Second part (a well-formed reachable witness): `WF`, `wf_of_reqs_data`, `wf_interpStep`,
`genesis_witness_rejected`, `genesis_witness_kernel_wf`, `genesis_witness_unguarded_not_wf`,
`accWorld`, `accWorld_reached`, `accWorld_wf`, `quiescent_reads_accept`, `accWorld_outputs_wf`,
`interp_not_step_wf`, `vsep_uncoded_wf`.

Admissions, named where used. (1) The laws `Interprets` (the world part of a reflective step does
what the carried code means) and `Quotes` (the carried code is left as it is) are ADMITTED
DEFINITIONS, chosen readings of the interpreter's role: the uniqueness `lawful_unique_at` is
conditional on them. (2) The pointwise form is the result; `lawful_unique` as one function equation
costs `funext` (axiom `Quot.sound`), declared here, and nothing else uses it. (3) The carrier of the
apartness is `Option ConstitutionDesc` (65 occurrences) and the readout of `VSep` is quiescence
only: `meaning`, `VSep` are chosen definitions. (4) `RWorld = ConstitutionDesc x World`
is a chosen carrier for worlds that carry a code. (5) `guardsPass` is a chosen collection of the
tests the sealed `step` makes. (6) `WF` (requirement pairs distinct and inside the data range) is a
chosen invariant, absent from Omega. (7) `accWorld` and its 5-event history are chosen concrete
data. (8) `Cotrans`, `FidelityObstruction` are defined here (absent from Omega);
`obstruction_under_irrefl` is a thin wrapper of `PrimitiveDifference.identified_witness_violates_irrefl`.
Layer admission key: `S0_lean_core_host`.

No lower bound or minimum is stated.

Negative fixtures: `coded_pair_not_vsep` (VSep is strictly coarser than inequality of codes: flipping
`dedupAdmit` is never verdict-visible); `vsep_uncoded_iff` shows that `VSep (some d) none` is witnessed
only at a world carrying another code (at an aligned world the two meanings are equal);
`genesis_witness_unguarded_not_wf` and `genesis_witness_rejected` show that the genesis witness is
a rejected challenge whose guard-off outcome violates `WF`, which is why `accWorld` is used for the
well-formed witness; `codes_separated_needs_guard` shows that no separation exists where every
guard passes; `lawful_interp_forces_guard` shows that the interpreter is support-lawful only for
codes keeping `guardRequire`.

Honesty limits. The quantifier over step functions `s` in `interp_not_step`, `rstep_not_lift`,
`interp_not_step_wf` is a metatheory schema: each instance is about one `s`, and the witness code is
computed from one evaluation of `s`. The separation is a typing fact (a step function takes no
code) made concrete by one guard (`guardRequire` at genesis, `guardAccept` at `accWorld`).
Quiescence is the only verdict read: `VSep` says nothing about other verdicts, and
`coded_pair_not_vsep` shows that it ignores `dedupAdmit`.

Differences from the legacy. Not carried as results: `aligned_coded_equals_uncoded` and
`aligned_no_verdict` (true by definition of `meaning`: at a world carrying `d`, `meaning (some d)`
and `meaning none` unfold to the same term; the consequence `vsep_uncoded_iff` and the trajectory
statement `aligned_trajectory` are carried); `rstep_self_description` (cites
`InternalMetatheory.interp_describe`); the setting `verdictBoundary` with candidates A, Bs, Bc, D, F,
`declared_le_derived`, `boundarySetting` (they need the sealed `PrimitiveCore`, which Omega does not
have); the closure-family verdict `nextFamily`, `twoWorld`, `family_reads_guard`,
`interp_not_step_family`; `identification_changes_quiescence` and
`identification_with_step_changes_quiescence` (their content is `rstep_not_lift` read through a
supplied reading `I`; `collapse_obstructed` carries the obstruction part);
`genesis_witness_guard_decides`, `accWorld_kernel_rejects`, `accWorld_guard_decides`,
`accWorld_step_fixed` (decided facts about single guards, not used). `Cotrans`, `WF` and the
well-formedness step lemma for the kernel are rebuilt here, since Omega has none. The extra
statements `supp_ne_of_quiescent_ne` and the `LawfulDiagonal` link are as the spec directs. The open
denotational bridge, locatedness of `VSep`, and evaluators of other types stay OPEN.
-/
set_option autoImplicit false

namespace OmegaCodex.InterpreterVerdict

open OmegaCodex.PrimitiveDifference
open OmegaCodex.InternalMetatheory

/-- Helper: a Boolean differs from its negation. -/
theorem bool_not_ne_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

/-! ## 1. One verdict reads one guard -/

/-- At genesis, `require 0 0` is taken exactly when the code does not guard requirements, so the
quiescence verdict is the code's `guardRequire` bit. -/
theorem quiescent_reads_guard (k : ConstitutionDesc) :
    quiescentB (interpStep k genesis (Event.require 0 0)) = k.guardRequire := by
  obtain ⟨_, g, _, _, _, _⟩ := k
  cases g <;> rfl

/-- The obstruction certificate for `(0, 0)` after the same event is the negated guard bit. -/
theorem obstructed_reads_guard (k : ConstitutionDesc) :
    obstructedB (interpStep k genesis (Event.require 0 0)) (0, 0) = !k.guardRequire := by
  obtain ⟨_, g, _, _, _, _⟩ := k
  cases g <;> rfl

/-- The code with the requirement guard flipped. -/
def flipGuard (k : ConstitutionDesc) : ConstitutionDesc :=
  { k with guardRequire := !k.guardRequire }

/-! ## 2. The interpreter is not a step function -/

/-- For every `f : World -> Event -> World` some code `k` makes `interpStep k` and `f` disagree on
quiescence at `(genesis, require 0 0)`. -/
theorem interp_not_step (f : World → Event → World) :
    ∃ k : ConstitutionDesc,
      quiescentB (interpStep k genesis (Event.require 0 0)) ≠
        quiescentB (f genesis (Event.require 0 0)) := by
  let b := quiescentB (f genesis (Event.require 0 0))
  refine ⟨{ kernelDesc with guardRequire := !b }, ?_⟩
  rw [quiescent_reads_guard]
  exact bool_not_ne_self b

/-- Every coded member is such an `f`: its guard flip disagrees with it. -/
theorem coded_member_separated (m : ConstitutionDesc) :
    quiescentB (interpStep (flipGuard m) genesis (Event.require 0 0)) ≠
      quiescentB (interpStep m genesis (Event.require 0 0)) := by
  rw [quiescent_reads_guard, quiescent_reads_guard]
  show (!m.guardRequire) ≠ m.guardRequire
  cases m.guardRequire <;> decide

/-- The same pair disagrees on the obstruction certificate. -/
theorem coded_member_separated_obstructed (m : ConstitutionDesc) :
    obstructedB (interpStep (flipGuard m) genesis (Event.require 0 0)) (0, 0) ≠
      obstructedB (interpStep m genesis (Event.require 0 0)) (0, 0) := by
  rw [obstructed_reads_guard, obstructed_reads_guard]
  show (!(!m.guardRequire)) ≠ (!m.guardRequire)
  cases m.guardRequire <;> decide

/-- A quiescence difference implies a support difference: the quiescence conjunct of
`effectual_outside_dichotomy` at the empty history, contrapositively. -/
theorem supp_ne_of_quiescent_ne {u u' : World} (hne : quiescentB u ≠ quiescentB u') :
    supp u ≠ supp u' := by
  intro hs
  exact hne (effectual_outside_dichotomy [] hs ⟨genesis, []⟩ 0).1.2.2

/-- The verdict-level separation yields support-level separation from every step function. -/
theorem verdict_entails_supp (f : World → Event → World) :
    ∃ (k : ConstitutionDesc) (u : World) (a : Event), supp (interpStep k u a) ≠ supp (f u a) := by
  obtain ⟨k, hk⟩ := interp_not_step f
  exact ⟨k, genesis, Event.require 0 0, supp_ne_of_quiescent_ne hk⟩

/-! ### Link to the support-lawful notion of `LawfulDiagonal` -/

/-- The kernel's own code is support-lawful (it equals `step`). -/
theorem interp_kernel_lawful :
    WitnessedDifference.LawfulDiagonal.Lawful (interpStep kernelDesc) := by
  intro u a
  rw [interp_describe]

/-- A code whose interpreter is support-lawful keeps `guardRequire`: dropping it changes
quiescence at `(genesis, require 0 0)`, hence support. -/
theorem lawful_interp_forces_guard (k : ConstitutionDesc)
    (hl : WitnessedDifference.LawfulDiagonal.Lawful (interpStep k)) : k.guardRequire = true := by
  have hq := (effectual_outside_dichotomy [] (hl genesis (Event.require 0 0)) ⟨genesis, []⟩ 0).1.2.2
  have hkernel : quiescentB (replay [] (step genesis (Event.require 0 0))) = true := by
    rw [← interp_describe]
    exact quiescent_reads_guard kernelDesc
  exact (quiescent_reads_guard k).symm.trans (hq.trans hkernel)

/-! ## 3. The reflective step and its lawful meaning (laws are admitted definitions) -/

/-- A world together with the code it carries. -/
abbrev RWorld := ConstitutionDesc × World

/-- Step the world, leave the carried code. -/
def liftStep (f : World → Event → World) : RWorld → Event → RWorld :=
  fun z a => (z.1, f z.2 a)

/-- Run the carried code. -/
def rstep : RWorld → Event → RWorld :=
  fun z a => (z.1, interpStep z.1 z.2 a)

/-- Admitted law of interpretation: the world part does what the carried code means. -/
def Interprets (g : RWorld → Event → RWorld) : Prop :=
  ∀ (k : ConstitutionDesc) (u : World) (a : Event), (g (k, u) a).2 = interpStep k u a

/-- Admitted law of quotation: the carried code is inert data. -/
def Quotes (g : RWorld → Event → RWorld) : Prop :=
  ∀ (k : ConstitutionDesc) (u : World) (a : Event), (g (k, u) a).1 = k

theorem rstep_interprets : Interprets rstep := fun _ _ _ => rfl

theorem rstep_quotes : Quotes rstep := fun _ _ _ => rfl

/-- Conditional on the two admitted laws: any `g` satisfying both equals `rstep` at every point. -/
theorem lawful_unique_at (g : RWorld → Event → RWorld) (hi : Interprets g) (hq : Quotes g)
    (k : ConstitutionDesc) (u : World) (a : Event) : g (k, u) a = rstep (k, u) a :=
  Prod.ext (hq k u a) (hi k u a)

/-- The same as an equation of functions; this form costs `funext` (axiom `Quot.sound`). -/
theorem lawful_unique (g : RWorld → Event → RWorld) (hi : Interprets g) (hq : Quotes g) :
    g = rstep :=
  funext fun z => funext fun a => lawful_unique_at g hi hq z.1 z.2 a

theorem liftStep_quotes (f : World → Event → World) : Quotes (liftStep f) :=
  fun _ _ _ => rfl

/-- No lifted step function interprets: some code disagrees with it on quiescence. -/
theorem liftStep_not_interprets (f : World → Event → World) : ¬ Interprets (liftStep f) := by
  intro hi
  obtain ⟨k, hk⟩ := interp_not_step f
  exact hk (congrArg quiescentB (hi k genesis (Event.require 0 0))).symm

/-- Fixture: the interpretation law alone does not determine the step. This `gI` interprets, does
not quote (it rewrites the carried code), and differs from `rstep`; so `Quotes` is needed in
`lawful_unique_at`. -/
def gI : RWorld → Event → RWorld :=
  fun z a => (flipGuard z.1, interpStep z.1 z.2 a)

theorem interprets_alone_not_unique : Interprets gI ∧ ¬ Quotes gI ∧ gI ≠ rstep := by
  have hnq : ¬ Quotes gI := by
    intro hq
    have h1 : flipGuard kernelDesc = kernelDesc := hq kernelDesc genesis (Event.require 0 0)
    exact absurd h1 (by decide)
  exact ⟨fun _ _ _ => rfl, hnq, fun h => hnq (h ▸ rstep_quotes)⟩

/-- So `rstep` is the lift of no step function. -/
theorem rstep_ne_lift (f : World → Event → World) : liftStep f ≠ rstep := by
  intro heq
  apply liftStep_not_interprets f
  rw [heq]
  exact rstep_interprets

/-- The difference is a quiescence verdict at a reflective world and event. -/
theorem rstep_not_lift (f : World → Event → World) :
    ∃ (z : RWorld) (a : Event), quiescentB (rstep z a).2 ≠ quiescentB (liftStep f z a).2 := by
  obtain ⟨k, hk⟩ := interp_not_step f
  exact ⟨(k, genesis), Event.require 0 0, hk⟩

/-! ## 4. The derived apartness on `Option ConstitutionDesc` -/

/-- Meaning of the 65 occurrences: a coded member is the lift of its step, `none` is `rstep`. -/
def meaning : Option ConstitutionDesc → RWorld → Event → RWorld
  | none => rstep
  | some m => liftStep (interpStep m)

/-- The meanings disagree on quiescence at some reflective world and event (readout: quiescence
only). -/
def VSep (x y : Option ConstitutionDesc) : Prop :=
  ∃ (z : RWorld) (a : Event), quiescentB (meaning x z a).2 ≠ quiescentB (meaning y z a).2

/-- Cotransitivity of a relation (absent from Omega). -/
def Cotrans {α : Type} (r : α → α → Prop) : Prop :=
  ∀ x y, r x y → ∀ z, r x z ∨ r z y

theorem vsep_irrefl : Irrefl VSep := by
  intro x hx
  obtain ⟨_, _, hne⟩ := hx
  exact hne rfl

theorem vsep_symm (x y : Option ConstitutionDesc) (hxy : VSep x y) : VSep y x := by
  obtain ⟨z, a, hne⟩ := hxy
  exact ⟨z, a, fun heq => hne heq.symm⟩

theorem vsep_cotrans : Cotrans VSep := by
  intro x y hxy t
  obtain ⟨z, a, hne⟩ := hxy
  by_cases hxt : quiescentB (meaning x z a).2 = quiescentB (meaning t z a).2
  · exact Or.inr ⟨z, a, fun hty => hne (hxt.trans hty)⟩
  · exact Or.inl ⟨z, a, hxt⟩

/-- The uncoded role is verdict-separated from every coded member. -/
theorem vsep_uncoded (m : ConstitutionDesc) : VSep (some m) none :=
  ⟨(flipGuard m, genesis), Event.require 0 0, (coded_member_separated m).symm⟩

/-- Verdict separation gives inequality of occurrences, through `Irrefl`. -/
theorem vsep_ne {x y : Option ConstitutionDesc} (hxy : VSep x y) : x ≠ y :=
  irrefl_witness_ne vsep_irrefl hxy

/-! ## 5. Collapse is a fidelity obstruction relative to `Irrefl` -/

/-- A map `q` is a fidelity obstruction for `r` relative to a property `P` of relations when the
pushed relation `Push r q` fails `P`. -/
def FidelityObstruction {α β : Type} (P : (β → β → Prop) → Prop) (r : α → α → Prop)
    (q : α → β) : Prop :=
  ¬ P (Push r q)

/-- Wrapper of `identified_witness_violates_irrefl`: identifying the endpoints of a witnessed pair
is an obstruction under `Irrefl`. -/
theorem obstruction_under_irrefl {α β : Type} {r : α → α → Prop} {x y : α} (hxy : r x y)
    {q : α → β} (hq : q x = q y) : FidelityObstruction Irrefl r q :=
  identified_witness_violates_irrefl hxy q hq

/-- Identifying `none` with any coded member is a fidelity obstruction relative to `Irrefl`. -/
theorem collapse_obstructed {β : Type} (m : ConstitutionDesc) (q : Option ConstitutionDesc → β)
    (hq : q (some m) = q none) : FidelityObstruction Irrefl VSep q :=
  obstruction_under_irrefl (vsep_uncoded m) hq

/-! ## 6. Limits: VSep is coarser than inequality of codes -/

/-- The code with `dedupAdmit` flipped. -/
def flipDedup (k : ConstitutionDesc) : ConstitutionDesc :=
  { k with dedupAdmit := !k.dedupAdmit }

/-- Admitting a token never changes quiescence, under any code. -/
theorem quiescent_admitTok (m : ConstitutionDesc) (u : World) (t : Nat) :
    quiescentB (interpStep m u (Event.admitTok t)) = quiescentB u := by
  simp only [interpStep]
  split <;> rfl

/-- Countermodel: a code and its `dedupAdmit` flip are never verdict-separated, though they
differ. -/
theorem coded_pair_not_vsep (m : ConstitutionDesc) :
    ¬ VSep (some m) (some (flipDedup m)) := by
  rintro ⟨⟨_, u⟩, a, hne⟩
  refine hne ?_
  show quiescentB (interpStep m u a) = quiescentB (interpStep (flipDedup m) u a)
  cases a with
  | admitTok t => rw [quiescent_admitTok, quiescent_admitTok]
  | require _ _ => rfl
  | mark _ _ => rfl
  | addView _ => rfl
  | refuse _ _ => rfl
  | note _ => rfl
  | setBudget _ => rfl
  | setAugLicense _ => rfl

/-! ## 7. Alignment, guards -/

/-- Along every event sequence, from a world carrying `m`, the coded member `m` and the uncoded
role follow the same trajectory. (At one step this is definitional; the sequence form is not.) -/
theorem aligned_trajectory (m : ConstitutionDesc) (u : World) (as : List Event) :
    as.foldl (meaning (some m)) (m, u) = as.foldl (meaning none) (m, u) := by
  induction as generalizing u with
  | nil => rfl
  | cons a rest ih => exact ih (interpStep m u a)

/-- `VSep (some m) none` unfolds to a quiescence difference between `m` and the code `k` carried by
the world; the condition `k ≠ m` is automatic (equal codes give equal verdicts), so the content is
the unfolding of `VSep` at `meaning none`, with the carried code as the second code. -/
theorem vsep_uncoded_iff (m : ConstitutionDesc) :
    VSep (some m) none ↔
      ∃ (k : ConstitutionDesc) (u : World) (a : Event),
        k ≠ m ∧ quiescentB (interpStep m u a) ≠ quiescentB (interpStep k u a) := by
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · obtain ⟨⟨k, u⟩, a, hne⟩ := hv
    exact ⟨k, u, a, fun hkm => hne (by subst hkm; rfl), hne⟩
  · obtain ⟨k, u, a, _, hne⟩ := hv
    exact ⟨(k, u), a, hne⟩

/-- The tests the sealed `step` makes at `(u, a)` (chosen collection). -/
def guardsPass (u : World) : Event → Bool
  | .admitTok t => !(decide (t ∈ u.data))
  | .require i j => reqOkB u i j
  | .mark v p => markOkB u v p && decide (0 < u.budget)
  | .addView c => augOkB u c && u.augLicensed && decide (0 < u.budget)
  | .refuse i j => obstructedB u (i, j) && !(decide ((i, j) ∈ u.refusals))
  | .note _ => true
  | .setBudget _ => true
  | .setAugLicense _ => true

/-- Where every test passes, every code performs the sealed step. -/
theorem codes_agree_of_guardsPass (k : ConstitutionDesc) (u : World) (a : Event)
    (hg : guardsPass u a = true) : interpStep k u a = step u a := by
  cases a with
  | admitTok t =>
    have hm : ¬ t ∈ u.data := by simpa [guardsPass] using hg
    simp [interpStep, step, hm]
  | require i j =>
    simp only [guardsPass] at hg
    simp [interpStep, step, hg]
  | mark v p =>
    simp only [guardsPass, Bool.and_eq_true] at hg
    simp [interpStep, step, hg.1, hg.2]
  | addView v =>
    simp only [guardsPass, Bool.and_eq_true] at hg
    simp [interpStep, step, hg.1.1, hg.1.2, hg.2]
  | refuse i j =>
    simp only [guardsPass, Bool.and_eq_true] at hg
    simp [interpStep, step, hg.1, hg.2]
  | note _ => rfl
  | setBudget _ => rfl
  | setAugLicense _ => rfl

/-- When `reqOkB u i j` holds, `guardRequire` is irrelevant to `require i j`. -/
theorem require_guard_irrelevant (k : ConstitutionDesc) (u : World) (i j : Nat)
    (hok : reqOkB u i j = true) :
    interpStep k u (Event.require i j) = step u (Event.require i j) :=
  codes_agree_of_guardsPass k u _ hok

/-- A quiescence difference between two codes happens only where a guard fails. -/
theorem codes_separated_needs_guard (k k' : ConstitutionDesc) (u : World) (a : Event)
    (hne : quiescentB (interpStep k u a) ≠ quiescentB (interpStep k' u a)) :
    guardsPass u a = false := by
  cases hg : guardsPass u a
  · rfl
  · rw [codes_agree_of_guardsPass k u a hg, codes_agree_of_guardsPass k' u a hg] at hne
    exact absurd rfl hne

/-- Every separation of the uncoded role from a coded member is at a world carrying another code,
at an event where a guard fails. -/
theorem vsep_uncoded_needs_guard (m : ConstitutionDesc) (hv : VSep (some m) none) :
    ∃ (k : ConstitutionDesc) (u : World) (a : Event),
      k ≠ m ∧ guardsPass u a = false ∧
        quiescentB (interpStep m u a) ≠ quiescentB (interpStep k u a) := by
  obtain ⟨k, u, a, hkm, hq⟩ := (vsep_uncoded_iff m).1 hv
  exact ⟨k, u, a, hkm, codes_separated_needs_guard m k u a hq, hq⟩

/-! ## 8. Well-formed reachable witness -/

/-- Requirement pairs are distinct and inside the data range (chosen invariant). -/
def WF (u : World) : Prop :=
  ∀ r ∈ u.reqs, r.1 ≠ r.2 ∧ r.1 < u.data.length ∧ r.2 < u.data.length

/-- `WF` reads the requirement list and the number of data only. -/
theorem wf_of_reqs_data {u u' : World} (hwf : WF u) (hreqs : u'.reqs = u.reqs)
    (hlen : u.data.length ≤ u'.data.length) : WF u' := by
  intro r hr
  rw [hreqs] at hr
  obtain ⟨hne, hi, hj⟩ := hwf r hr
  exact ⟨hne, Nat.lt_of_lt_of_le hi hlen, Nat.lt_of_lt_of_le hj hlen⟩

/-- Helper: what `reqOkB` true says. -/
theorem reqOkB_spec {u : World} {i j : Nat} (hok : reqOkB u i j = true) :
    i ≠ j ∧ i < u.data.length ∧ j < u.data.length := by
  simp only [reqOkB, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
  exact ⟨hok.1.1.1, hok.1.1.2, hok.1.2⟩

/-- Every code preserves `WF` at every event, except `guardRequire` off at a `require`. -/
theorem wf_interpStep (k : ConstitutionDesc) {u : World} (hwf : WF u) (a : Event)
    (hreq : ∀ i j, a = Event.require i j → k.guardRequire = true) :
    WF (interpStep k u a) := by
  cases a with
  | admitTok t =>
    simp only [interpStep]
    split
    · exact hwf
    · exact wf_of_reqs_data hwf rfl (by simp)
  | require i j =>
    have hg := hreq i j rfl
    simp only [interpStep, hg, Bool.not_true, Bool.false_or]
    split
    · rename_i hok
      obtain ⟨hne, hi, hj⟩ := reqOkB_spec hok
      intro r hm
      rcases List.mem_append.mp hm with hold | hnew
      · exact hwf r hold
      · have hr : r = (i, j) := List.mem_singleton.mp hnew
        subst hr
        exact ⟨hne, hi, hj⟩
    · exact hwf
  | mark v p =>
    simp only [interpStep]
    split <;> exact wf_of_reqs_data hwf rfl (Nat.le_refl _)
  | addView v =>
    simp only [interpStep]
    split <;> exact wf_of_reqs_data hwf rfl (Nat.le_refl _)
  | refuse i j =>
    simp only [interpStep]
    split <;> exact wf_of_reqs_data hwf rfl (Nat.le_refl _)
  | note _ => exact wf_of_reqs_data hwf rfl (Nat.le_refl _)
  | setBudget _ => exact wf_of_reqs_data hwf rfl (Nat.le_refl _)
  | setAugLicense _ => exact wf_of_reqs_data hwf rfl (Nat.le_refl _)

/-- The kernel rejects `require 0 0`. -/
theorem genesis_witness_rejected : reqOkB genesis 0 0 = false := by decide

/-- The kernel's outcome at the genesis witness is well formed. -/
theorem genesis_witness_kernel_wf : WF (step genesis (Event.require 0 0)) := by
  rw [← interp_describe]
  exact wf_interpStep kernelDesc (by unfold WF; decide) _ (fun _ _ _ => rfl)

/-- With `guardRequire` off the recorded self-requirement violates `WF`. -/
theorem genesis_witness_unguarded_not_wf (k : ConstitutionDesc) (hoff : k.guardRequire = false) :
    ¬ WF (interpStep k genesis (Event.require 0 0)) := by
  intro hwf
  have hmem : ((0, 0) : Req) ∈ (interpStep k genesis (Event.require 0 0)).reqs := by
    simp [interpStep, hoff, genesis]
  exact (hwf _ hmem).1 rfl

/-- Two tokens, one view `[0]`, one requirement `(0, 1)` it satisfies, budget 1. -/
def accWorld : World :=
  { data := [0, 1], views := [[0]], reqs := [(0, 1)], refusals := [],
    budget := 1, augLicensed := true, notes := [] }

/-- `accWorld` is kernel-reachable from `genesis` by an explicit 5-event history. -/
theorem accWorld_reached :
    replay [Event.admitTok 0, Event.admitTok 1, Event.require 0 1, Event.setBudget 2,
      Event.addView [0]] genesis = accWorld := by
  decide

theorem accWorld_wf : WF accWorld := by
  unfold WF
  decide

/-- On `mark [0] 1` at `accWorld`, quiescence is the code's `guardAccept` bit. -/
theorem quiescent_reads_accept (k : ConstitutionDesc) :
    quiescentB (interpStep k accWorld (Event.mark [0] 1)) = k.guardAccept := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := k
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- Both outcomes are well formed under every code. -/
theorem accWorld_outputs_wf (k : ConstitutionDesc) :
    WF (interpStep k accWorld (Event.mark [0] 1)) :=
  wf_interpStep k accWorld_wf _ (fun _ _ h => nomatch h)

/-- The code with the acceptance guard flipped. -/
def flipAccept (k : ConstitutionDesc) : ConstitutionDesc :=
  { k with guardAccept := !k.guardAccept }

/-- Separation from every step function at a well-formed kernel-reachable world, with a
well-formed outcome. -/
theorem interp_not_step_wf (f : World → Event → World) :
    ∃ k : ConstitutionDesc, WF (interpStep k accWorld (Event.mark [0] 1)) ∧
      quiescentB (interpStep k accWorld (Event.mark [0] 1)) ≠
        quiescentB (f accWorld (Event.mark [0] 1)) := by
  let b := quiescentB (f accWorld (Event.mark [0] 1))
  refine ⟨{ kernelDesc with guardAccept := !b }, accWorld_outputs_wf _, ?_⟩
  rw [quiescent_reads_accept]
  exact bool_not_ne_self b

/-- The uncoded role is separated from every coded member at a well-formed world, both outcomes
well formed. -/
theorem vsep_uncoded_wf (m : ConstitutionDesc) :
    ∃ (k : ConstitutionDesc) (u : World) (a : Event),
      WF u ∧ WF (interpStep m u a) ∧ WF (interpStep k u a) ∧
        quiescentB (interpStep m u a) ≠ quiescentB (interpStep k u a) := by
  refine ⟨flipAccept m, accWorld, Event.mark [0] 1, accWorld_wf, accWorld_outputs_wf m,
    accWorld_outputs_wf _, ?_⟩
  rw [quiescent_reads_accept, quiescent_reads_accept]
  show m.guardAccept ≠ (!m.guardAccept)
  cases m.guardAccept <;> decide

end OmegaCodex.InterpreterVerdict
