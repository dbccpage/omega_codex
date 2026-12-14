import Aleph.«0.4.4.0.148.Passage»
import WitnessedDifference.SimulationCycleCollapse

/-!
# Observable cycles of the passage

The native observation reads the zero relation of the declared columns, the
active directed obstruction, and the refusal list. The passage core contains
all three. Its keep-or-grow theorem binds observation-preserving simulation
to this machine's actual steps.

The extension below admits one Boolean coordinate, a live-state switch and
an instrument reading that coordinate. The switch has zero passage-budget
debit. A halted passage also halts the switch. The first projection of the
combined observation retains the entire designated native observation.
-/

namespace Aleph.ObservedCycles

open PrimitivePassage
open WitnessedDifference.SimulationCycleCollapse (Sim ObsSim MonotoneHost run toggle)

structure NativeObservation where
  zero : Option (Nat → Nat → Bool)
  active : Nat → Nat → Bool
  refused : List (Nat × Nat)

def native (s : PState) : NativeObservation :=
  ⟨s.obs.map zeroP, obstP s, s.refusals⟩

theorem native_of_core {s t : PState} (h : ResearchNativeBridge.core s = ResearchNativeBridge.core t) :
    native s = native t := by
  cases s
  cases t
  simp only [ResearchNativeBridge.core, ResearchNativeBridge.Core.mk.injEq] at h
  obtain ⟨_, _, hw, hp, ho, hr, _⟩ := h
  subst hw hp ho hr
  rfl

def nativeHost : MonotoneHost step ResearchNativeBridge.Core where
  mu := ResearchNativeBridge.size
  core := ResearchNativeBridge.core
  mono := ResearchNativeBridge.size_step_mono
  keep := ResearchNativeBridge.core_step_of_size_eq

theorem native_constant_on_cycle {s t : PState}
    (p : ResearchNativeBridge.NPath s t) (q : ResearchNativeBridge.NPath t s) :
    native t = native s :=
  native_of_core (ResearchNativeBridge.passage_cycle_core p q)

def budgetToggle : Sim toggle step where
  enc b := {genesisP with budget := ResearchNativeBridge.bit b}
  tr b e := [.setBudget (ResearchNativeBridge.bit (toggle b e))]
  comm _ _ := rfl

theorem budget_toggle_is_injective (a b : Bool) (h : budgetToggle.enc a = budgetToggle.enc b) : a = b := by
  have eq := congrArg PState.budget h
  cases a <;> cases b <;> first | rfl | contradiction

theorem budget_toggle_has_one_observation (b : Bool) : native (budgetToggle.enc b) = native genesisP := rfl

/-- This quantifies over every static observation map and every commuting
encoding into the original passage. -/
theorem toggle_no_faithful_native (m : ObsSim toggle step id native)
    (faithful : ∀ a b, m.obsMap a = m.obsMap b → a = b) : False :=
  WitnessedDifference.SimulationCycleCollapse.toggle_no_faithful_obs nativeHost
    (fun _ _ h => native_of_core h) m faithful

theorem native_identity_faithful :
    let self := WitnessedDifference.SimulationCycleCollapse.idObsSim step native
    ∀ a b, self.obsMap a = self.obsMap b → a = b :=
  WitnessedDifference.SimulationCycleCollapse.idObsSim_faithful step native

abbrev ExtendedState := PState × Bool

inductive ExtendedEvent where
  | passage (event : PEvent)
  | switch
  deriving Repr, DecidableEq

def extendedStep (s : ExtendedState) : ExtendedEvent → ExtendedState
  | .passage e => (step s.1 e, s.2)
  | .switch => if s.1.halted then s else (s.1, !s.2)

def observed (s : ExtendedState) : NativeObservation × Bool := (native s.1, s.2)

def originalEvent : ExtendedEvent → Option PEvent
  | .passage e => some e
  | .switch => none

theorem switch_preserves_passage (s : ExtendedState) : (extendedStep s .switch).1 = s.1 := by
  cases h : s.1.halted <;> simp [extendedStep, h]

theorem switch_is_reversible (s : ExtendedState) : extendedStep (extendedStep s .switch) .switch = s := by
  obtain ⟨p, b⟩ := s
  cases h : p.halted <;> simp [extendedStep, h]

theorem halted_switch {s : ExtendedState} (halt : s.1.halted = true) : extendedStep s .switch = s := by
  simp [extendedStep, halt]

/-- Erasing the admitted switches recovers the old state for the entire
history, including every original budget, refusal, and protected pair. -/
theorem replay_projects (history : List ExtendedEvent) (s : ExtendedState) :
    (run extendedStep history s).1 = replayP (history.filterMap originalEvent) s.1 := by
  induction history generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change (run extendedStep rest (extendedStep s e)).1 = _
    rw [ih]
    cases e with
    | passage e => rfl
    | switch =>
      change replayP (rest.filterMap originalEvent) (extendedStep s .switch).1 = _
      rw [switch_preserves_passage]
      rfl

theorem old_observation_projects (history : List ExtendedEvent) (s : ExtendedState) :
    (observed (run extendedStep history s)).1 = native (replayP (history.filterMap originalEvent) s.1) :=
  congrArg native (replay_projects history s)

def passageEmbedding (b : Bool) : ObsSim step extendedStep native observed where
  enc s := (s, b)
  tr _ e := [.passage e]
  comm _ _ := rfl
  obsMap view := (view, b)
  obs_comm _ := rfl

theorem passage_embedding_faithful (b : Bool) (a a' : NativeObservation)
    (h : (passageEmbedding b).obsMap a = (passageEmbedding b).obsMap a') : a = a' :=
  congrArg Prod.fst h

def visibleToggle : ObsSim toggle extendedStep id observed where
  enc b := (genesisP, b)
  tr _ _ := [.switch]
  comm _ _ := rfl
  obsMap b := (native genesisP, b)
  obs_comm _ := rfl

theorem visible_toggle_is_faithful (a b : Bool) (h : visibleToggle.obsMap a = visibleToggle.obsMap b) : a = b :=
  congrArg Prod.snd h

theorem visible_round_trip :
    let s := visibleToggle.enc false
    let t := extendedStep s .switch
    extendedStep t .switch = s ∧ observed t ≠ observed s ∧ t.1 = s.1 ∧ t.1.budget = s.1.budget := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  exact fun h => (by decide : (true : Bool) ≠ false) (congrArg Prod.snd h)

#print axioms budget_toggle_is_injective
#print axioms native_constant_on_cycle
#print axioms toggle_no_faithful_native
#print axioms native_identity_faithful
#print axioms replay_projects
#print axioms old_observation_projects
#print axioms visible_toggle_is_faithful
#print axioms visible_round_trip

end Aleph.ObservedCycles
