import Aleph.«0.4.1.13.4.FiniteObstruction»
import Aleph.«1.1.0.0.141.ProposalAdmissionBridge»

/-!
# PFP 008 — TowerRetraction
Source: `ANA-050-PFP/008_pfp_mssn_tower_challenges_and_retraction_benchmarks/paper.md`
Base: 245dcbdafe8559f5350ab04f21bde8470bd3234c
Source blob: 5eb924f3e351a974a9e2b8830f38c2e048cb808d
AuthorityEffect: None. Review candidate; compilation NOT_RUN for this revision.

PFP008-01–04: old-context retraction, refusal retaining the actual new packet, semantic countermodel and disjoint opcode blocks. PFP008-06: source flow-counterexample and canonical dual-certificate separation.

Retained obligations / evidence (not implied by the Lean fragment):
The inductive grammar here is a context-map abstraction, not the archived byte parser. Full source fixtures FlowCertificate (ExactRat), Level16IndObject, Level21DiscreteRegge, Level22FibredDependentContexts, Level23SheafDescent and their exact census remain authoritative. PFP008-05,07–end: source-bound grades, measured/NOT_RUN panels, exact paired p-values and trace corrections stay in their original files.

Existing owners below are checked by name on import; their declarations are not
cloned. New proofs are source-specific finite abstractions, not verification of
Python/Rust execution, cryptography, provider data, or historical experiments.
-/

#check Aleph.Discovery.Pfp.certificate_equality_alone_insufficient
#check Aleph.Discovery.Pfp.weak_duality
#check Aleph.Discovery.Pfp.certificate_isPhi
#check WitnessedDifference.ProposalAdmissionBridge.factorization_iff_fiber_constancy

namespace PFPReview.F008

/-- §2: only Diff inhabits the old MSS-0 carrier. The new representation
may be new, and refusal preserves the actual new object as residual. -/
inductive Old where
  | diff
deriving DecidableEq

inductive New where
  | diff
  | atom (word : String)
  | application (op : Nat) (args : List New)
deriving DecidableEq

def liftOld : Old → New
  | .diff => .diff

def forgetNew : New → Sum Old New
  | .diff => .inl .diff
  | p => .inr p

theorem old_round_trip (x : Old) :
    forgetNew (liftOld x) = .inl x := by cases x; rfl

theorem new_atom_retained (word : String) :
    forgetNew (.atom word) = .inr (.atom word) := rfl

/-- §3: left inverse implies injectivity, not conservativity of consequence. -/
theorem left_inverse_injective {X Y : Type} (up : X → Y) (down : Y → X)
    (h : ∀ x, down (up x) = x) (x y : X) (he : up x = up y) :
    x = y := by
  have hd := congrArg down he
  rw [h x, h y] at hd
  exact hd

theorem round_trip_not_conservativity :
    ∃ (up down : Bool → Bool) (old new : Bool → Prop),
      (∀ x, down (up x) = x) ∧ new (up true) ∧ ¬ old true :=
  ⟨id,id,fun _ => False,fun _ => True,fun _ => rfl,trivial,id⟩

/-- §4: eight-wide opcode blocks, source domain stages ≥22. -/
def InBlock (stage opcode : Nat) : Prop :=
  8 * stage ≤ opcode ∧ opcode < 8 * stage + 8

theorem opcode_blocks_disjoint {s t k : Nat} (h : s < t)
    (hs : InBlock s k) (ht : InBlock t k) : False := by
  unfold InBlock at hs ht
  omega

/-- §5: the load (1,0,0) at zero potential has primal value one.
The candidate flow (1,0,0) has objective one but fails conservation. -/
def primalAtZero (load : Int × Int × Int) : Nat :=
  load.1.natAbs + load.2.1.natAbs + load.2.2.natAbs

def dualValue (load flow : Int × Int × Int) : Int :=
  load.1 * flow.1 + load.2.1 * flow.2.1 + load.2.2 * flow.2.2

def divergence (flow : Int × Int × Int) : Int × Int × Int :=
  (flow.2.2-flow.1,flow.1-flow.2.1,flow.2.1-flow.2.2)

theorem zero_gap_not_balanced :
    (primalAtZero (1,0,0) : Int) = dualValue (1,0,0) (1,0,0) ∧
    divergence (1,0,0) ≠ (0,0,0) := by decide

end PFPReview.F008
