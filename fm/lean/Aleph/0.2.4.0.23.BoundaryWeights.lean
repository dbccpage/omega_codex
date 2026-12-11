import Derivation.BoundaryCancellation
import Derivation.RenamingStructure
import Derivation.WeightProfile
import Derivation.TraceAlgebra
import Aleph.«0.4.4.0.23.Core»
import Aleph.«1.2.0.0.27.GeneralBoundaryCancellation»
import Analysis.HarmonicResidualL1

/-!
# Aleph.«0.2.4.0.23.BoundaryWeights»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/BoundaryWeights.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. It imports pfp Derivation modules. Those modules declare the same Derivation names as Aleph.«0.0.2.3.3.DerivationBasic». The joint environment does not support that load. The declarations in this file stay.
-/

namespace OmegaCodexEschaton.BoundaryWeights
open OmegaCodex.Core

/-- Give each list-shaped sector its signed coefficient after two boundaries. -/
def twice (cell : List Nat) : Staging (List Nat) :=
  fun face => LadderGeneral.coeffN face (LadderGeneral.pushN (LadderGeneral.bdN cell))

/-- The recovered and maintained owners compute identical coefficients. -/
theorem same_coefficient (cell face : List Nat) :
    twice cell face = WitnessedDifference.GeneralBoundaryCancellation.coeffN face
      (WitnessedDifference.GeneralBoundaryCancellation.pushN
        (WitnessedDifference.GeneralBoundaryCancellation.bdN cell)) := rfl

/-- Sum the cell contributions with explicitly supplied signed weights. -/
def weightedTwice : List (Int × List Nat) → Staging (List Nat)
  | [] => vzero
  | (w, cell) :: rest => vadd (vsmul w (twice cell)) (weightedTwice rest)

theorem weighted_cancellation (cells : List (Int × List Nat)) :
    weightedTwice cells = vzero := by
  induction cells with
  | nil => rfl
  | cons wc rest ih =>
    obtain ⟨w, cell⟩ := wc
    funext face
    simp [weightedTwice, ih, vadd, vsmul, vzero, twice, BoundaryCancellation.d2_zero_unrestricted]

/-- At the vertex labelled zero, dropping alternating signs changes the triangle result. -/
theorem triangle_sign_control :
    twice [0,1,2] [0] = 0 ∧ LadderGeneral.coeffN [0]
      (BoundaryCancellation.pushNoSign (BoundaryCancellation.bdNoSign [0,1,2])) = 2 := by decide

/-- Forgetting individual signs can change the squared sum of two weighted inputs.
The exact two-channel criterion comes from the archived integer readout. -/
theorem sign_blind_iff (a b : Int) :
    (∀ x y x' y', WeightProfile.ModulusBlind x y x' y' →
      WeightProfile.readOut a b x y * WeightProfile.readOut a b x y =
      WeightProfile.readOut a b x' y' * WeightProfile.readOut a b x' y') ↔ a*b = 0 :=
  WeightProfile.descent_iff_subsingleton_support a b

open WitnessedDifference.HarmonicResidualL1

/-- On the shared-edge fixture the balanced cost exceeds the minimum by
exactly 2|c|. Candidates are all integer vertex potentials; cost is edgewise L1. -/
theorem shared_edge_gap (c : Int) :
    twoCost (2*c,c,c,c,c) = twoCost (twoResidual (4*c) 0 0 0 0) + 2*c.natAbs ∧
    ∀ a b d e : Int, twoCost (twoResidual (4*c) 0 0 0 0) ≤ twoCost (twoResidual (4*c) a b d e) := by
  rw [two_harmonic_cost, two_attained]
  exact ⟨by omega, two_lower_bound c⟩

theorem triangle_optimum (c a b d : Int) :
    triCost (c,c,c) ≤ triCost (triResidual (3*c) a b d) :=
  tri_harmonic_is_l1_minimal c a b d

open PrimitivePassage

/-- A legal normalization preserves the final state on every supplied initial sheet. -/
theorem normalized_replay (events : List PEvent) (s : PState) :
    replayP (TraceAlgebra.nf events) s = replayP events s := TraceAlgebra.nf_sound events s

theorem equal_replay_distinct_forms :
    (∀ s, replayP [PEvent.setBudget 1, PEvent.setBudget 2] s = replayP [.setBudget 2] s) ∧
    TraceAlgebra.nf [.setBudget 1, .setBudget 2] ≠ TraceAlgebra.nf [.setBudget 2] :=
  TraceAlgebra.rewrite_not_complete

end OmegaCodexEschaton.BoundaryWeights

#print axioms OmegaCodexEschaton.BoundaryWeights.twice
#print axioms OmegaCodexEschaton.BoundaryWeights.same_coefficient
#print axioms OmegaCodexEschaton.BoundaryWeights.weightedTwice
#print axioms OmegaCodexEschaton.BoundaryWeights.weighted_cancellation
#print axioms OmegaCodexEschaton.BoundaryWeights.triangle_sign_control
#print axioms OmegaCodexEschaton.BoundaryWeights.sign_blind_iff
#print axioms OmegaCodexEschaton.BoundaryWeights.shared_edge_gap
#print axioms OmegaCodexEschaton.BoundaryWeights.triangle_optimum
#print axioms OmegaCodexEschaton.BoundaryWeights.normalized_replay
#print axioms OmegaCodexEschaton.BoundaryWeights.equal_replay_distinct_forms
