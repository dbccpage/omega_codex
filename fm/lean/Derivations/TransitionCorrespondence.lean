import TapeTransitionInvariantModels
import Computation.AuthorizationMachines

/-! Correspondence between the manifest-bound transition model and Omega's finite model. -/
namespace OmegaCodex.TFQM.AuthorizationCorrespondence

open Aleph.AuthorizationIncompleteness
open OmegaCodex.Computation.AuthorizationMachines

def toOmega : TapeTransitionInvariantModels.Configuration → TapeTransition.Configuration
  | .runningBlank => .runningBlank
  | .runningMarked => .runningMarked
  | .haltedBlank => .haltedBlank
  | .haltedMarked => .haltedMarked

def toSource : TapeTransition.Configuration → TapeTransitionInvariantModels.Configuration
  | .runningBlank => .runningBlank
  | .runningMarked => .runningMarked
  | .haltedBlank => .haltedBlank
  | .haltedMarked => .haltedMarked

def toOmegaControl : TapeControlModels.ControlOutcome → TapeControl.ControlOutcome
  | .advance => .advance
  | .stay => .stay
  | .halt => .halt

theorem source_round_trip (c : TapeTransitionInvariantModels.Configuration) :
    toSource (toOmega c) = c := by cases c <;> rfl

theorem omega_round_trip (c : TapeTransition.Configuration) :
    toOmega (toSource c) = c := by cases c <;> rfl

theorem transitions_agree (c : TapeTransitionInvariantModels.Configuration) :
    toOmega (TapeTransitionInvariantModels.nextConfiguration c) =
        TapeTransition.nextConfiguration (toOmega c) ∧
      toOmegaControl (TapeTransitionInvariantModels.transitionControl c) =
        TapeTransition.transitionControl (toOmega c) := by
  cases c <;> exact ⟨rfl, rfl⟩

theorem contracts_agree (c : TapeTransitionInvariantModels.Configuration) :
    TapeTransitionInvariantModels.cleanTerminalContract.accepts c =
        TapeTransition.cleanTerminalContract.accepts (toOmega c) ∧
      TapeTransitionInvariantModels.markedCellContract.accepts c =
        TapeTransition.markedCellContract.accepts (toOmega c) := by
  cases c <;> exact ⟨rfl, rfl⟩

#print axioms source_round_trip
#print axioms omega_round_trip
#print axioms transitions_agree
#print axioms contracts_agree

end OmegaCodex.TFQM.AuthorizationCorrespondence
