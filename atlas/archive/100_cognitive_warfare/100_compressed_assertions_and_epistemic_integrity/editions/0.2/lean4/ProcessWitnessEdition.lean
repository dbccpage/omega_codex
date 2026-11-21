/-!
# ProcessWitnessEdition (Paper 009, edition 0.2, 2026-11-15)

Classifies a failed assertion from a hash-matched replay, an unauthenticated
intent mark, and an independent process trace. A self-reported intent with no
trace stays unclassified. Equal public hashes can still receive different
classes when the mark or the trace changes, so the class is not an
authentication of the speaker. AuthorityEffect stays none.

This module does not replace `WarrantAndDeception.lean`. Draft 0.1 keeps its
22 theorems. Lean 4.35.0. No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace ProcessWitnessEdition

inductive IntentMark where
  | none
  | selfReportedStrategic
  deriving DecidableEq, Repr

inductive ProcessTrace where
  | absent
  | strategicFlipObserved
  | encoderDiverged
  deriving DecidableEq, Repr

inductive ProcessClass where
  | strategicDeception
  | encodingFault
  | unclassified
  deriving DecidableEq, Repr

structure Record where
  sourceHash : Bool
  replayHash : Bool
  replayDiverges : Bool
  intent : IntentMark
  trace : ProcessTrace
  deriving DecidableEq, Repr

def classify (r : Record) : ProcessClass :=
  if r.replayHash != r.sourceHash then
    .unclassified
  else if r.replayDiverges && r.intent == .selfReportedStrategic && r.trace == .strategicFlipObserved then
    .strategicDeception
  else if r.replayDiverges && r.intent == .none && r.trace == .encoderDiverged then
    .encodingFault
  else
    .unclassified

def authorityEffect : Bool := false

def lieRecord : Record := ⟨true, true, true, .selfReportedStrategic, .strategicFlipObserved⟩
def bugRecord : Record := ⟨true, true, true, .none, .encoderDiverged⟩
def selfReportOnly : Record := ⟨true, true, true, .selfReportedStrategic, .absent⟩
def hashMismatch : Record := ⟨false, true, true, .selfReportedStrategic, .strategicFlipObserved⟩
def intentNoneOnStrategicTrace : Record := ⟨true, true, true, .none, .strategicFlipObserved⟩
def divergenceWithoutTrace : Record := ⟨true, true, true, .none, .absent⟩

theorem strategic_trace_classifies_deception :
    classify lieRecord = .strategicDeception := by
  decide

theorem encoder_trace_classifies_encoding_fault :
    classify bugRecord = .encodingFault := by
  decide

theorem self_report_without_trace_is_unclassified :
    classify selfReportOnly = .unclassified := by
  decide

theorem hash_mismatch_is_unclassified :
    classify hashMismatch = .unclassified := by
  decide

theorem intent_none_is_not_deception :
    classify intentNoneOnStrategicTrace = .unclassified := by
  decide

theorem divergence_without_trace_is_unclassified :
    classify divergenceWithoutTrace = .unclassified := by
  decide

theorem public_hashes_do_not_determine_class :
    lieRecord.sourceHash = bugRecord.sourceHash ∧
    lieRecord.replayHash = bugRecord.replayHash ∧
    lieRecord.replayDiverges = bugRecord.replayDiverges ∧
    classify lieRecord ≠ classify bugRecord := by
  decide

theorem authority_effect_is_none :
    authorityEffect = false := by
  decide

theorem classification_does_not_grant_authority :
    authorityEffect = false ∧ classify lieRecord = .strategicDeception := by
  decide

#print axioms strategic_trace_classifies_deception
#print axioms encoder_trace_classifies_encoding_fault
#print axioms self_report_without_trace_is_unclassified
#print axioms hash_mismatch_is_unclassified
#print axioms intent_none_is_not_deception
#print axioms divergence_without_trace_is_unclassified
#print axioms public_hashes_do_not_determine_class
#print axioms authority_effect_is_none
#print axioms classification_does_not_grant_authority

end ProcessWitnessEdition
