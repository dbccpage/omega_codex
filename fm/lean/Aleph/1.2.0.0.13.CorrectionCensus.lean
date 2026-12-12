import Aleph.«1.2.0.0.48.TwoSidedCorrection»

/-!
# Aleph.«1.2.0.0.13.CorrectionCensus»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/CorrectionCensus.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.13.CorrectionCensus` is a filing address.
-/


open OmegaCodex.Cosmos.TwoSidedCorrection
open OmegaCodex.Cosmos.EncounterPerformance

namespace OmegaCodex.Cosmos.CorrectionCensus

def bits := [false, true]
def sources : List Driver := [.person, .held false, .held true, .tape false, .tape true, .standIn]
def ports : List Port :=
  bits.flatMap fun key => bits.flatMap fun first => sources.map fun driver => ⟨key, first, driver⟩
def windows : List Session :=
  ports.flatMap fun l => ports.map fun r => ⟨l, r⟩

-- Truth from role, entry, and driver, independently of either reader or its returned corrections.
def intended (s : Session) : Bool :=
  match s.left.entry, s.right.entry, s.left.driver, s.right.driver with
  | false, true, .person, .person => true
  | _, _, _, _ => false

def oldSource : Driver → Bool
  | .person | .held _ => true
  | _ => false

def original := windows.filter (fun s => oldSource s.left.driver && oldSource s.right.driver)
def leftYes (s : Session) := accept false (leftView s)
def rightYes (s : Session) := accept true (rightView s)

#guard windows.length == 576
#guard original.length == 144
#guard original.all (fun s => (leftYes s == intended s) && (rightYes s == intended s))
#guard (windows.filter intended).length == 4
#guard (windows.filter leftYes).length == 12
#guard (windows.filter rightYes).length == 12
#guard windows.all (fun s => (leftYes s && rightYes s) == intended s)
#guard (windows.filter (fun s => leftYes s && !(intended s))).length == 8
#guard (windows.filter (fun s => rightYes s && !(intended s))).length == 8

-- A different two-sided row pair also fits the reversing code but is outside the named request.
def otherPair : Session := ⟨⟨true, false, .person⟩, ⟨false, true, .person⟩⟩
#guard !leftYes otherPair && !rightYes otherPair

-- Numeric audit of one actual chosen order. The right tape and the right replacement both fool Left.
#guard leftYes (atPair false true .person (.tape true))
#guard !leftYes (atPair true true .person (.tape true))
#guard leftYes (atPair false true .person .standIn) && !rightYes (atPair false true .person .standIn)

-- Two independent local warrants for returned corrections still hold at live on the unrestricted domain.
example (l r : Bool) :
    ReaderWarrantsAt leftView readsLeft
      (fun s => (leftView s).corrections = (!s.left.firstPulse, s.left.firstPulse)) (live l r).val ∧
    ReaderWarrantsAt rightView readsRight
      (fun s => (rightView s).corrections = (!s.right.firstPulse, s.right.firstPulse)) (live l r).val :=
  ⟨fixed_reader_warrants_returns leftView false _ (both_fixed_readers l r).1.1,
   fixed_reader_warrants_returns rightView true _ (both_fixed_readers l r).2.1⟩

-- The second query depends on the first received answer.
def adaptive : PressureTest Bool :=
  .pulse true (.pulse false (.finish false) (.finish true)) (.finish false)
#guard adaptive.run (reply .person false) && adaptive.run (reply .standIn false)
end OmegaCodex.Cosmos.CorrectionCensus
