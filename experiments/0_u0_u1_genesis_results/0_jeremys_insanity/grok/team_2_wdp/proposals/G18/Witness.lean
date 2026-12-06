/-!
G18. Kill. Two 151 records. Lean does not equate them.

Archive census: 114 proved, 33 definitions, 2 admitted primitives,
2 source records, 0 remaining.
Live folder: 63 derived and 88 owed.
-/

set_option autoImplicit false

namespace GrokCosmos

structure ArchiveCensus151 where
  provedLean : Nat
  definitionCount : Nat
  admittedPrimitive : Nat
  sourceRecord : Nat
  remaining : Nat
  deriving DecidableEq, Repr

structure LiveFolder151 where
  derived : Nat
  owed : Nat
  deriving DecidableEq, Repr

def archiveCensus151 : ArchiveCensus151 where
  provedLean := 114
  definitionCount := 33
  admittedPrimitive := 2
  sourceRecord := 2
  remaining := 0

def liveFolder151 : LiveFolder151 where
  derived := 63
  owed := 88

inductive Census151Record where
  | archive (row : ArchiveCensus151)
  | live (row : LiveFolder151)
  deriving DecidableEq, Repr

def archiveRecord151 : Census151Record := .archive archiveCensus151
def liveRecord151 : Census151Record := .live liveFolder151

def archiveLabel151 : String := "archive census 151, 0 remaining"
def liveLabel151 : String := "live folder 151, 63 derived, 88 owed"

theorem g18_archive_breakdown :
    archiveCensus151.provedLean + archiveCensus151.definitionCount +
        archiveCensus151.admittedPrimitive + archiveCensus151.sourceRecord +
        archiveCensus151.remaining = 151 := by
  decide

theorem g18_live_breakdown : liveFolder151.derived + liveFolder151.owed = 151 := by
  decide

theorem g18_records_differ :
    archiveRecord151 ≠ liveRecord151 ∧ archiveLabel151 ≠ liveLabel151 := by
  decide

end GrokCosmos
