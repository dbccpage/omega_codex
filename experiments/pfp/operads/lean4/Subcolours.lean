/-
OP-18 — Day-2 subcolour erasure, Init-only Lean 4.
Erasure `SubColour -> BaseColour` preserves the base, and — the
point of the OI5_REFINES falsifier — erasure alone cannot
distinguish two distinct subcolours of the same base: both
`Audit.hype_hits` and `Audit.verdict` erase to `Audit`, while
the subcolours themselves are distinct. The refinement check
must therefore compare the subcolour, not its erasure.
-/

inductive BaseColour where
  | Audit | Code | Contract | Diagram | Ledger
  | Paper | Post | Proof | Receipt | State
  deriving DecidableEq, Repr

inductive SubColour where
  | AuditHypeHits | AuditLayoutFindings | AuditLintDiff
  | AuditSfhFindings | AuditShadowViolations | AuditVerdict
  | CodePurged | LedgerSourceHashes
  deriving DecidableEq, Repr

/-- Erasure projection: `Base.sub` -> `Base`. -/
def erase : SubColour -> BaseColour
  | .AuditHypeHits | .AuditLayoutFindings | .AuditLintDiff
  | .AuditSfhFindings | .AuditShadowViolations | .AuditVerdict => .Audit
  | .CodePurged => .Code
  | .LedgerSourceHashes => .Ledger

/-- A subcolour refines exactly its erasure. -/
def refines (s : SubColour) (b : BaseColour) : Prop := erase s = b

theorem erase_audit_hype_hits : erase .AuditHypeHits = .Audit := rfl

theorem erase_audit_verdict : erase .AuditVerdict = .Audit := rfl

theorem erase_code_purged : erase .CodePurged = .Code := rfl

theorem erase_ledger_source_hashes :
    erase .LedgerSourceHashes = .Ledger := rfl

theorem refines_iff_erase (s : SubColour) (b : BaseColour) :
    refines s b ↔ erase s = b := Iff.rfl

/-- Erasure collapses distinct subcolours: the OI5 falsifier in
    Lean form. Swapping `Audit.hype_hits` for `Audit.verdict`
    is invisible to erasure, so the check must use the subcolour. -/
theorem erase_collapses_swap :
    erase .AuditHypeHits = erase .AuditVerdict := rfl

theorem swap_is_distinct :
    SubColour.AuditHypeHits ≠ SubColour.AuditVerdict :=
  fun h => SubColour.noConfusion h

/-- Five lifecycle facets; a complete facet set has all five. -/
inductive Facet where
  | Declaration | SchemaBinding | ExecutorBinding | Validation | Terms
  deriving DecidableEq, Repr

def allFacets : List Facet :=
  [.Declaration, .SchemaBinding, .ExecutorBinding, .Validation, .Terms]

theorem allFacets_length : allFacets.length = 5 := rfl

theorem allFacets_nodup : allFacets.Nodup := by decide

#print axioms erase_audit_hype_hits
#print axioms swap_is_distinct
#print axioms allFacets_nodup
