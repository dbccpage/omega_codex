# A003 - Root every admitted Lean module in a pinned build

- **Evidence status:** `LANDED_CONDITIONAL` (J011 four-list of 22;
  deleted 205/24 estates not re-measured)
- **Obligation kind:** `AUDIT`
- **Path role:** `MANDATORY_TRUNK`
- **Dependencies:** [A001](A001_freeze_source_revisions.md), [A002](A002_reconcile_manifests.md)
- **Authority effect:** `None`

## Target statement

Create canonical Lake roots, repair imports, and bind the exact toolchain version.

## Invariant

Every admitted theorem source elaborates under one declared Lean toolchain
and import graph.

## Boundary

Textual absence of sorry, admit, or axiom is not a build receipt; stale
and missing imports currently exist.

## Witness

A clean cold build imports every admitted module and emits the expected declaration
inventory.

## Falsifier

Renaming or removing any imported module makes the build fail rather than
silently excluding it.

## Current evidence

2026-08-19. The 205/24 WD and PO estates named in the 2026-08-18
fire were deleted the same day. They are not re-measurable. A003
here is the remaining admitted set: the import closure of
`J011_minimal_publication` (27 modules) under
`lean4/genx/_work_review_queue/grok_pd_night_20260814/`, toolchain
`leanprover/lean4:v4.32.2`.

Four lists have to agree, each from a different source:

1. pin `a003_admitted_modules.txt`
2. files under the J011 Lean home
3. import closure of `J011_minimal_publication`
4. `lean_lib J011Admitted` roots in `lean4/genx/lakefile.lean`

`lake build J011Admitted` from `lean4/genx/` is the elaboration
command. `a003_audit.py` does not run Lake; it fails if any of
the four lists diverge, if the toolchain is not
`leanprover/lean4:v4.32.2`, or if `a003_admitted_closure.json`
is missing or does not match the file bytes. The old census compared lakefile
roots to filenames and stayed green over 47 missing WD imports.
Import-vs-file alone (PR 51) still left the lakefile unbound.

Tests: four-list match; rename `E003_*.lean` fails;
`import DoesNotExist` fails; drop or add a `J011Admitted` root
fails; delete the `J011Admitted` library fails; wrong toolchain
fails; a one-byte edit of `Core.lean` or removal of the hash artifact
fails the hash pin.

This does not root the estate paper's `po000_*.lean` package, the
warehouse `True := by trivial` stubs, or the 180 extra campaign
files next to J011. Those are not this admitted set.

- `a003_admitted_modules.txt`
- `a003_admitted_closure.json`
- `a003_audit.py`
- `test_a003_audit.py`
- `lean4/genx/lakefile.lean` library `J011Admitted`
- `lean4/genx/lean-toolchain` (`v4.32.2`)

## Required deliverables and gates

- A deterministic audit artifact tied to the frozen source revision.
- Exact before/after claim text and a disposition for every affected evidence edge.
- At least one positive control and one adversarial mutation where the audit
  is executable.
- Source, policy, validator, and output hashes with AuthorityEffect None.
- Paper, manifest, and claim-ledger wording aligned to the audit result.

## Nonclaims

Unrooted Lean text is not called mechanized evidence.
