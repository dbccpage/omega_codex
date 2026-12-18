# Change Log — DDC Reconstruction Zero

**Companion to:** `paper.md`, `paper_claim_ledger.md` (reconstruction
versions; intended destination `reconstruction/paper_change_log.md`
inside ANA-080-DDC — see paper §0.1). Does **not** overwrite the
historical `paper_change_log.md`, and does not continue its version
sequence: reconstruction versioning starts at R0.
**AuthorityEffect:** None. **Pushed:** no.

## R0 — 2026-12-18 (Slice C draft, unpushed)

Initial reconstruction-zero draft of the paper/ledger trio.

- **Custody / rename trio.** The historical ANA-080-DDC trio was already
  renamed in-repo to `paper.md` / `paper_claim_ledger.md` /
  `paper_change_log.md` (staged byte-identical in this PR; not present at head 3deaf5d7, per verified fetch
  record; not re-fetched for this slice). This trio is therefore a
  reconstruction version destined for `reconstruction/` under
  ANA-080-DDC, additive beside the historical files. No historical file
  is overwritten, renamed, or retired by this draft; historical
  old-name deletions and the repo-wide inbound-reference search remain
  owed on their own track.
- **Foundation inverted.** Container, metric, and cochain structure —
  starting furniture in the historical paper — are demoted to
  destinations (paper §0, ledger DDC-001). Stages 0–2 constructed from
  distinctions/reports/demands only.
- **Theorem 1 (repair–erasure) stated and proved** (paper §3,
  DDC-008…011): no decoder through a collision; erasure (any
  post-processing) cannot repair; decoder exists iff report is
  demand-compatible. Finite exhaustive control
  `check_repair_erasure.py`: 729 `(p,q)` pairs, 10,692 erasure cases,
  2 boundary controls, exact integers — run green for this draft.
- **`Φ1`/`Γ2` demoted to verdicts** (zero/nonzero) at Stage 2;
  magnitudes, norms, and monotonicity priced to Stage 6 (DDC-013/014,
  DDC-026). Trichotomy retained as destination with explicit precedence
  rule for `(Φ1≠0, Γ2≠0)`; historical §6 coordinate assignment adopted,
  §23.1 swap fenced (DDC-017/018).
- **Alphabet as destination.** Eight letters recast as forced roles with
  per-letter derivation status; completeness explicitly not claimed;
  successor rules, after-`M` set, `T` absorption, and empty-tape refusal
  fenced as Stage-4 derive-or-adopt items with provenance, not Stage-2
  facts (DDC-020…022).
- **Stages 3–10 stated as obligations** with entry conditions,
  deliverables, and falsifiers (paper §7, DDC-023…030): receipts/tape
  composition, alphabet typing/FSM, cochain recovery, metric/detector
  adequacy, lift/descent/deformation licensing, integration/authority
  boundary, equivalence/normal forms/completeness, analytic/external
  Terms. Historical "not yet constructed" list and body-only claims
  OE010-14…17 are carried as owed ledger rows, not dropped.
- **Epistemic labels introduced** (paper §0.2): DEFINITION,
  DERIVED-FINITE, DESTINATION, OBLIGATION, TERM, SUPPLIED-HISTORICAL,
  REFUTED-AS-STATED; relationship and verification status separated in
  the ledger; no claim kernel-checked.
- **Not done in R0:** no push, no PR, no repo fetch, no Lean/Rust
  verification, no mapping yet for historical OE010-02/06/07/08/09…17
  beyond the coverage fence in the ledger, no reconciliation with
  Slices A/B of this reconstruction (parallel work; cross-slice
  consistency check owed before any landing).

## Historical log (pointer only)

The historical change log (`paper_change_log.md` at the ANA-080-DDC
root, formerly `dda_trace_calculus_change_log.md`) remains the record
for the historical paper, including its v0.1.0 entry and the absence of
a v0.2.0 entry for the ledger's discharged improver/adversary
obligations. This reconstruction log neither edits nor supersedes it;
if the reconstruction is ever promoted over the historical trio, that
promotion — with declaration-level coverage and retirement decisions —
gets its own entry here and there.
