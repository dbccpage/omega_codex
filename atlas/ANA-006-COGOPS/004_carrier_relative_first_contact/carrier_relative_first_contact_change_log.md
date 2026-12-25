# Carrier-Relative First Contact — Change Log

## 2026-12-25 — claim review, verdict laboratory, essay alignment

- Added `carrier_relative_first_contact_claim_ledger.md`: claim-by-claim
  disposition of both PDFs (C1–C17), the Lean disposition, the computed
  both-sides verdict, and the synthesis on alien identification vs
  communication.
- Added `code/first_contact_lab.py`: finite laboratory staging Side A
  (exotic alphabet, gauge relabel, joint refinement) and Side B
  (erasure, presentation nonidentifiability, identification blocked
  relative to a probe class); verdict computed from the fiber/decoder
  conditions with exhaustive-search cross-checks and mutation controls.
  Output receipt: `receipts/first_contact_lab_output.txt`.
- Added `lean/FirstContactVerdict.lean`: the verdict in kernel-checked
  form (joint report is the least common refinement; relabelling
  decodes; constant report admits no decision; nonidentifiable pair;
  `verdict_pair`). Axiom receipt:
  `receipts/first_contact_verdict_axioms.txt` (five theorems
  zero-axiom, `nonidentifiable_pair` [propext]).
- `lean/WTFATA.lean`, `lean/CarrierBridge.lean`: header/comment
  corrections only (stale deposit paths; Part II stub description;
  CarrierBridge build note naming the canonical Aleph ObserverBridge
  owner and the assembled-closure recipe). No proof or definition
  changed; axiom footprints recomputed and identical to the deposited
  receipts. New run receipt: `receipts/verification_2026-12-25.json`.
- The PDFs are frozen deposits and were not edited; the short essay's
  stale §5 source pointers are recorded as claim C16 in the ledger.
- Companion revisions (same pass, in `experiments/what_the_hell/`):
  the four "What the Hell" essays gained dated revision notes aligning
  them with the current demand/report constitution of an observer and
  the fail-closed verification rule; each essay's note lists its exact
  changes.
