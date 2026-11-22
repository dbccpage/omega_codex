# Change log for the OWE-10 working paper

## 2026-11-21 — Completeness and recovery on the actual state metric

- Added a [state-metric test in §3.2](paper.md#32-which-original-terms-control-the-actual-state-metric). It traces completeness to the carrier named in Q-T1, Q-T3 and LE-4, and uniform state recovery to the pullback metric or CSQ-T2 with a decoder for the identity query.
- Compared the inherited prefix metric with the metric obtained from LE-2's compact character test on the same integers. Their exact largest state gaps at depth $n$ are $2^{-n}$ and $1/2$. The integer sequence for the inverse of three rules out every metric combining continuous residue readings, completeness, and uniform state recovery.
- Recorded the compactness equivalence for nested, continuous, jointly separating finite readings in the [claim ledger, P20–P24](paper_claim_ledger.md#state-metrics-and-reading-precision). That equivalence and the Baire argument are written proofs. Lean 4.33.0 checked six new declarations against the existing dyadic import with warnings as errors. Independent arithmetic checks tested 715 depth/multiple pairs across depths 0–10 and all 91 prefix reductions of the inverse of three through depth 12.

## 2026-11-21 — Common states for nested reading fibres

- Moved the three working-paper files into `experiments/finite_to_continuum` and updated the [OWE-10 index](../../dag/derivations/08_finite_to_continuum/owe_10_n23_n26_profile_preorder_and_continuum_admission.md) and the paper's relative source links.
- Added §3.1 to the [paper](paper.md). It identifies the intersection with the preimage of the prescribed thread and proves that every finitely realizable thread has a witness precisely when the actual image is closed. It traces which space is completed in DER-177, Q-T1/Q-T3, PC-1 and LE-4.
- Derived a sufficient state-recovery condition from PC-1 applied to the identity query. Tested the missing inverse-of-three thread with a complete thread-valued answer space, a discrete integer state metric, and the inherited prefix metric.
- Added P16–P19 to the [ledger](paper_claim_ledger.md). Lean 4.33.0 accepted the three new statements and the seven earlier pair statements with warnings as errors. The ledger records their axiom dependencies and identifies the written topology proofs. Realization on the parties' carrier remains open.

## 2026-11-21 — First consolidated manuscript

- Gathered the [OWE-08 dependency test](../../dag/derivations/08_finite_to_continuum/owe_10_finite_terms.md), [tower and topology tests](../../dag/derivations/08_finite_to_continuum/owe_10_tower_selection.md), [CODA conversation](../../dag/derivations/08_finite_to_continuum/owe_10_paper_zoom_conversation.md) and [Fugu review](../../dag/derivations/08_finite_to_continuum/evidence/owe_10_fugu_ultra_v2/README.md) into one [working paper](paper.md). The original OWE-10 page now points to the manuscript. The linked notes carry the detailed proofs, dated discussion and provider evidence.
- Traced the common table for the constant and identity candidates to N08, and the loss of earlier comparisons to its overwrite rule. Added the two-orbit proof, independent retention and exchange controls, and the example separating full availability from a permitted move. Compared the C4 two-step exchange with the original G014 record handoff.
- Added the cyclic-character calculation, the topology comparison on the same dyadic group, the missing integer witness for the inverse of three, and a round-sphere example with separate bounds for linearization error and answer uncertainty.
- Indexed fifteen claims in the [claim ledger](paper_claim_ledger.md). The embedded Lean replay checks seven finite statements using the pinned Lean 4.33.0 toolchain, the existing compiled import, and warnings as errors. All seven reported no axiom dependencies. The continuum and differential geometry sections give written proofs.
- Source baseline for this edition is `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. OWE-10 remains open for realization of compatible threads on the parties' actual carrier and for the internally selected continuum.
