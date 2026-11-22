# Change log for Finite to Continuum in Omega Codex

## PR #503 — Round three, published navigation and integration

A heading or HTML anchor shown only inside a fenced example previously counted as a published destination. The checker now excludes fenced examples from navigation and evidence tables. After integration with main at 3fac0ce7a, all 17 tests passed and the checker matched 958 sources, 38 claims, 240 local link references, 25 DAG nodes, 28 edges, and 22 named declarations in 11 receipts.

## PR #503 — Round two, evidence substitution

The original checker accepted an unrelated theorem from the correct receipt, an omitted negative control, and a deleted discharge edge. The corrected checker binds all 22 claim witnesses and checks the extension edges for G1–G4. All 15 tests passed, including regressions for these substitutions and duplicate declarations.

## PR #503 — Round one, theorem scope

Corrected P13 to state the uniformly continuous extension equivalence and P27 to require scalar cancellation. The rational-square and product-ring examples in Parts II and V exhibit the failed stronger statements. Checked 100 rational input pairs and four finite-field product stages by exact arithmetic.

## 2026-11-21 — First repository edition of the monograph

The local baseline commit `886686c7e08f86effe1ecff2a78a5eb4beb68b2f` preserves the original paper, P01–P24, the dated discovery inventory, and the OWE-10 backlink. The mathematical source revision for this edition is `81a3eaa6abf2066f7a0497afb35b0c51f3c00207`. The discovery checkout was at `03c9a30c1000621b2a5cae345fd5bdacc988d81e` with additional working-tree content.

- Organized the [monograph](paper.md) into six parts and gave every claim a permanent ledger anchor and a link to its argument. Added [P25–P38](paper_claim_ledger.md#edition-claims), including the primitive-root construction, the sharp square-readout budget, the remaining four finite slices, the Mathlib Haar calculation, and the harmonic norm counterexample. The homepage, research map, experiments directory, and two DAG entries lead to this edition.
- Reconciled F1–F8 and G1–G4 with the present graph. OWE-49 has a constructed scalar domain. OWE-50 has a sharp result for the named axis observable. OWE-47 prices two discrete-route terms. OWE-48 and the actual-state question of OWE-10 remain open. [DAG records and edge kinds](paper_claim_ledger.md#graph-records) · [OWE-10 test](paper.md#owe-10)
- Checked 935 original source paths against their discovery-checkout bytes, including all recorded short hashes. Checked the 23 edition additions against their Git sources. The portable [review index](source_review.tsv) records 154 reviewed sources and 804 explicitly pending incidental matches. No discovery count measures theorem coverage.
- The [edition check and reproduction commands](README.md#check-or-revise-the-edition) passed with Python 3.12.14, also using the optional original checkout. The checker matched 25 DAG nodes, 28 typed edges, and 22 named declaration rows to 11 existing Lean receipts with their source and import digests. This edition reuses those receipts. The circle/Haar comparison also has a written argument on a specified analysis host.
- All 12 [reader, worked-example and evidence-control tests](test_monograph.py) passed. The finite calculations covered 100 visible trace cases, the two ten-slot layouts with both anchor values, 10,571 fine-mark/probe cases, 2,080 prefix comparisons, 128 square grids, 33 threshold cells and the wrong-power extrapolation. Five controls exercised false edge promotion, an omitted OWE-10 edge, false Haar discharge, incorrect Lean dependencies, and a missing proof anchor. The reader check follows four paths from the homepage to a proof and an original source. The all-level statements and their terms are in the manuscript and ledger.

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
