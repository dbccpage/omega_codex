<!-- markdownlint-disable MD013 -->

# Change log

AuthorityEffect: None. GenesisEffect: None.

## 2026-12-30 — Two reduced-description boundaries

Added sections 3.1 (attained inverse and allowed decoder) and 3.2 (preparation, one-step kernel and Markov closure), claims C40 to C43, `code/reduced_description_boundaries.py` and its tests. The existing statements, Lean examples and receipts are unchanged.

## 2026-12-15 — Consolidation

Source commit `bc514db18c3e89eb996f310830e5a048451e6eeb`.

One manuscript replaces the active texts of papers 110, 120, and 130. The stop-bit simulator and its validation tests move here. Blob hashes of the retired sources are in `source_provenance.json`.

Corrections adopted from `Aleph.Discovery.FiberDescent`, not from the old prose:

- Total uniqueness on all of \(M\) is not equivalent to surjectivity. The converse needs the fiber law and a non-subsingleton codomain. Empty source and singleton codomain is the boundary.
- Sufficiency is "equal reports imply equal demands". A sufficient report may split an answer class. Minimal sufficiency is kernel equality.
- \(h_n\) stays horizon-relative. The delayed machine is the negative control.

Added in this consolidation, and not present as these statements in the three manuscripts:

- Selected composition for every inner map is equivalent, on the finite carrier, to the fiber law. The general converse of the quantified form is proved. One inner map is not enough: hidden leak.
- The null line equals its orthogonal, so an ordinary section need not be an orthogonal section. The integer specialization is checked in Lean. The missing Regge script stays missing.
- The TFQM population numbers are replayed as a rational descent failure, with the rotated vectors distinguished from their populations.

Not claimed: DeWitt superspace, a new obstruction calculus, a close of PO-023, or a re-run of the J011 receipt.
