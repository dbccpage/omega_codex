# Provenance & Axiom Census

## Toolchain
- Lean (version 4.34.0, x86_64-w64-windows-gnu)
- Lake version 5.0.0-src+293d5d0

## Axiom Footprint
All proofs in `CompositionalAssurance` rely exclusively on standard kernel principles:
- `propext` (Propositional Extensionality)
- `Quot.sound` (Quotient Soundness)
- Zero `sorry` declarations.

## Move note (GAP-007 merge, 2026-09-22)
- Moved from the PO-002 package (`projection_residuals_ai_governance/lean4/`, Lake package
  `«compositional_assurance»`, `lean-toolchain` pin `leanprover/lean4:v4.32.2`) into GAP-007
  `lean4/` as the second `lean_lib` of package `«governed_swarm»` (pin `leanprover/lean4:v4.34.0`).
  The five `.lean` files moved by `git mv` with unchanged bytes; custody commit `4435cbc0`.
- Before the move this file named Lean 4.34.0 while the package pinned v4.32.2. After the move the
  pin and the toolchain used for the build agree (v4.34.0, Lake 5.0.0).
- The earlier axiom report listed 7 of the 24 theorems. The regenerated census of all 24 is in
  `AXIOM_REPORT_CompositionalAssurance.txt`; the per-declaration table is in `MANIFEST.md`.
- A build or census is a receipt about these files and this toolchain, not a verdict on a paper claim.
