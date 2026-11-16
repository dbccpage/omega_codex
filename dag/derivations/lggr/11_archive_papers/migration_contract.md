# Lossless consolidation and deletion contract

This records the user's condition for this consolidation: an item may leave LGGR
only after its complete source, derivation and evidence are durably carried by
Omega Codex. A likely DAG location or a copied paper is not a completed import.
The same condition applies to another source repository used in this work.

The unit of removal is an explicit file/package set, with all claims and reverse
dependencies accounted for. An individual matched theorem does not authorize
removing a shared Lean file, a paper package, or a repository.

Before any removal:

1. Preserve the exact publication edition: manuscript, PDF, ZIP, license,
   deposit metadata, Lean/Python source, notebooks, receipts and historical
   support files. Compare the complete source path set and raw SHA-256 values
   with a versioned target manifest. Keep differing editions separately.
2. Resolve every mathematical assertion in that removal unit against explicit
   target definitions, hypotheses and complete theorem types. Check adapters,
   number systems, normalization, quantifiers and every compound conjunct.
   Definitions, scope statements and empirical hypotheses retain their actual
   types; they must not be relabeled as proved mathematics.
3. Rebuild the destination Lean evidence under its pinned toolchain and record
   actual axiom dependencies. A source build, a historical receipt or a theorem
   name alone is insufficient.
4. Run the destination Rust checks, including an independent numerical oracle
   where appropriate, relevant counterexamples, rejected mutations and direct
   Lean/Rust comparisons. Distinguish a Rust program that audits Lean from one
   that independently checks the mathematics.
5. Make the destination Atlas, claim ledger, DAG, derivation text, source maps,
   checks and receipts agree. Close the declared missing derivations and check
   gaps for the removal unit. Preserve unresolved empirical work explicitly;
   an unresolved assertion is not eligible for deletion under the user's
   fully-derived condition merely because it has an OWED node.
6. Audit reverse dependencies, live application/workflow responsibilities,
   commands and links. The target must remain understandable and reproducible
   without the source checkout, unpublished local files or this chat.
7. Verify the complete import at a durable remote destination commit. Record the
   source revision, destination revision, per-file custody map and passed checks.
   A local draft or unmerged PR is not the destination's completed import.
8. Review the exact removal set against that evidence, then remove only that set.
   Keep a discoverable provenance/relocation record and verify the remaining
   source repository and destination after removal. Never remove the destination
   publication copy as part of source cleanup.

The original [archive manifest](archive_manifest.json)
remains the custody baseline. A future completed move must add an explicit
verified destination mapping rather than silently shrinking that manifest to
make its preservation check pass.

Current application: [Volume I](volume_i/README.md).
Its [migration gate](volume_i/migration_gate.json)
is closed. No file is eligible for removal in this pass.
