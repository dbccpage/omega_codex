# DER-707 · Satisfiability is invariant under exchange of end labels

Source: section 6 of `dag/derivations/01_pregenesis/owe_05/evidence/codex_extension.md`. The model is the two poles per incidence of DER-9140.

An end exchange assigns to each incidence an involution of `Bool`. Renaming both ends of every link keeps local non-collapse exactly when the original links do (`no_local_collapse_iff_renamed`). A completion exists for one exactly when it exists for the other (`completion_invariant`).

Not claimed: a selected end, an intrinsic orientation, or a minimum. No comparison class and no cost measure are fixed.

The Rust sample `label_exchange_census` runs the eight exchanges on three incidences. The three-link obstruction stays unsatisfiable and the two-link subfamily stays satisfiable. That sample is not a minimum.
