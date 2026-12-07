# Checked archive append and recall

In the finite model of [§4 of the relational reasoning monograph](../../../atlas/archive/000_relational_reasoning_and_rsi_impossibility/relational_reasoning_and_rsi_impossibility_monograph.md#4-enforced-updates-recall-and-safety), an archive is an ordered list of label and value pairs. Compatibility means that any two rows with the same label have the same value.

[CheckedArchive.lean](../../../lean4/CheckedArchive.lean) proves that checked append returns a list exactly when it equals the ordered concatenation and the concatenation is compatible. This preserves every old and fresh occurrence, including duplicates. Checked recall returns a value exactly when it equals the candidate, occurs at the label, and agrees with all rows at that label. The append theorem uses no axioms. The recall theorem reports `propext`.

The [Rust append implementation](../../../code/rust/src/checked_archive.rs) retains a representative value per label while scanning both inputs. After each accepted row, all scanned values for its label equal that representative. A disagreement is itself a conflicting pair. If the scan succeeds, the returned list copies both input lists in order. Rust uses equality and hashing with their ordinary consistency contract. The recall scan checks every row at the requested label and requires at least one match. Contradictions elsewhere in the archive do not affect that label's recall.

The [Rust tests](../../../code/rust/tests/checked_archive.rs) compare all 1,365 Boolean archives of length up to five against the declarative pairwise compatibility and recall conditions. They check 7,737 archive splits and 5,460 recall queries. Additional tests cover duplicate retention, conflicts within either input or across inputs, missing labels and unaffected recall at other labels. These are checks of supplied archive rows. Persisted writes and truth about unrecorded states require separate evidence.

Replay with `lean +leanprover/lean4:v4.35.0 lean4/CheckedArchive.lean` and `cargo test --locked --manifest-path code/rust/Cargo.toml` from the repository root.
