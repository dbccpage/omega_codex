# Apeiron I · Change log

## First working draft

[Paper](paper.md) · [Claim ledger](paper_claim_ledger.md)

The base is [dbccpage/omega_codex at 8d51e6fb322d66c9c7d160bf23e14cc653405d6e](https://github.com/dbccpage/omega_codex/tree/8d51e6fb322d66c9c7d160bf23e14cc653405d6e/atlas/000-APEIRON). The paper, ledger and change log were empty. The supplied Apeiron note contributed the lamp table, the formation and elimination questions, the distinction among Apeiron, Aleph and AlephIR, and the caution about Morita equivalence. Section 6 cites the local review and selected extracts directly. The literature discussion is selective. All source documents are unchanged.

The draft adds the two-sided condition for a row product, the capacity qualification on the cycle, a first-failure bound with a matching construction for missed flashes, and a bilingual example with two shortest translations. It uses the repository's pinned Lean directly. This revision has no root `code/rust/Cargo.toml`, so the dependency-free Cargo package is local to this paper.

### Reproduce the checks

Run from `atlas/000-APEIRON` with [the pinned Lean version](../../lean-toolchain) and a Rust toolchain with Cargo and rustfmt.

```sh
lean --version
lean -DwarningAsError=true lean4/Apeiron.lean
cargo fmt --manifest-path code/rust/Cargo.toml --check
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
cargo run --offline --locked --quiet --manifest-path code/rust/Cargo.toml
```

Lean 4.35.0 checked the file with warnings treated as errors. The [25 dependency queries](lean4/Apeiron.lean#L378-L402) returned the following groups. Names in the table are relative to `Apeiron`.

| Dependencies | Declarations |
|---|---|
| None | `Terms.exact_same`, `Terms.coarsest`, `Terms.refines`, `Terms.revision`, `Terms.bilingual`, `Pulse.three`, `Pulse.forced`, `Pulse.Tracks.shift` |
| `propext` | `Words.append_run`, `Pulse.attained`, `Pulse.finite_ambiguity`, `Pulse.pulse_law`, `Pulse.alignment`, `Pulse.translations`, `Pulse.separator`, `Pulse.no_shorter` |
| `propext` and `Quot.sound` | `Terms.row_eq`, `Terms.descends`, `Terms.replay`, `Terms.factors`, `Words.product_iff`, `Pulse.first_failure`, `Pulse.dissent`, `Pulse.freeze`, `Pulse.five` |

These are Lean dependencies. Even proofs in the first row still use the host's type theory. No declaration reported `Classical.choice` or `sorryAx`. The file has no Mathlib dependency.

Rust 1.101.0 passed formatting and all five tests. The program returned two blocks for the current reading and three for the displayed two- or three-column alternatives. The return-point enumeration reproduced the table in Section 4. A separate test checked the first rival size for sample lengths $3,6,\ldots,30$. Of the seven words through length two, exactly `pq` and `qp` matched. Each comparison revisited a pair after three distinct pairs. The extra probe `p` separated them after one use.

### Checked inputs

The SHA-256 digests identify the local sources tested on top of the base revision.

| File | SHA-256 |
|---|---|
| [Lean](lean4/Apeiron.lean) | `0cae526796ab424784d6ae5a24eb7b3c4048a46ebe25ef98ce7328127911a491` |
| [Rust](code/rust/src/main.rs) | `b39327ff6109b7bd0f511dd14a419bedd3dac5969d9c1243e7982ba239da8169` |
| [Manifest](code/rust/Cargo.toml) | `db4b83f3c5c657479b7311793375b06e7adacdf5aad7e7a78adef9cccf63dc7f` |
| [Lockfile](code/rust/Cargo.lock) | `c48415ce7c85156c5e73e27920236c6489fffef323fe93a3066e89f3f829700a` |

### Atlas scope

The base DAG contains no Apeiron claim. The local context came from a depth-one extract of the committed graph around DER-21, DER-23 and TFQ-0452, including their supplied terms and open obligations. The ledger links to the relevant source spans.

The repository's `sync-dag --revision HEAD --dry-run` rejects the base edition before indexing. The v2 manifest names a v1 digest starting with `df37b501`, while the committed `dag/derivation_dag.json` hashes to `4cbb1641`. This prevents a PostgreSQL packet from that edition. The graph and historical manifests are untouched. The evidence above covers the new files only.
