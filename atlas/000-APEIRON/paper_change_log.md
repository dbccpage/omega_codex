# Apeiron I · Change log

## Corrective pass after review

Jeremy's review of #1871 (2026-12-30) accepted the consolidation with Aleph, the retained results, the vacuity correction and the incomparable learners. It asked for five overstatements to be narrowed. Only `paper.md` and the claim ledger changed. The Lean, the Rust and their hashes are unchanged, so the checks below still apply.

| Finding | Correction |
|---|---|
| F01: the missed flash does not refute learning ≡ compression | Separated record count ($N-1$ for $Q_N$) from an available program ($\le c+\lceil\log_2(N+1)\rceil$ in a fixed language, upper bound only). Narrow claim refuted: "every learning event lowers the least record count". Description length and the broad hypothesis are OPEN |
| F02: a canonical quotient is not a privileged presentation | Refutation restricted to "no common demand-preserving quotient exists". Canonical equivalence, quotient up to isomorphism, encoding, generative language and optimal representation are now distinguished |
| F03: non-unique minima are not a missing optimum | H4-c now reads "minimum length does not uniquely identify a translation" |
| F04: Myhill–Nerode and $L^*$ say less about learning | Existence, identification, computability, cost and termination are separated. $L^*$ is tied to its query protocol |
| F05: failed substitution | R2 is limited to extending a supplied deterministic system. Necessity and sufficiency for concept acquisition are OPEN |

All five broad hypotheses are now OPEN, with a summary table at the end of paper §5. `Agree.run_copies` and `Agree.same_copies` stay as a known-answer AlephIR fixture. The three Aleph implementations were deliberately not consolidated.

## Second working draft · adversarial revision

[Paper](paper.md) · [Claim ledger](paper_claim_ledger.md)

Base: the first draft as merged in #1869 (`ebffb2e0`). Requested by Jeremy on 2026-12-30: incorporate the independent review, drop the assumption of a direction toward more basic structure, and examine five competing hypotheses with researcher, adversary and adjudicator passes.

### What changed

- **Paper.** Rewritten. Section 3 checks each row of the review's table against the Lean source and gives a verdict and an action. Sections 4 to 7 keep eight formal results (R1–R8), take five hypotheses through three passes with explicit labels, and separate six properties (compressibility, computability, provability, comprehensibility, discoverability, generative capability). Section 8 keeps six open questions. The two philosophical terms the brief excluded do not appear.
- **Lean.** The private `Terms` layer is gone. The file imports `BehavioralQuotient`, `ContextualCongruence` and `DemandRelativeElimination` and uses Aleph's `BehavioralEq`, `greatest_invariant_relation` and `BehavioralState` directly. Removed as duplicates: `Terms.run`, `Same`, `Stable`, `Exact`, `exact_same`, `coarsest`, `rel`, `Row`, `row`, `row_eq`, `descends`, `view`, `act`, `replay`. Rebased and kept: `factors`, `refines`, `revision`, `bilingual`, `append_run`, `product_iff`. New: `Agree.run_copies` and `Agree.same_copies` (Aleph's three copies of execution and agreement coincide), `Agree.bilingual_vacuous` (the review's vacuity finding as a theorem), `Pulse.reset_match` (the worked example is not vacuous) and `Pulse.learners_incomparable` (Hypothesis II). The `Pulse` section is unchanged apart from the two new fixtures.
- **Rust.** Unchanged. The review asked for reuse, and nothing in the revision needed new computation.
- **Ledger.** Restructured: Part A (relation to Aleph), Part B (retained results), Part C (hypothesis verdicts), Part D (property separations).

### Review findings, checked

| Finding | Our check | Result |
|---|---|---|
| Duplicate object layer | Read the three Aleph files; proved the identifications in Lean | Confirmed. Aleph has its own triplication |
| `factors` overlaps DRE factorization | DRE factorizes instructions by $\rho$, not records | Overlap is with `comparisonMap`, not DRE |
| `revision` overlaps contextual congruence | `equivD_union` covers the reading half | Operation half kept |
| Bilingual theorem can be vacuous | `Agree.bilingual_vacuous` | Confirmed; `reset_match` gives the example's witness |
| Minimal states ≠ minimal cost | Paper §7 | Confirmed, now explicit |
| Angluin 1987 baseline | Paper §3, §9 | Adopted as the control |
| Finite tables reproduce | Rust rerun below | Reproduced |
| Source hashes match | Rust sources unchanged; Lean changed | New hashes below |

### Reproduce the checks

Lean 4.35.0 is pinned in [lean-toolchain](../../lean-toolchain). The three Aleph imports use only `Init`, so they compile without Lake. From the repository root:

```sh
B=$(mktemp -d)
for f in Aleph/1.1.0.0.204.BehavioralQuotient Aleph/ContextualCongruence \
         Aleph/Core/1.6.DemandRelativeElimination; do
  mkdir -p "$B/$(dirname "$f")"
  (cd fm/lean && lean -R . -o "$B/$f.olean" "$f.lean")
done
cd atlas/000-APEIRON
LEAN_PATH="$B:$(lean --print-libdir)" lean -DwarningAsError=true lean4/Apeiron.lean
cargo fmt --manifest-path code/rust/Cargo.toml --check
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
cargo run --offline --locked --quiet --manifest-path code/rust/Cargo.toml
```

Results on 2026-12-30 in the cloud container:

- The three Aleph modules compiled with exit 0. `DemandRelativeElimination` prints one deprecation warning (`if_pos`, line 473). That is why its build step does not use `-DwarningAsError`.
- `Apeiron.lean` checked with exit 0 and warnings as errors. The 25 dependency queries returned:

| Dependencies | Declarations (relative to `Apeiron`) |
|---|---|
| None | `Agree.run_copies`, `Agree.same_copies`, `Agree.refines`, `Agree.revision`, `Agree.bilingual`, `Agree.bilingual_vacuous`, `Pulse.three`, `Pulse.forced`, `Pulse.Tracks.shift` |
| `propext` | `Words.append_run`, `Pulse.attained`, `Pulse.finite_ambiguity`, `Pulse.pulse_law`, `Pulse.alignment`, `Pulse.translations`, `Pulse.separator`, `Pulse.no_shorter`, `Pulse.reset_match`, `Pulse.learners_incomparable` |
| `propext`, `Quot.sound` | `Agree.factors`, `Words.product_iff`, `Pulse.first_failure`, `Pulse.dissent`, `Pulse.freeze`, `Pulse.five` |

No declaration reported `Classical.choice` or `sorryAx`. The imported `BehavioralQuotient` contains one classical theorem, `unequal_classes_have_distinguishing_word`, which Apeiron does not use.

- Rust 1.100.1 (the first draft recorded 1.101.0): formatting clean, 5 of 5 tests passed, and the program output matched the first draft line for line. Two blocks for "now", three for each two- or three-column alternative. Return points as in the paper's table. `pq` and `qp` match with 3 reachable pairs, and the probe `p` separates them after 1 repetition.

### Checked inputs

| File | SHA-256 |
|---|---|
| [Lean](lean4/Apeiron.lean) | `4439b66159e7df39ca1c1b91bcd22909577ca12bbbbcb8e3aa1b0961eb238e43` |
| [Rust](code/rust/src/main.rs) | `b39327ff6109b7bd0f511dd14a419bedd3dac5969d9c1243e7982ba239da8169` (unchanged) |
| [Manifest](code/rust/Cargo.toml) | `db4b83f3c5c657479b7311793375b06e7adacdf5aad7e7a78adef9cccf63dc7f` (unchanged) |
| [Lockfile](code/rust/Cargo.lock) | `c48415ce7c85156c5e73e27920236c6489fffef323fe93a3066e89f3f829700a` (unchanged) |
| [BehavioralQuotient](../../fm/lean/Aleph/1.1.0.0.204.BehavioralQuotient.lean) | `a7502f388dd68413470b77cf61617a7caeecbb0a5998589cf240e10323436ba5` |
| [ContextualCongruence](../../fm/lean/Aleph/ContextualCongruence.lean) | `f0b2801229c59e5426f0a015079a9f810eb4a0044653778c2c5cf66b087f63bf` |
| [DemandRelativeElimination](../../fm/lean/Aleph/Core/1.6.DemandRelativeElimination.lean) | `0ea6a075d76c8b02d194c060e52766ff970d53d3473a3c0c00c56ea64471937f` |

### Limits

- Literature was read selectively from the existing bundle: Aksenov et al., Maruyama–Seya, prospective compression, Antić, Giacobazzi et al., Nixon, Abramsky–Brandenburger and the Morita papers. Angluin 1987 and Barzdin's bound are cited from the literature and are not in the bundle. No new survey was made.
- The verdicts in paper §5 labelled ESTABLISHED rest on published results that were not re-proved here.
- The DAG is untouched. The PostgreSQL load of the papers is handled separately.


## First working draft

*Historical. The commands and hashes in this section describe the first-draft Lean file, which had no imports.*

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


## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): appended W/A/U, future-faithfulness E/R consequences, and the AP-01/AP-02 vs Two Rules naming fence to `paper.md`; TRC rows to `paper_claim_ledger.md`. No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): E/R attribution corrected — E countermodel is owned by `FutureFaithfulCompression` (`enablement_not_faithful`), R countermodel is the three-state `label_preserving_not_result_preserving`; TRC-P02 owner cell corrected. Repeated TRC header block compressed to a pointer to ANA-000-ALEPH.
