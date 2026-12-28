# AutoP S1: the hidden-chord profile

S1 implements a finite source language for one witnessed repair task. A public
case and a relation of priced observation offers compile to a private `Program`,
which requests one separating read and returns a checked minimum edit plan.
This is the agreed `omega.c5.v1` profile, not the full language in the product
proposal. See the [implementation report](../../../dag/derivations/integration/omega_products_2026-11-13/s1/REPORT.md).

The shared [contract](contract.json) fixes the F₂ carrier, edge and bit orders,
instrument formulas, tie rules, budget convention, and supported domain. The
contract is suitable as the semantic target for a later physical backend;
there is no hardware driver in S1.

Run these commands from the repository root:

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 --bin autop-s1 -- run code/rust/src/autop/autop_s1/examples/hidden_chord.atp --chord 0 --request 1
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 --bin autop-s1 -- run code/rust/src/autop/autop_s1/examples/hidden_chord.atp --chord 1 --request 2
```

The `--chord` argument configures the **fixture observation service**. The
compiler and public source do not take the hidden value. The two invocations
choose `left_face` at price 1, then respectively propose `e32` and `e01`, each
with edit cost 1. `outer_parity`, although free, cannot distinguish the cases.

`run` writes a JSON record to stdout and timing information to stderr.
`--out NEW_FILE` creates a new file and refuses to overwrite an existing one.
Source loading is bounded to 16 KiB and receipt loading to 32 KiB. The library
expects callers to impose their own serialized-input size bounds.

```powershell
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 --bin autop-s1 -- run code/rust/src/autop/autop_s1/examples/hidden_chord.atp --chord 0 --request 1 --out .lake/my-s1-record.json
cargo run --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 --bin autop-s1 -- replay-fixture code/rust/src/autop/autop_s1/examples/hidden_chord.atp .lake/my-s1-record.json --chord 0 --request 1
```

`replay-fixture` creates a new observation service from the supplied simulated
state and reissues the record's request before checking it. It establishes
consistency with that fixture. It **does not authenticate a historical read**.
Using the other chord, another request ID, or changed source must fail. A
process-local ledger supports live origin checking; it is not persistent
authentication across processes or protection against hostile native code.

**Grammar and values**

The fields occur in this exact order, one declaration per line. Blank lines and
`#` line comments are allowed. Braces delimit the finite offers relation; each
brace has the position shown in the example.

```text
profile omega.c5.v1
case hidden_chord_demo
version 1
outer 0 0 0 1
editable e01 e32
relation offers {
  chord 3
  left_face 1
  right_face 2
  outer_parity 0
}
budget 2
resolve cheapest
```

- `case` is an ASCII letter followed by letters, digits, or `_`, at most 64
  characters. All source is ASCII, at most 64 lines.
- `version`, prices, and budget are unsigned decimal `u64` values. Zero is
  supported; fractions, signs, overflow, and duplicate instruments are errors.
- `outer` gives the four public bits in order `01,13,32,20`. The fifth edge is
  `03`; it is private to the observation service. An `editable` declaration may
  contain any subset of the five edges, including the empty subset.
- There are zero to four offers. Unsupported names, fields, syntax, extra
  trailing declarations, and duplicate editable edges are rejected.
- The selected offer minimizes `(price, instrument order)` among separating
  instruments. Order is `chord`, `left_face`, `right_face`, `outer_parity`;
  row order in the source does not break ties. `outer_parity` never separates.

This offers relation is a finite set of uniquely named rows. S1 has no general
SQL queries, functions, methods, mutable entities, recursion, or external I/O
syntax. Those remain later language work.

**Meaning of the result**

The state word is `(e01,e13,e32,e20,e03)`, least-significant bit first.
The two defects are `e01 XOR e13 XOR e03` and `e32 XOR e20 XOR e03`.
A permitted edit flips a subset of `editable`. Its cost is the number of
flipped edges; it repairs the word when both defects vanish. The returned
certificate includes the edit mask, its minimum cost, and a four-bit vertex
labeling whose endpoint differences equal all five repaired edge values.

The planner enumerates candidate edits using face parity. The verifier does
not call that planner: it enumerates the 16 vertex labelings, constructs their
required edits, checks permissions, and finds the least `(cost, edit mask)`.
It separately validates the certificate against every edge. Both global
choices of vertex-label gauge are admissible.

The runtime first checks both hypothetical hidden completions from public
data. Its domain requires both to admit repair. It then selects and requests
one separating observation, decodes the actual completion, plans the edit,
and reserves its edit cost if the budget permits. It never applies an edit.

| Outcome | Meaning | CLI exit |
|---|---|---:|
| `Checked` | Minimum permitted plan with admitted reading and valid certificate | 0 |
| `Refused` | Observation context, origin, availability, or freshness failed | 2 |
| `Stopped` | Read budget, edit budget, or total `u64` price overflow | 3 |
| `Unresolved` | A hypothetical completion is unrepairable, or no separating offer exists | 4 |
| Input/checker error | Source, options, wire format, or verification rejected | 1 |

For `UnrepairableCompletions`, bit 0 denotes hypothetical chord 0 and bit 1
hypothetical chord 1. This is a public model result, not a disclosure of the
actual hidden value. A case with only one feasible completion is outside this
profile even when that happens to be the actual completion.

`work` counts parity-planner loop candidates (64 for preflight, 96 after a
valid read), accepted reads, read price spent, and edit price reserved.
Read and edit prices share one explicitly supplied abstract unit. Neither is
elapsed time, energy, or measured hardware cost. A refused response has no
admitted reading or admitted read charge in this model; the transport may
have incurred external work that S1 does not measure. Timing printed to stderr
covers execution/fixture loading and verification separately; it is diagnostic
wall-clock data and is not part of the checked record or a performance claim.

`verify` distinguishes `AnswerChecked`, `ResidualChecked`, and
`NoAcceptedEvidence`. A well-formed stop or refusal is not a successful repair.
Refusal labels do not prove external transport history. A read may already have
been charged before an edit-budget stop; no edit cost is reserved on that path.

Each record binds the contract digest, exact source-byte digest, case, version,
and request ID. The contract digest normalizes CRLF to LF; the source digest
does not. The payload digest covers its typed JSON serialization. Digests give
integrity and binding, **not signatures**: anyone can recompute them, so the
verifier also checks semantics and the observation service's issue ledger.
That service is trusted to provide truthful, deterministic, immutable reads.
Rechecking a record is idempotent; asking the same service to issue another
read with the same request ID is refused. There is no exactly-once edit commit.

**Checks and formal boundary**

```powershell
lake build
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_autop_s1 -- --include-ignored --nocapture
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_editable_chord_square -- --include-ignored --nocapture
```

The required `autop_s1` gate runs the suite with `--include-ignored`. Its Lean
comparison first builds the scoped `AutoPHiddenChordCensus` target, then runs
`fm/lean/ProofChecks/AutoP/AutoPHiddenChordCensus.lean` with the pinned toolchain. It is ignored in a
plain Rust-only run. The census is also a default `lake build` target. A circuit
test reproduces all 512 digital netlist cases and checks the recorded artifact
hashes; it performs no hardware measurement. The adapter reports existing Lean definitions on the finite
carrier and adds no theorem. Formal sources are DER-342, DER-338, and DER-339;
finite agreement is not a proof of parser/compiler correctness. General
preservation proofs, physical witnessing, and swarm performance are outside S1.
