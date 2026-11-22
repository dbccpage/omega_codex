# LGGR C19/C20: transport and lost repair information

The generic retraction result is an application of existing **DER-38**. The
chord-drop obstruction and its exact/nonexact collision reuse **DER-208**.
The generic collision-blocks-left-inverse lemma is reused from the unchanged
published-source Lean module. There are no new DAG nodes or edges.

Source: LGGR `ddaf6a6c0fda30783b1f1fec1a8f4bc32819254c`.
The [source claims](source_claims.json) and [custody manifest](source_custody.json)
retain the precise obligations and byte hashes. Source Lean modules already
preserved by the collision recovery package are reused in place. Published
papers and every LGGR file remain untouched. The original Rust matrix and
transport modules and both JSON fixtures are preserved byte for byte here.

## Exact theorem correspondence

| Source obligation | Recovery declaration | Dependency |
| --- | --- | --- |
| C19: target repair pulls back; source nonrepairability rules out a target repair | `recover_retraction` | DER-38 `retraction_reflects_repair` |
| C20: generic collision prevents a left inverse; chord drop has none | `recover_noninjective` | unchanged source generic proof; DER-208 `chord_drop_no_left_inverse` |
| C20 streaming theorem: concrete lost obstruction and generic repair reflection | `recover_streaming` | source fixture definitions; recovered DER-38 application |
| C20: `(1,1,2)` is exact, `(1,1,1)` is not, and both project to the same exact chain | `recover_exactness_collision` | DER-208 `chord_drop_masks` |
| Boundary: a noninjective map can still reflect exactness | `noninjective_can_reflect` | generic collision lemma; identity coboundaries |

The first three rows reproduce **all conjuncts** of the three cited source
theorems, using their actual definitions and arbitrary `Type` carriers.
DER-38 writes repair as `exists r, y = add x (d r)`. Instantiating `add` with
right projection makes this exactly image membership, as in LGGR, without
adding an additive-group assumption. The backward square and degree-1 left
inverse are both required. Nonrepairability is the contrapositive of reflection.

The last row prevents an overreading of C20's title. Noninjectivity excludes a
left inverse; it does **not** alone imply failure to reflect exactness. For
identity coboundaries all cochains are exact, so even the constant map from
`Bool` to `Unit` reflects exactness. The actual chord-drop pair supplies the
stronger failure claimed for that example.

Actual axiom reports: `recover_retraction` and `recover_streaming` are axiom-free;
`recover_noninjective` and `noninjective_can_reflect` use `propext`;
`recover_exactness_collision` uses `propext, Quot.sound`. No `sorryAx`,
`Classical.choice`, new axioms, or string-only proof claims are admitted.

## Rust and native Lean checks

The [Rust check](../../../../code/rust/checks/checks_g05/tests/test_lggr_transport_recovery.rs)
composes existing `wdp::linalg::matmul` and `rank`, and existing DER-208
`tri_exact`/`chord_drop`. It compiles the unchanged source runtime as an
independent comparison. No new solver or production kernel is introduced.

- 1,458 scalar integer transport outcomes and 125 triangle cases are compared
  with actual native Lean execution (1,583 oracle rows).
- 1,458 rational scalar outcomes, eight rational conjugations, 1,560 rational
  rectangular rank cases, and seven pulled-back repair witnesses are checked.
- The faithful JSON gives a retraction. The lossy JSON is a **zero projection**
  with a commuting square and no left inverse. It is different from the
  separately checked two-row chord-drop projection.
- Four individual matrix-law failures and 24 malformed/dimension-mismatched
  inputs are refused. Shape checks precede every canonical matrix call.
- Three changed Lean proofs fail, and Lean rejects a corrupted Rust verdict
  that claims reflection from forward commutation alone.

Rust's `RetractionVerified` contract is stronger than the generic Lean theorem:
it checks forward commutation, backward commutation, and left inverses in both
degrees. Forward commutation alone returns `CommutingTransportVerified`, even
when a fixture requests reflection; it is never promoted to a retraction.

This is a finite replay, not a Lean correctness proof of Rust for all rational
matrices. The rank criterion is an executable exact-rational check, not a newly
formalized rank theorem. Integer triangle kernels are used only on the safe
`[-2,2]` box. JSON admission in this harness is intentionally limited to the
integer fixtures; the full LGGR parser, CLI and library interfaces remain a
separate migration obligation. No authority or physical conclusion follows.

## Replay and custody

With pinned Lean 4.33 on PATH:

```powershell
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_lggr_transport_recovery -- --nocapture --test-threads=1
```

The harness builds the scoped canonical Lean dependencies, compiles both
unchanged source modules and the recovery module into a fresh scratch directory,
prints actual types and axiom dependencies, and executes `../../../../lean4/DerivationSources/06_wdp/lggr_transport_recovery/Oracle.lean`.
It verifies all 24 [bound inputs](inputs.json) before testing. The native receipt
binds the test source, which pins the input manifest by SHA-256. Historical
receipts are unchanged. [Execution and review evidence](execution/summary.json)
separates native replay, repository integration checks and their limits.

C15-C18 weighted cycle, cohomology and forest correspondence remain open. Their
scope cannot be discharged merely by a similarly named DAG node. C12/C13's full
history audit and policy-digest interface also remain open. No LGGR retirement
is authorized by this package.
