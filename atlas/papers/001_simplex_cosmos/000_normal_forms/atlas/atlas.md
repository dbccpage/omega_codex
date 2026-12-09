# Simplex Normal Forms Atlas

Reader entry for the corpus and for the first checked slice. The ten papers in [`education/`](../education/00-reading-note.md) stay the reading notes. This page says which claims are proved, which are tested, and which remain the contract's own open obligations.

**AuthorityEffect: None.** `certified_implies_authorized: false`.

## How a row is judged

Four fields stay separate.

| Field | Where it lives |
| --- | --- |
| Contract declared status | `contract.declared_status` on an obligation node. For `nf.change.bqnf` that status is `theorem_shaped`, and `verification_status` is `absent`. |
| Lean proof status | `lean_proof_status`. `elaborated` means `lake build` of `lean4/` succeeded and the cited theorem is in the sources. |
| Proof-to-claim correspondence | `claim_correspondence`. `AUTHOR_MATCHED` means this pass wrote the statement against the theorem. It is not an independent review. |
| Replay result | The receipt named by `replay_receipt`. A pass for the vendored Lean file is not a pass for the 249-case fixture. |

An archive citation may support provenance. It is not a `depends_on` edge. A contract may map to several claims. Mapping does not discharge the obligation. The machine checks are `cargo test --test dag` in `code/rust`: unique ids, resolved dependencies, acyclicity, ledger agreement, and a cited theorem or test together with its receipt.

## Layout

| Path | Role |
| --- | --- |
| [`atlas/atlas.md`](atlas.md) | This entry. |
| [`atlas/atlas_claim_ledger.md`](atlas_claim_ledger.md) | One row per claim or obligation. |
| [`atlas/atlas_change_log.md`](atlas_change_log.md) | Dated shifts in scope, evidence, or status. |
| [`education/`](../education/00-reading-note.md) | The ten reading papers. |
| [`education/09-contract-register.md`](../education/09-contract-register.md) | Register of the 112 contract ids. |
| [`normal_forms/`](../normal_forms/README.md) | YAML contracts. The BQNF file is [`normal_forms/nf.change.bqnf.yaml`](../normal_forms/nf.change.bqnf.yaml). |
| [`dag/derivation_dag.json`](../dag/derivation_dag.json) | BQNF slice, edges, and the list of corpus files. |
| [`dag/derivations/corpus/`](../dag/derivations/corpus/01-classical/nodes.json) | Corpus obligations and prose records. The checker composes these files with the index. |
| [`dag/derivations/bqnf/`](../dag/derivations/bqnf/obligation_map.json) | Obligation map, fixtures, counterexamples, Lean signatures, and receipts. |
| [`lean4/`](../lean4/SimplexNf.lean) | Pinned Lake package, Lean 4.35.0. |
| [`code/rust/`](../code/rust/src/lib.rs) | Exact integer checker. |
| [`code/python/replay_bqnf.py`](../code/python/replay_bqnf.py) | Replay adapter for the existing simulator. |

## Five regimes

The regimes are the ones named in [`wiki/Home.md`](../wiki/Home.md). `identity.family` is a contract field and is not the same partition. Short names collide, so the id is the key. Both `nf.physics.lorentzian_cdt` and `nf.relativistic.lightcone` use the short name `LCNF`.

### 1. Data at rest

Classical relational forms. Eleven contracts set `qualifies_as_true_normal_form`. The reading is [paper 02](../education/02-classical-relational-normal-forms.md). The register is [paper 09](../education/09-contract-register.md). This slice does not add a classical proof.

### 2. Data in motion

Boundary-Quotient Normal Form, `nf.change.bqnf`. The quotient story and the studio bound are [paper 03](../education/03-change-boundary-quotient-and-evidence.md). The contract lives at `normal_forms/nf.change.bqnf.yaml` and declares:

- `bqnf.boundary_exactness` (section 6.1), tracked as [`bqnf.obligation.boundary_exactness`](atlas_claim_ledger.md), status `OPEN`
- `bqnf.boundary_repair_soundness` (section 6.2), tracked as [`bqnf.obligation.boundary_repair_soundness`](atlas_claim_ledger.md), status `OPEN`

The developer skill's phrase "BigQuery Normal Form" is [`src.disagreement.bigquery_wording`](atlas_claim_ledger.md). It is not this contract.

The checked slice under this regime is the residual, the circulation obstruction, declared-face nilpotence, the separate grouped integer SUM, the Rust checker, and the Python simulator replay. Those rows do not close the two obligations.

### 3. Data in representation

CODA-MUR, representation, transport, and compilation. The reading is [paper 05](../education/05-representation-compilation-and-derivation.md). No representation transport theorem is in this DAG.

### 4. Data under observation

Epistemic, authority, and evidence contracts, including the refusal and loss-ledger layer that paper 03 keeps apart from the quotient. The reading is [paper 04](../education/04-observation-authority-and-refusal.md). Certification still does not authorize.

### 5. Simplicial, cochain, and physical substrate

Topology, physics, runtime, and derivation contracts. The reading is [paper 06](../education/06-simplicial-physical-and-motion-contracts.md). The vendored Lean file covers witnessed difference, `d₁d₀ = 0`, repair laws, circulation, a scalar-mean example, SUM/COUNT examples, and route examples. Each group is its own claim. Build and axiom results are the receipt [`lean_build.json`](../dag/derivations/bqnf/receipts/lean_build.json), which replays the vendored bytes. The file header still says elaboration was not observed in the original edit.

## First BQNF slice

Lean, in `Atlas.Bqnf`:

- `residual_zero_of_exact`: ω = d₀α leaves residual zero on every edge.
- `circulation_of_coboundary` and `nonzero_circulation_rules_out_potential`: a 3-cycle with nonzero circulation admits no such potential.
- `d1_d0_of_declared_face`: where the face edges chain, d₁d₀ = 0.
- `insert_agrees_with_recomputed_group_sum`: appending one integer row agrees with recomputing that group's SUM. Its assumptions are the list recursor. It does not depend on d₁d₀.

Rust returns a potential that `verify_potential` checks edge by edge, or a cycle whose signed sum is nonzero. Each step identifies an edge and its traversal direction, so parallel edges and loops can carry distinct evidence. The shared fixtures are a zero defect, a nonzero exact defect, an unfilled cycle with weights 1, 1, 1, a filled triangle with weights 1, 0, 0, and a disconnected exact graph. Each component's representative potential is pinned at 0 on its root; the disconnected test checks that the second component still accepts one added constant.

Python calls `web.app.simulate_bqnf_stream` with `use_cochain=False` and compares `total_sales` and `sale_count` with an independent recomputation. A delete with a missing or unmatched before-image does not change that state. Those tests are [`bqnf.simulator_replay`](atlas_claim_ledger.md). They are not the cochain receipt.

## Evidence that stays unreplayed

[`evidence.frozen_python_rust_v1`](atlas_claim_ledger.md) is the anomalon fixture `python_normal_forms_v1.json` at commit `703dd6de38ecd1b244f19811f2957f781538e687`. SHA-256 `18167a50d5cdea8cd24c0c7c09c88e4e6e7865baec2ff241d1b02592aed7ebfc`, 191004 bytes, freeze id `python-pfp-normal-forms-and-finite-dpo-v1`. The 249 cases are 177 relational, 8 relational_raw, 26 dpo, 16 bqnf, 12 micnf, and 10 tsnf. The fixture's `source_commit` prefix `eb5b7d675` resolves to `eb5b7d675e20b23a0af0f374d9f37e7f92078e75`. Tests `every_captured_case_matches` and `empty_payloads_are_refused_not_dropped` were not run for this record.

Pins for the other external files used by the archive are in the [reading note](../education/00-reading-note.md).

## Corpus obligations and recorded evidence

The checked fragment remains the BQNF slice above. Declared obligations and prose records live in [`dag/derivations/corpus/`](../dag/derivations/corpus/01-classical/nodes.json). `code/rust/tests/dag.rs` composes those files with the index. Papers 02 through 08 carry the addenda. Corpus nodes omit an empty `depends_on` list. The two edges already in the index are unchanged.

Sixty `proof_obligations` entries are [`OPEN`](atlas_claim_ledger.md). The contract's own `verification_status` stays on the node. An `executable` label leaves the atlas row open. Contracts whose `proof_obligations` list is empty or absent have no invented row. `bqnf.boundary_exactness` and `bqnf.boundary_repair_soundness` were already `bqnf.obligation.boundary_exactness` and `bqnf.obligation.boundary_repair_soundness`.

Forty-two prose records are `PROSE_ONLY`. They pin wording, the 2026-11-02 status counts, deployment receipts, studio routes, and the overnight log. This pass did not replay those runs. `src.docs.deploy_https_2026_11_02` is the public HTTP receipt. `src.overnight.log_claims` is GitHub Actions run `42168133446` as `overnight/LOG.md` states it. `src.observation.certified_does_not_authorize` is the hygiene wall.

`wiki/Home.md` regime 5 links `nf.physics.schlafli_regge`, `nf.physics.wdw`, and `nf.physics.page_wootters`. The contract files are `nf.physics.schlafli_nf`, `nf.physics.wdwnf`, and `nf.physics.pwnf`. That mismatch is `src.wiki.home_name_mismatches`. The same Home directory labels the eleven true normal forms as Extended Form. `src.wiki.project_status_agrees_or_not` records that `wiki/Project-Status.md` and `docs/PROJECT_STATUS.md` agree on 24 active, 87 draft, 1 deprecated, and on 35 executable, 75 absent, 2 missing.
