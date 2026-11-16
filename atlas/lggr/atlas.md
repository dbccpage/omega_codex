# LGGR Atlas

## Volume I checkpoint after P3 — 2026-11-15

[Verified migration checkpoint](../dag/derivations/11_archive_papers/volume_i/milestone_after_p3.md): 27 completed scoped imports, 6 partial or empirical assessments, and 29 initial mappings among 62 Volume I records. Across all 19 papers, 458 of 491 records have no dedicated claim-level closure. Omega main was checked at `cf7518990996e22d556997f8f269307085471e4f`; P3 and its prerequisites are merged. F3 uses DER-9132, while DER-9127 belongs to F2.

The raw 662-node LGGR DAG retains its original proof/source status categories. Current migration results are separate, source-bound checkpoints. All 941 published archive files are preserved. Seven Volume I edition differences and active consumers prevent deletion; no file is cleared for removal. Earlier dated rows and receipts below remain historical.

**AuthorityEffect: None.**

The atlas is the single index of what this repository claims, how each claim is derived, and how strongly
it is checked. It follows the `atlas/`, `dag/`, `lean4/` and `code/rust/` layout used in the Omega Codex
repository.

## Layout

| Path | Role |
|---|---|
| [`atlas/atlas.md`](atlas.md) | This index. |
| [`atlas/atlas_claim_ledger.md`](atlas_claim_ledger.md) | Human-readable claim ledger: one row per claim, with status and evidence. |
| [`atlas/atlas_change_log.md`](atlas_change_log.md) | Dated record of structural and ledger changes. |
| [`dag/derivations/11_archive_papers/README.md`](../dag/derivations/11_archive_papers/README.md) | Review of all 19 archived papers: source claims, proposed owners and pinned Omega comparisons. |
| [`atlas/archive/papers/`](archive/papers/README.md) | The 19 research packages (LGGR I–VIII plus papers 003, 004, 009, 013, 018, 019 and 026–030), moved from `papers/`. Read-only, byte-locked source material. Its README is a preserved original that lists only Volumes I–VII; the [archive review](../dag/derivations/11_archive_papers/README.md) is the complete index. |
| [`dag/derivations/11_archive_papers/reproduce.md`](../dag/derivations/11_archive_papers/reproduce.md) | Current commands for archived papers whose READMEs still name the old `papers/` path. |
| [`atlas/archive/source/`](archive/source/) | The originally supplied report, moved from `source/`. |
| [`dag/derivation_dag.json`](../dag/derivation_dag.json) | Machine-readable derivation DAG: the same claims as the ledger, with dependency edges. |
| [`lean4/`](../lean4/README.md) | Lean 4 proofs (existing package, unchanged). |
| [`code/rust/`](../code/rust/README.md) | Rust derivation kernels and tests. The derivation path depends only on Rust and Lean. |
| [`atlas/retired_code/`](retired_code/README.md) | Retired Python (swarm runtime, `audit_rnd2.py`) and the old Volume VIII plan, kept for custody pending relocation to Omega Engine. Not part of the derivation path. |
| `workflows/` (removed) | Moved out of this repository in `d3bc814`. Empirical claims cite the [last revision holding it](https://github.com/dbccpage/local_green_global_red_lggr/tree/8d74ff24f528d904be794e151e81fda2c97c687e/workflows). |

## Claim statuses

Every claim carries exactly one status. A status is only raised when the stronger evidence exists and has
been replayed.

| Status | Meaning |
|---|---|
| `PROVED_LEAN` | A named Lean 4 theorem states the claim and the package builds with zero `sorry`. |
| `TESTED_RUST` | Checked by a Rust test on the stated finite instance; no general proof in this repository. |
| `EMPIRICAL` | Measured in a recorded workflow run, with the interval or count reported; not a theorem. |
| `PROSE_ONLY` | Stated in documentation only; no Lean theorem or Rust test yet. |
| `OPEN` | Stated as a goal or conjecture; neither proved nor tested. |
| `ARCHIVED_UNREPLAYED` | A preserved source assertion, definition or obligation. Original evidence/status columns are retained; no fresh proof or replay is asserted. |

`PROVED_LEAN` records proof existence. Whether the theorem says exactly what the ledger row says is tracked
separately as `claim_correspondence` in the DAG (`AUTHOR_MATCHED`, `DOCSTRING_ONLY`, `REVIEWED`).
Each cited theorem's statement is pinned in `dag/derivations/10_lean_inventory/lean_signatures.json`; CI fails if a statement
changes, so the correspondence must be re-reviewed before the pin is updated.

## Phases

1. **Done (this pass):** consolidate folders; first-pass claims from the layer fixtures under `dag/derivations/`, the retired cookbooks (now Rust fixtures), `code/`,
   `lean4/` and the moved `workflows/` tree, recorded in both the ledger and the DAG.
2. **Source census recorded:** all 285 numbered rows from the 15 current paper ledgers, plus named and
   supplemental manuscript assertions, definitions and obligations across all 19 papers. The 491 source
   records include overlapping passages and compound claims; semantic atomization is not certified.
   See the [paper-by-paper review](../dag/derivations/11_archive_papers/README.md) for candidate Omega owners and remaining gaps.
3. **Next:** establish exact claim-to-theorem correspondence one paper at a time; reuse existing Lean
   where its type and assumptions match, and supply Rust counterparts for missing checks. Candidate
   relationships are not proof dependencies. Preserve every published source package throughout.

The former root Python application (`lggr/`) is retired; [selected mathematics and historical source custody](../dag/derivations/12_python_retirement/README.md) are recorded alongside the derivations. The teaching and guard applications were retired; their finite mathematical cases are [linked to existing claims](../dag/derivations/07_host_and_evidence/component_retirement.md) in Rust.

Volume I now has a [claim-by-claim replay and correspondence](../dag/derivations/11_archive_papers/volume_i/README.md). Any later removal must satisfy the [lossless migration contract](../dag/derivations/11_archive_papers/migration_contract.md) and the explicit destination evidence gates.

The dated Volume I import and remote-verification records (B2 onward) are in the [change log](atlas_change_log.md#volume-i-migration-records).
