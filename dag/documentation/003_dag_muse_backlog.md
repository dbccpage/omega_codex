# 003: Backlog at sprint level

**AuthorityEffect:** None. These are planning packages. Detailed Muse work packages are the output of Sprint 4.

**Rules for every sprint:** at most two agents; cheap models; scripts before model calls; targeted search, no full reads; no renames under `dag/v2`; no deletions; no git worktrees; one pull request; stop for human review.

## S1. Ground truth

- **Objective:** measure integrity, evidence links, representations and custody at one commit.
- **Reuse:** `001_dag_audit.py`, `locator_binding` in the PostgreSQL projection, `dag/v2/schemas`, `dag/lean4_fm_placement.tsv`, F1 to F4 of the normal-forms follow-up plan, Rust in `src/` and the recovery copy in `omega_engine/crates_rs`.
- **Steps:** classify each missing or stale link (moved, edited, line endings, deleted); list bound paths; match the Rust check paths against `src/`, `omega_engine/crates_rs` and git history; find or restore a runnable validator (plan only); separate imported Lean from project Lean; list existing prose, equation, claim and dissent records; locate existing Aleph IR and Woland parts that already do any of this.
- **Done when:** a machine-readable receipt accounts for every link class, and Plan v1 puts the stale-evidence choice to the person.

## S2. Meaning

- **Objective:** a contract for research objects, link kinds and presentation status.
- **Reuse:** current node and edge schema, `claim_role`, `dag/taxonomy`, the eight reference objects in `002`.
- **Done when:** all eight are written out under the contract on paper, and every new field names the gap it closes.

## S3. Projection

- **Objective:** say what is needed to generate one paper, and where it is stored and searched.
- **Reuse:** `codex_papers` builder, claim ledgers, `atlas/000-ATLAS-DAG` reader, existing PostgreSQL projection.
- **Done when:** each section of the pilot paper is traced to stored pieces or listed as missing, and the website views (spine, atlas, frontier, explorer, papers) are mapped to queries.

## S4. Packaging

- **Objective:** ordered work packages Muse can run one at a time.
- **Each package states:** objective, reuse, files, dependencies, non-goals, changes, acceptance tests, verification, rollback, done condition.
- **Done when:** the first package can be run without reading the rest of the repository.
