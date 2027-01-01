# 003: Backlog at sprint level

**AuthorityEffect:** None. These are planning packages. Detailed Muse work packages are the output of Sprint 4.

**Rules for every sprint:** one coordinator, at most two cheap bounded helpers if needed and authorized; deterministic scripts before model calls; targeted search, no full model reads; no paid fallback, no heavy builds, no external imports, no renames under `dag/v2`, no deletions, no git worktrees; one small PR per authorized sprint, commit/push and stop for human review. Record the base revision, changed files, commands/results, unresolved blockers and next-sprint decision. If the time/token budget runs out, return partial measured coverage and stop. No autonomous progression across sprints.

## S1. Ground truth

- **Objective:** measure integrity, evidence links, representations and custody at one commit.
- **Reuse:** `001_dag_audit.py`, `locator_binding` in the PostgreSQL projection, `dag/v2/schemas`, `dag/lean4_fm_placement.tsv`, F1 to F4 of the normal-forms follow-up plan, Rust in `src/` and the recovery copy in `omega_engine/crates_rs`.
- **Steps:**
  1. Pin one committed snapshot (full SHA); run the revised audit and reconcile differences with the historical census. Check schema/manifest/parity, links in both directions, graph cycles, term supply/routes, and derive the open-ancestor candidate set. Record validator availability and exact proposed repair; do not restore/build it in S1. A blocked or skipped check is a finding, not a pass.
  2. Enumerate every locator instance by node ID and locator index/type (not just distinct paths). Record source/receipt bindings and expected vs observed hashes on committed Git bytes. Classify each as matching, stale, missing, external/unverified or uncheckable, with reasons; reconcile totals and do not silently discard null/unknown types. Record path relocation candidates separately with exact-byte matches versus basename-only suggestions, ambiguous matches, known line-ending/content deltas, or history evidence of deletion. Missing is not deleted; equal bytes do not automatically authorize changing a pinned receipt.
  3. Use existing relocation and layout maps, `src/`, `omega_engine/crates_rs` and targeted history for Rust and Lean. Separate project from imported Lean. Inventory existing claim ledgers, derivation dossiers, statement/term bindings, provenance, dissent, premise groups, taxonomy/spine, paper builders, Aleph IR and Woland retrieval capabilities. Locate actual paths and ID examples; record uncertain or blocked items without copying code or rerunning derivations.
- **Done when:** one schema-described machine-readable census reconciles all locator instances and check outcomes at the pinned revision (or marks measured partial coverage and remains incomplete), records exact reproducible commands, candidate recovery map and unresolved IDs; a concise Plan v1 prioritizes repair work, costs, risks, alternatives, and asks the person to choose the stale-evidence policy. Deliver to the next reviewer/Muse; do not implement it.

## S2. Meaning

- **Objective:** a contract for research objects, link kinds and presentation status.
- **Reuse:** current schema (`holds_on`, `defines_terms`, `supplies_terms`, `premise_group_ids`, `claim_role`, `discrepancy_record`, `related_results`, receipt and edge terms docs), taxonomy, spine, derivation dossiers and the eight examples in `002`.
- **Done when:** all eight references use real IDs or explicit missing records; each proposed field/relation names the failing use case and why an existing field, relation or computed view cannot serve it. Include negative controls for different terms, alternative vs joint premises, stale/unverified receipts, conflicting claims, and nonmathematical N/A. Show expected L1→L2/Bell retrieval and conditional route output; no assertion of physical derivation.

## S3. Projection

- **Objective:** say what is needed to generate one paper, and where it is stored and searched.
- **Reuse:** `codex_papers` builder, claim ledgers, `atlas/000-ATLAS-DAG` reader, existing PostgreSQL projection.
- **Done when:** each section of the pilot paper is traced to revision-bound claim/source spans or listed as missing; framing and ordering are distinct from proof edges. Specify deterministic projection, version and unresolved-item reporting; no generated claims or loss of dissent. Map website views (spine, atlas, frontier, explorer, papers) to query contracts; demonstrate a paper-to-node and node-to-paper lookup design and reproducible index rebuild, including a stale-revision negative control.

## S4. Packaging

- **Objective:** ordered work packages Muse can run one at a time.
- **Each package states:** objective, pinned base and preconditions, reuse, allowlisted files, dependencies, non-goals, minimal changes, exact acceptance commands with expected outcomes and negative controls, data/receipt preservation, rollback, resource budget, done condition and commit/push handoff. No package can change graph authority by relocation alone.
- **Done when:** the first package is executable without reading the rest of the repository, has a narrowly scoped fixture/pilot and stops on failure; later packages depend on accepted receipts from earlier ones. Muse does only the next authorized package. Do not open a mega-PR or re-import the old engines.
