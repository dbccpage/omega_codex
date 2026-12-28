# ANA-666 consolidation ledger

> **2026-12-27 (ANA-004 final consolidation):** the retained
> downstream tree of `atlas/ANA-004-WDP/` as it stood on `main` after
> Jeremy's `consol-atlas-10` flattening (116 files) plus the standalone
> WD2 package moved in by Phase 1, PR #1749 (11 files + 1 new README)
> — 128 files in total — was moved byte-identical into
> `archive_historical/ANA-004-WDP/` in this atlas entry, and
> `atlas/ANA-004-WDP/` was retired as a folder. See
> [migration_ledger.md](migration_ledger.md) §5 and
> [docs/ana004_wdp_consolidation_2026_12_27.md](docs/ana004_wdp_consolidation_2026_12_27.md).


> **2026-12-27 update:** `atlas/ANA-000-ALEPH/lean4/` and `atlas/ANA-000-ALEPH/code/` were consolidated into `fm/lean/Aleph/Core/`, `src/aleph/`, `src/alephir/`, and `src/normal_forms/src/cochain/hodge_zfnf.rs` and retired from disk (see [migration_ledger.md](migration_ledger.md), [paper_rust_reference_map.yaml](paper_rust_reference_map.yaml), and [paper_lean_reference_map.yaml](paper_lean_reference_map.yaml)). Historical pre-consolidation counts below remain pinned to base `cde7b1a7` (`lean4/One` historical path, retired 2026-12-27).

> **2026-12-25 update:** The foundational consolidation across `atlas/ANA-000-ALEPH`, `experiments/006_below_above_outside_lean`, `atlas/ANA-004-WDP`, and `fm/lean/` is recorded in [migration_ledger.md](migration_ledger.md), [foundational_dag.md](foundational_dag.md), [operads_and_antibodies.md](operads_and_antibodies.md), and `paper_claim_ledger.md` Part XII (verified on `leanprover/lean4:v4.35.0`). Historical pre-consolidation counts below remain pinned to their original base `cde7b1a7`.

AuthorityEffect: None. Base: main `cde7b1a7a2d2a323ce7885288ad163cc3b827cd7`.
Relationship and verification status are separate columns throughout: a
MERGED relationship with verification `name-level` is a lead, not a proof.

## What this pass is and is not

The seventeen historical sources (37,074 lines) were fetched blob-verified
and read with the coverage fences stated per file below. 243 grouped claim
rows were extracted (111 PREGEN/MSS-N, 132 Genesis/Eschaton/primitives) plus
101 MSS-N level rows. This ledger records the disposition of the grouped
mathematics, not of every sentence. **No source file is deleted in this
change.** The deletion manifest at the end is owed to Jeremy's decision:
several files contain unique primary evidence (flagged ★) that is not
recoverable from the Lean estate, so disposition alone does not earn
deletion.

Headline finding, stated plainly: the historical mathematics mostly does
**not** already exist in `lean4/One` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/`). Of 243 grouped rows only 2 are MERGED
(forced separation, replay necessity — both are the kernel obstruction
`AlephCore.Kernel.O`/`Factors`). Historical note at base `cde7b1a7`: the estate was three disconnected components:
the main component `AlephCore.lean` imports, and three `Init`-only islands
(`0.0.MinusOne`, `1.6.DemandRelativeElimination`,
`4.0.ConstructiveSynthesis`) imported by nothing. MinusOne has two island
owners and none in the main component; PreMark has no named declaration
anywhere (it exists twice as `Read`/`Natural`); mirror transport has no
owner at all. Elimination therefore proceeds in two steps this pass can
only start: (1) kill the historical *scaffolding* (level enumeration,
19-category taxonomy, PREGEN/Genesis/Eschaton as systems, duplicate
ledgers) in the paper and in new mathematics; (2) formalize the
demand-relative replacement and the separating counterexamples that keep
the surviving distinctions honest. Porting 85 INDEPENDENT rows is future
work, ledgered OPEN/INDEPENDENT below, not silently dropped.

## Counts (mechanically generated)

| Measure | Before | After |
|---|---:|---:|
| Lean files in `lean4/One` (historical path, retired 2026-12-27; canonical target: `fm/lean/Aleph/Core/`) (+ `AlephCore.lean`) | 17 | 17 |
| Lean lines | 16,458 | 16,586 |
| Definitions (def/structure/inductive/abbrev) | 917 | 923 |
| Theorems | 976 | 985 |
| Independent mathematical admissions added | — | 6 (Kind, Admission, Available, Verdict, tiedCost + separations) |
| Unresolved obligations | — | see OPEN rows |

Build: `lake build` at pinned `leanprover/lean4:v4.33.0`, exit 0, 19 jobs
(before and after; 11 pre-existing linter warnings in
`1.5.FaithfulNormalization`). Axiom audit: the estate's own `#print axioms`
tails (139 principals in `AlephCore.lean`, 50 in `3.1`, 35 in `4.0`, 20 in `2.3`)
report only subsets of {propext, Classical.choice, Quot.sound}; the nine
new theorems in `1.4.Consolidation` were audited individually: seven
axiom-free, `verdict_not_constant` propext only,
`refinement_not_quotient` propext+Quot.sound, no sorryAx. No sorry/admit/new axiom/unsafe/
native_decide introduced. The stale `UNCOMPILED` header in
`1.6.DemandRelativeElimination` was false (it builds) and is corrected.

## §9 answers

**A. Genesis admission vs Lift.** The five kinds do not collapse into
`Aleph.Capacity.LawfulLift`: datum/form/instance add structure (Lift-like),
uniform-rule is a derivability disjunction that never separates alone, and
requirement records a demand without supplying structure
(`One.StructuralAdmission.requirement_not_supply`, proved). Kinds are
retained as data in `One.StructuralAdmission.Kind`; their operational
semantics (erased `admitDatum` increments vs token dedup, form arity ≥ 1,
instance guards) have no Lean owner — INDEPENDENT/OPEN.

**B. MSS-N.** The Level 00–100 enumeration is eliminated as structure.
Replacement: `One.StructuralAdmission.Admission` + `Available`
(presupposition-relative availability), with
`availability_not_total` proving availability is not a total order.
Per-level analysis: independent structure at 00–03, 05–09, 11, 14, 16, 18,
21–31, 34–35, 37, 39, 41–42, 48, 51, 53, 58, 60–61, 69, 79 (38 levels);
composition/example at 37 levels; apparatus-only at 25; 1 redundant
(20 ≡ 13). Every historical level is a declared successor; no lift is
licensed by the catalog's own ascent triad. The 38 independent levels are
candidate admission nodes, not yet formalized — OPEN.

**C. Observation.** Forced separation and replay necessity reduce to
`AlephCore.Kernel.O_blocks_factors`/`Factors` (MERGED). The rest does not:
context fidelity, auditor/provenance separation, and mirror transport have
no owner. Absence-of-witness vs witnessed-negative is now a type
(`One.StructuralAdmission.Verdict`, `absent_ne_negative`); the estate's six
local vocabularies (hit/miss/unconfronted; absent/negative/prohibited/
clash; pending/exhausted/refused; DRE unresolved; refusal profile;
no-O-no-factors) still lack crosswalk theorems — OPEN.

**D. Minimality.** Tied minima survive only as grammar/cost-relative:
`tied_minimum_not_unique` + `minimum_unique_on_singleton_grammar` formalize
the shape. The historical μ₁ tie (infinite arity family) and μ₂ uniqueness
are stated in the sources with declared grammar (`List Item`, 4 item
kinds) and bounds (2,2); bounded counts 3/5 are computed-not-proved and
the paper tag runs ahead of the ledger — OPEN, not promoted. Connection
to demand-relative elimination (1.6 island) holds only where contracts
agree; 1.6 is not imported by the main component.

**E. Lift/Forget.** Refinement ≠ quotient is proved
(`refinement_not_quotient`: constant factors through parity, parity does
not factor through constant). The estate has three non-unified Lift owners
(`Capacity.LawfulLift`, `Dual.Words`, `SymbolGame.PartialSection`) and ≥5
Forget notions with no reconciliation and no LawfulLift composition —
OPEN. Historical normal forms (APNF/IGNF/IRNF/LSNF/EFNF/MTNF) are named
only in the sources, bodies absent; 6-vs-14 count drift flagged — OPEN,
not identified with Aleph normal forms.

**F. MinusOne.** Eliminated by MinusOne: ambient carrier, primitive
equality (LocusEq vs ProfileCollision), irreflexivity-as-axiom
(RolePreserving ⇒ IrreflHit), symmetric apartness, transition primitive,
primitive observation quotient. Not eliminated: Tok/verdict/Glue and the
adm/dem + hit/miss duality themselves, tier contracts, selection policy,
replay/provenance. MinusOne itself has two owners (0.0 vs repaired 4.0;
34 names only in 0.0) needing a merge neither side of which is deletable —
OPEN. Whether MinusOne reduces further (PreMark `Read`/`Natural` beneath
it) is open; PreMark is currently duplicated, unnamed as such.

## Ledger (grouped)

| Source claim | Disposition | Surviving declaration | Preservation argument | Verification |
|---|---|---|---|---|
| Forced separation (PS:273-318) | MERGED | `AlephCore.Kernel.O_blocks_factors` | same contract: collapse + required difference blocks decoder | statement-level |
| Replay necessity (PS:1439-1510) | MERGED | `AlephCore.Kernel.Factors` | π-collapse + σ-difference blocks auditor | statement-level |
| Observational equivalence ≈ₙ (PS:637-680) | GENERALIZED | `AlephCore.Kernel.FiberConstant`, `1.5 Mergeable` | regime-relative kernel | name-level |
| Listed histories recon (LH:247-308) | SPECIALIZED | external `fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary` | five mechanized parts; off-image `none` | supplied |
| Mirror transport contract (ME) | INDEPENDENT | `One.StructuralAdmission.shared_report_not_transport` (separation only) | shared report ⇏ transport, proved; positive law unowned | proved (negative) |
| MSS-N levels 00–100 (LV) | REDUNDANT as enumeration; 38 INDEPENDENT nodes | `One.StructuralAdmission.Admission/Available` | presupposition poset replaces rank | proved (shape) |
| Genesis admission kinds | INDEPENDENT | `One.StructuralAdmission.Kind` (data only) | requirement≠supply proved; semantics unowned | proved (separation) |
| Tied minima μ₁/μ₂ | OPEN | `tied_minimum_not_unique` (shape) | grammar/cost-relative only | proved (shape) |
| 19-category primitive taxonomy | REDUNDANT as taxonomy | earliest sufficient declarations per category | fidelity-refutation fence (2026-10-01) retained | supplied |
| Eschaton DAG/campaign/ledgers | REDUNDANT | existing Lean DAG (import graph) | 233 families/1,066 entries mostly specialization | census |
| Coverage/machine-context JSON | REDUNDANT | this ledger + git history | duplicate claim ledgers | census |
| PREGEN experiment design/teaching | INDEPENDENT (method) | none — not mathematics | ★ pre-registration is primary evidence | supplied |
| Normal-form contracts APNF…MTNF | OPEN | none (bodies absent) | not identified with Aleph NF | absent |
| Genesis ongoing proved census | REFUTED as stated | — | 1,706 bullets/1,655 unique ≠ "1,828 distinct" | recomputed |
| Primitive monograph categories | SPECIALIZED/OPEN | per-category owners vary | see claims extraction | name-level |
| Meta-theory report | REDUNDANT | archive edition (0.891 similarity) | earlier/shorter edition of archive | diffed |
| `genesis.md` / reconstruction | SPECIALIZED | paper Part V | absorbed as account, not system | — |

Disposition totals over 243 grouped rows: INDEPENDENT 85, OPEN 45,
EXAMPLE 28, DERIVED 22, REFUTED 18, SPECIALIZED 15, GENERALIZED 13,
REDUNDANT 14, MERGED 2. (Rows may carry a secondary disposition in the
extraction; totals count primary.)

## Seventeen files accounted for

| File | Lines | Coverage | Unique primary evidence |
|---|---:|---|---|
| docs/pregen/pre_genesis_primary_sources.md | 1650 | full | ★ pre-registration, trial record |
| docs/pregen/pre_genesis_sources_and_listed_history.md | 433 | full | ★ audio condensation sole record; listed-history receipts |
| docs/pregen/pre_genesis_teaching.md | 249 | full | method contracts |
| docs/mssn/mirror_erasure_mss.md | 3038 | prompts full, replies extracted | ★ checked-form names, pinned GRH commit |
| docs/mssn/mssn_levels.md | 7846 | catalog+inserts full, levels extracted | ★ catalog fences, insert withdrawals |
| docs/mssn/mssn_prompt.md | 242 | full | no-enclosure requirement |
| docs/gen/omega_codex_eschaton__coverage_ledger.json | 10878 | structural | ★ reuse rows |
| docs/gen/foundations__genesis_ongoing.md | 5307 | substantive; census name-only | ★ admission contracts, tie statements |
| docs/gen/archive__genesis_pre_2026-10-09.md | 2102 | substantive | ★ second-derivation census |
| docs/gen/meta_theory_deep_research_report.md | 1801 | diffed vs archive | — |
| docs/gen/foundations__this_repo.md | 426 | full | estate-health defects |
| docs/gen/foundations__genesis_19L57G1.md | 894 | full | E01–E183 |
| docs/gen/primitives_monograph.md | 553 | full | taxonomy + fidelity fence |
| docs/gen/omega_codex_eschaton__machine_context.json | 871 | structural | — |
| docs/gen/omega_codex_eschaton__epic_omega_codex_eschaton.md | 225 | full | campaign pins |
| docs/gen/omega_codex_eschaton__genesis_reconstruction.md | 443 | full | — |
| docs/gen/genesis.md | 116 | full | — |

Note on names: the assignment's `pre_genesis_sources_and_listed_history(1).md`
and `genesis(2).md` exist in-repo as `pre_genesis_sources_and_listed_history.md`
and `docs/gen/genesis.md`; no file with the parenthesized names exists at
pinned main (searched docs/ recursively).

## Deletion manifest (owed, not executed)

Deletion/retirement is Jeremy's. Earned by disposition + provenance in git
history, *after* ★ evidence is migrated or explicitly waived:
`docs/gen/meta_theory_deep_research_report.md` (6670911c),
`docs/gen/omega_codex_eschaton__machine_context.json` (bbddf571),
`docs/mssn/mssn_prompt.md` (d4c73f54, prompt scaffolding).
All other seventeen files retain ★ or INDEPENDENT content and are **not**
earned for deletion by this pass. Blob SHAs at base `cde7b1a7` are recorded
in the PR description.

## OPEN obligations

MinusOne owner merge (0.0 ∪ 4.0) + import edge; PreMark naming/dedup;
mirror transport positive law; 38 MSS-N admission nodes; Genesis admission
semantics; μ₁/μ₂ formalization; Lift/Forget owner unification; absence
vocabulary crosswalks; normal-form bodies; RREF uniqueness (pre-existing);
claimed-effect authority gate (3.2 finding, pre-existing).
