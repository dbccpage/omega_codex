# ANA-000-ALEPH — Consolidated Foundational Mathematics (AlephCore, Aleph, Aleph IR, WDP Nucleus)

**AuthorityEffect:** None.
**Toolchain:** `leanprover/lean4:v4.35.0` (verified live on branch `consolidate/foundational-mathematics`).

## Canonical Consolidation Map

- **Authoritative manuscript:** [paper.md](paper.md)
- **Verified dependency DAG:** [foundational_dag.md](foundational_dag.md)
- **Deduplicated claim ledger:** [paper_claim_ledger.md](paper_claim_ledger.md)
- **Source-to-destination migration ledger:** [migration_ledger.md](migration_ledger.md)
- **Consolidated operations & antibodies:** [operads_and_antibodies.md](operads_and_antibodies.md)
- **Change log:** [paper_change_log.md](paper_change_log.md)
- **Consolidated Lean modules (`lean4/AlephCore/`):**
  - `000_FoundationalEquivalences.lean` — Pass-2 deduplication proofs (`AlephCore`/`Aleph`/`AuthIncompleteness`/`ZeroEquivalence`/`KernelCongruence`/`ReportDecoder`) and separation controls
  - `010_TwoRulesObstructionAlgebra.lean` — `RR-10` lexicographic `Acc` termination + 6 independence countermodels, `AB33`, `AB34`, `AB36` 6-way minimality hierarchy
  - `020_LiftForgetAndOperadBoundaries.lean` — `UAWD003`, `SpkUawdSnippet`, `RR-5`, `RR-6`, `RR-8`, `A29`, `A30`, scoped `no_local_pr_box`
  - `030_HostCommitmentsAndBoundary.lean` — executable `findObstructionList`, Below/Above/Outside-Lean witnesses, and Anhypostatic Frontier controls
- **Shared canonical Lean library (`fm/lean/`):** `fm/lean/Aleph/`, `fm/lean/AlephIR/` (duplicates `FiniteLiftObstruction.lean` and `MarkedPartition.lean` retired), and `fm/lean/Math/WitnessedDifference/` (7 zero-Mathlib WDP modules migrated, fixing `FiniteProcessComposition`).
- **Build receipt (`v4.35.0`):** `lake build AlephCore` from `lean4/` exits `0` (106 jobs; zero `sorryAx`, zero `admit`, zero new custom axioms; zero `Classical.choice` across all 69 new theorems in `000`–`030`). `python lean4/check_shims.py` exits `0` (`PASS: 3 registered shims`).

---

## Historical Overview & Pre-Consolidation Notes

The unified manuscript is [paper.md](paper.md), with historical Core Boundary (v0.0.0.9), Aleph, and Aleph IR components; its [claim ledger](paper_claim_ledger.md) and [change log](paper_change_log.md) retain their distinct source streams. On the terms stated there, nothing further follows from the saying "There is simply AlephCore." The Lean package's [AlephCore.lean](lean4/AlephCore.lean) entry point imports the AlephCore, Aleph, AlephIR, DifferentialAudit, and consolidated `000`–`030` layers from [lean4/One](lean4/One). A small Python mirror in [code](code) implements finite examples and executable checks; it does not translate or replace the universal Lean proofs. (`code/muse_ir_005_oracle.py`, a tombstoned sealed answer key, was removed on 2026-12-25.)

## Carried external statements

The Lift. Forget. notes were copied into `paper.md`, section Carried external statements, and then removed. The copy lists 52 Lean declarations, all written with the keyword `theorem`, the prose headings that restate them, and two citations (Zorn's Lemma, Lambek's lemma). Status `UNCOMPILED_EXTERNAL`. They are not premises of the reading. The ledger is [paper_claim_ledger.md](paper_claim_ledger.md).

A later query, `docs/fugu_one_residue_prompt.md` (historical; not in the current tree), asked what remains of those seven shapes after every refused clause is deleted. The reply, `docs/fugu_one_residue_reply.md` (historical; not in the current tree), is `EMPTY` for each shape and for the common remainder. Status `MODEL_REPLY`. It is not a host check.

`paper.md` section CORE-EXT-LATER, placed immediately after CORE-EXT-RING, states that on a supplied finite code every binary demand factors through the realized codes exactly when the code is injective. The elaboration now lives in [lean4/AlephCore/1.0.Core.lean](lean4/AlephCore/1.0.Core.lean) as `AlephCore.Kernel.every_binary_demand_factors_iff_injective` (absorbed from the former standalone `lean4/LaterDemand.lean`). It is not a consequence of the saying, and it is not one of the twelve host readings.

`paper.md` section CORE-EXT-RING keeps the prompt's obstruction list, the review's dispute among three formulations, and the open problems. The full original research transcript (historical `docs/one_ring_to_rule_them_all.md`, blob `2771226359b478b04dde948fd21dc12a8d2578f6`; not in the current tree) (prompt, five model responses, and review) was preserved verbatim, relocated from the former `_ow/` path; it is not in the current tree and its evidence status is downgraded accordingly. Its mathematical claims and Lean sketches remain `UNCOMPILED_EXTERNAL`; the transcript is not a premise or a host receipt. The label Lift. Forget. Refuse. is not the saying.

## Checks

Lean, from `lean4/`, toolchain `leanprover/lean4:v4.33.0`:

```text
lake build AlephCore
lake env lean -DwarningAsError=true AlephCore.lean
```

Final-repair receipt (2026-12-17, local mirror of this package with the
staged modules overlaid; not a repo CI run, not pushed): `lake build AlephCore`
exit 0 at pinned Lean 4.33.0 (12 linter warnings, 11 in `AlephCore/Future.lean`,
no errors). The 139 `#print axioms` principals in `AlephCore.lean` depend only
on subsets of `propext`, `Classical.choice`, and `Quot.sound`; no
`sorryAx`. Supersedes the earlier 132-principal receipt. The earlier
exit-0 claim remains a historical receipt for the earlier tree. Repo CI
replay is separate; the `pr-fast` failure from stale
`anomalon.omega_engine…pr_fast_gate` / `omega_engine/crates_rs` paths is
pre-existing and unrelated to this package.

Python finite checks, from the `code` directory:

```text
py -3.12 -m pytest tests\finite_models\test_aleph_finite_models.py -q --basetemp=scratch\pytest_tmp
```

Verified 2026-12-17 by running the 8 test functions directly (pytest was not installed in the checking environment): 8/8 pass. `docs/observation_construction.py` is split from `docs/test_observation_construction.py` (tests were concatenated into the module with a mid-file `__future__` import); `py_compile` exit 0 and its 9 tests pass run directly. The suite checks the twelve encoding exposure counts, Cosmos and history witnesses, and selected table, partition, and extension vectors recorded by `Aleph.Finite.replay`. It does not execute the full `n = 8` extension replay.

## Python mirror scope

- **Source:** the finite definitions and witnesses in `lean4/AlephCore/Core.lean` and `lean4/AlephCore/Aleph.lean`, especially `AlephCore.Fence`, `Aleph.Models`, and `Aleph.Finite`.
- **Assumption:** the Python implementation is an executable finite-model mirror; Lean remains the source of universal proof claims.
- **Intended result:** independently calculate selected finite examples and check them against the replay vectors declared in Lean.
- **Checks:** focused Python tests and the Lean build/elaboration commands above.
- **Unresolved:** the Python suite does not yet exercise every finite replay value or provide a general cross-language equivalence proof.

## Claim hygiene

1. **What it supports.** A host boundary: in a declared class of twelve encodings, each encoding uses a refused item; a fieldless carrier does not select the numeral 1, a report, an irreflexive pair, or a continuation to `Unit`; a type with no constructor has no consequence to offer.
2. **What it does not support.** A reading of AlephCore as a number, a singleton, a totality, a substance, a state, an object, or a unity of parts. A derivation of `Aleph.Mark` from the saying. The carried Lift. Forget. statements as consequences of the saying, or as host checks.
3. **Narrowest defensible claim.** On these terms the saying is not an encoding, and the checked host statements do not produce one.
4. **Not done.** The Python mirror is not a proof translation, and its selected replay checks do not establish equivalence for all inputs.

## Recovery and repair

[Part IV](paper.md#part-iv-recovery-construction-and-stable-use) gives the source map and counterexamples. [lean4/AlephCore/1.4.Consolidation.lean](lean4/AlephCore/1.4.Consolidation.lean) extends the existing proofs. Run `lake build AlephCore` followed by `lake env lean --run AlephCore.lean` in `lean4` for the combined audit and finite replay.

## Symbol Game interface

The partial-rewrite bridge in [lean4/AlephCore/1.2.AlephIR.lean](lean4/AlephCore/1.2.AlephIR.lean) specializes IR-3 to explicit absorbing refusal and derives its corresponding IR-1 obstruction. It aligns with [GrammarRewriting.lean](../ANA-051-PFP-SYMGAME/lean/GrammarRewriting.lean). SG-AIR-01/02 (`AlephIR.SymbolGame.*`) were replayed at the pinned Lean 4.33.0 in the integrated build above (axiom-free). SG-AIR-03 (`GrammarRewriting.lean`, ANA-051, outside this package) replayed CHECKED at Lean 4.33.0 on 2026-12-18 (182 cases, 0 mismatches; completeness/fuel bound open).


## Closure census (2026-12-18, HEAD c51b680f)

Source identity verified byte-for-byte against HEAD blobs; base `a66b2e00`.
Fresh pinned Lean 4.33.0 `lake build AlephCore` exit 0. The original
"135 new theorems" claim was off by one (comment-line grep artifact):
audit stage 134 theorems; HEAD modules Future/RepairBoundaries/
NormalFormCountermodels contain 344 theorems / 481 declarations, of which
343 theorems / 480 declarations are introduced vs base (106 defs, 12
structures, 12 inductives, 7 abbrevs; aliases are only the 7 abbrevs).
133 FutureKernel declarations relocated into `AlephCore.Future`; the orphan
`AlephCore/DifferentialAudit/FutureKernel.lean` still exists at HEAD unimported
and deletion is owed (connector cannot delete). 139 axiom principals in
`AlephCore.lean` verified. Full axiom audit of all 343 introduced theorems:
94 axiom-free, 114 depend on Classical.choice, sorryAx 0, no other axioms.
Decoder uniqueness closed: `AlephCore.Future.total_unique_iff_surjective_or_subsingleton`.
Adversarial controls in `AlephCore/DifferentialAudit/RegressionControls.lean`
(27 theorems, 21 guards) + `docs/test_regression_controls.py` (6/6).
Receipt-vs-authority remains convention, not typed: claimed-effect receipts
construct; no gate rejects them. RREF soundness/completeness/existence/
uniqueness/production remain separate; uniqueness conditional on
`RREFUniquenessObligation`. SG-AIR-03 replayed CHECKED at 4.33.0
(182/0). Oracle custody tombstone in change log; key treated exposed,
rotation owner's call. NF provenance DA-11 adopted historical (BQNF–MFNF,
B rejected, C deferred; no promotion). fm/lean local copies are
shape-verbatim, non-importable zero-dependency boundary; aliasing owed if
fm becomes a dependency, statement similarity is not definitional equality.
