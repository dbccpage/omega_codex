# Prompt for the next AI — return to CODA, ANA-100 through ANA-110

Jeremy Carroll is walking `github.com/dbccpage/omega_codex` family by family to **know what I know (KWIK) and know what I owe (KWIO)**. The foundation asks how a system can learn from a failure which distinctions the demand forced and which its presentation imposed. Two passes have brought CODA into that document. Your job now is to test and tighten the source papers themselves. Read this prompt in full before editing.

## The documents

All three working documents live in `experiments/.0_project_anomalon_codename_woland/`.

- `the_anomalon_project_foundation_question.md` is the accumulation point. Its appendix has COGOPS C0–C8 and CODA D0–D9. D0–D9 correspond to ANA-100–109 in order. ANA-110 has a targeted citation on raw closure, no D10 and no full review yet.
- `CHANGE_REGISTER.md` contains both passes. Read both, including the exact replay blocks and pass-II decisions II-1–II-14. Append a third section. Preserve both earlier sections.
- `NEXT_AI_PROMPT.md` is this handoff. Replace it after finishing the return audit.

Pass II checked PR #1785 at `4ff2c8c5ef9343ca5ea2f6500b9482a901cc1abb`. Its atlas and Aleph trees matched the foundation links at `771b2ebc224ea4cc260999410208d853e473ddef`. Resolve the current working revision and paths before relying on old receipts. Follow the repository's `AGENTS.md`. The source paths below are relative to the repository root.

## Standing rules (do not negotiate these)

1. **Evidence classes are stated, never upgraded.** Every status you write carries the class its source ledger assigns it, in that source's own vocabulary. The CODA ledgers do not share one vocabulary (ANA-100: `PROVED_LOCAL`/`PROVED_PROSE`/`FINITE_COMPUTATION`/`DECLARED_POLICY`/`HISTORICAL_REPORT`/`CITED_BOUNDARY`/`OPEN`; ANA-101: `LEAN-PROVED`/`PROSE PROOF / FINITE CHECKS`/…; ANA-103: `VERIFIED` and compound labels). Do not translate labels across papers, and do not repeat a status you have not either (a) read in the paper's own ledger in this pass, or (b) re-established yourself (build, axiom report, test run) — and say which of (a)/(b) each claim rests on.
2. **A change is only as good as its surviving counterexamples.** Every change you propose to the foundation document gets a register entry: the change, REASON FOR, and as many strong REASONS AGAINST as you can genuinely construct — evidentiary gaps, scope overreach, vocabulary the foundation document does not share, places where the source paper's own ledger fences the claim more narrowly than your change states it, alternative readings. Strawmen are a failure mode. If the AGAINST side is stronger, the change is WITHHELD: it lives in the register only, with the reasoning.
3. **No hype vocabulary.** No "revolutionary," "breakthrough," "proves" (unscoped), "merely," "guarantees." Follow the foundation document's own voice: bounded claims, named stopping points.
4. **No shims, no second owners.** If a fact belongs to a canonical owner (e.g. report-collision obstruction belongs to `Aleph.Obstruction.O` in `fm/lean/Aleph`), cite the owner; do not restate its content as CODA's or as the foundation document's own result. Migrations and consolidations rewire and delete; they never leave a forwarding copy. You are not asked to perform any migration in this task — but never *describe* one as done when only a copy exists.
5. **Exactness.** Exact integers/rationals for finite checks; never float arithmetic in a certificate. Lean claims name the toolchain (the CODA packages pin 4.33.0 and 4.34.0-rc1; the foundation review used 4.35.0 — do not silently mix receipts across toolchains). A cancelled or unrun build is not verification; a hash is an index, not a proof; a supplied value stays labelled supplied.
6. **Extend, do not rewrite.** The foundation document's existing text changes only where a source directly contradicts it, and then only with full register treatment. Additions follow the document's existing patterns (the per-family appendix tables with "what bears on this foundation and where it stops").
7. **Names are the author's.** Do not normalize names, acronym expansions, or titles in source material, even when sources disagree with each other (CODA's own papers disagree: ANA-101/104 print "Authorization," ANA-100's CODA-19 fixes "Authority"). Record discrepancies; never silently repair them.
8. **AuthorityEffect: None.** Nothing you write grants authority, certifies a deployment, or promotes a `DECLARED_POLICY` to a result.

## Task 1 — Resolve or carry forward every contested change

Read the register before accepting a row. Account for every pass-II REASONS AGAINST item under II-1–II-14, including the two separate decisions under II-10, all inherited STILL OPEN items, and any new counterexample you find. Give each a locator and exactly one disposition.

- **REPAIRED — by evidence** requires the file, declaration or test, hypotheses, revision, toolchain and actual outcome. Fresh relevant build and axiom replay outrank stored output, which outranks a ledger alone.
- **REPAIRED — by narrowing** requires verbatim before/after quotations showing what survives. An empty claim is a concession.
- **CONCEDED — reverted** requires naming the text withdrawn or rewritten and the surviving counterexample.
- **STILL OPEN** requires the precise missing evidence, why you could not obtain it and what check would settle it.

Start with these debts.

1. **II-1/2, C-1(1,5), C-5(4).** Each checked ANA-102–109 main Markdown file differed from its deposited manifest. The 2026-12-15 alignment edits did not refresh the historical releases. Check source and release identities separately. Reconcile current claims with ANA-100's seventeen-source inventory and with Q/CS/CS-Q version dependencies. Keep the frozen evidence intact. Record current source checks separately.
2. **II-2.** ANA-100's `code/tests/test_coda_core.py::test_evidence_without_grant_and_actual_legacy_counterexample` failed because `source_manifest.json` is absent. The expected `docs/source_archive/coda_discipline_core.py.txt` is missing too. Recover authentic provenance or narrow the archived replay claim. The local `code/coda_discipline_core.py` counts arrow keys while mapping e and g to the same point span. The test cited by CODA-12 checks keys and costs. Test represented values with exact data. Compare ANA-109's regular-action examples without closing CODA-17 by example.
3. **II-3/10/11.** Reproduce both exact blocks in the register. On x = 1 with d₀ zero, d₁ identity and unit weights, ANA-110 §1.3 uses raw Γ₂ = 1. ANA-108 with a₂ identity gets repaired Γ₂ = 0 by u = −1. ANA-109 `functor_foc_sharp` has no a₂ argument and computes raw closure when d₁ is present, despite the monograph's “cheapest next-stage leftover” wording. Review the absent-d₁ default too. Check ANA-100 §2.0 for weight and notation compression. Distinguish a diagnostic from a refusal and a finite-list replay from global stabilization.
4. **II-4/5/6/7/12.** Keep the pseudometric, error units, single-readout scope and real halving explicit. Supply a real bridge before claiming update error composition. Check `ImagePoint` versus subtype selection, uniqueness versus existence, and `total_factor_of_inhabited` selecting on realized points and defaulting elsewhere. Test Q-T4 when midpoint equals x. A-T9 needs the projection, equal image and finite rational ℓ¹ terms. `joint_least` requires total readers for both coordinates. Keep the small control examples.
5. **II-8/9.** OR's GTOR-21 leaves H3′′ open even after unique pair gluing. Compare target binding and one supporting arrow in Lean against the Python default. For MUR, preserve demand inequality separately from report equality. Audit `noThirdAuthoritySource`, Boolean loss versus rational charges and the law fields of `LossAlgebra`. Neither a verified square nor repeated charges certify a new target decision or accumulated error.
6. **II-10/11/13/14 and W-4(3,4).** Compare FDA-D3 `derive_guards`, the historical finite CODA application firewall and Aleph `SevenGuards` by field. The historical ref `0e1e7d5f16887317a93c42622b91b47add54e2ef` in ANA-109 was unavailable in this repository. Locate its real owner before citing it as executed. Also check the different live Python and Rust `SevenHaltGuards` listed in II-14. Investigate GTLA-06's external-seal wording against `ProblemInstance` and the declared model token. Resolve “Authorization” in 101/104/105/106 versus CODA-19 and the numbered ninth GTLA row under eight-layer captions without silently changing the author's names. Distinguish GTLA's six cited jobs, eight research components and runtime order. Preserve the withdrawn categorical no-map claim as a withdrawal. Trace the historical `anomalon_exists` axiom in ANA-100 §10.2 to its own evidence. Keep W-1 and W-2 withheld unless the respective cross-paper definition and real enforcement questions are settled.

## Task 2 — Audit CODA at the source

Read each current paper, ledger and change log in full. At the pass-II pin the package directories under `atlas/` were as follows.

| Directory | Particular check |
|---|---|
| `ANA-100-CODA` | Reconcile CODA-01–26, proof map, ownership, historical sources and countermodels. |
| `ANA-101-CODA-A` | Check the additive versus linear results, A-T8 retirement and A-T9. |
| `ANA-102-CODA-Q` | Rebuild the Mathlib wrappers and check that the current theorems derive their conclusions. The predecessor stored them as fields. |
| `ANA-103-CODA-CS-Q` | Check realized versus total factors, the indiscrete pseudometric counterexample, abstract scale and Boolean versus real examples. |
| `ANA-104-CODA-CS` | Separate refinement, observation equality and terminalizer policy. |
| `ANA-105-CODA-OR` | Check OR-T1–T10, version headers, target agreement and the H3′′ boundary. |
| `ANA-106-CODA-MUR` | Check both square formulations, no-terminal countermodel, loss types and assumed laws. |
| `ANA-107-CODA-FDA` | Check optional packet absence, the impossible empty-packet-type premise, operational versus regime standing and the two soundness hypotheses. |
| `ANA-108-CODA-FOC` | Check the abstract partition, supplied P1–P4, separator versus optimal bounded dual and the finite registry. |
| `ANA-109-CODA-GTLA` | Read `coda_gtla_monograph.md` instead of `paper.md`. Separate local record theorems, vendored A, cited jobs, Python routines and policy. |
| `ANA-110-CODA-PRIM-AXIOMATICS` | First full read. Check the gauge assumptions, raw closure, every claimed formal path and finite replay. The pinned directory has no `lean4/` despite ledger links. Locate or mark missing evidence. |

Review for correctness, terseness and proof tightness in Lean and Rust/Python. Open the actual cited files, inspect theorem statements and bodies for supplied conclusions and test the strongest counterexamples. Fix demonstrated errors **in the papers**. Log each correction in the affected package's own `paper_change_log.md`, align claim ledgers and repair the relevant proof or executable checks where the evidence warrants it. Preserve historical artifacts. No authority, publication or deployment follows. Respect canonical ownership and do not duplicate a proof just to fill a path.

Pass II rebuilt ANA-100 on 4.33.0 and ANA-101, 103–107 and 109 on 4.34.0-rc1. Their eight named censuses matched the stored lists. Only `TerminalCompleteness.lean` and `L20AKernel.lean` were run for 108 after stopping the Mathlib download. ANA-102 was not rebuilt. Aleph's `FiberWidth` and `Refinement` targets were rebuilt on 4.35.0. The register gives exact commands and Python subsets. Reuse only receipts matching the actual revision inputs, toolchain and flags. Recheck changed declarations and audit both outstanding Mathlib packages. Run only one heavy build at a time. Do not let zero axiom dependencies conceal assumed fields.

Bring demonstrated corrections back to D0–D9 and assess a D10 for ANA-110. Give every proposed addition or correction a REASON FOR, strong REASONS AGAINST and an explicit adopted or withheld decision. Restrict body additions to results that bound, price or block an existing claim. State exactly what changed, what was checked and what remains owed.

## Task 3 — Leave a complete handoff for the LGGR pass

Replace this prompt with a self-contained successor covering the three documents, standing rules, current pins and rows, contested decisions and verification limits. Its first task must resolve your counterexamples with the four dispositions. Its second must read the LGGR family in full, inspect implementations, update the foundation with bounded rows, and append a register with FOR/AGAINST and withheld changes. Its third must leave the next handoff.

## Roadmap and finish condition

1. CODA pass I covered ANA-100–104, D0–D4. Pass II covered 105–109, D5–D9, and reviewed pass I.
2. This return pass covers ANA-100–110 at the source. Do not skip ANA-110.
3. Next comes LGGR. At the pass-II pin, `atlas/ANA-090-LGGR-I` through `ANA-098-LGGR-IX` exist. Recheck names and internal numbering. ANA-098's older spine points at `../ANA-005-LGGR/`, absent at atlas top level.
4. Continue through the remaining atlas family by family, checking `atlas/llms.txt` where present, then leave the accumulated document to Jeremy for review.

A reader should be able to tell, from the foundation alone, what can now be reconstructed under an unseen change because of a previous failure, and what evidence is still owed. Withhold additions that sharpen neither answer.

**AuthorityEffect: None.**
