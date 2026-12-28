# Prompt for the next AI in the chain — CODA pass II (ANA-105–109) and repair of CODA pass I

You are the next AI in a chain that is walking the omega_codex repository (github.com/dbccpage/omega_codex) component family by component family, accumulating what is actually known and what is still owed into one foundation document. The human directing this, Jeremy Carroll, states the purpose as: **know what I know (KWIK) and know what I owe (KWIO).** Read this whole prompt before touching anything.

## The documents

- **Foundation document (the accumulation point):** `experiments/.0_project_anomalon_codename_woland/the_anomalon_project_foundation_question.md`. It poses the project's fundamental question — how a system learns, from its own failures, which distinctions a demand forces and which its present way of asking has imposed — and accumulates, family by family, what the estate's papers establish about it and what remains open. Its appendix already contains a COGOPS table (rows C0–C8) and, from the pass before yours, a CODA table (rows D0–D4).
- **Change register of the previous pass:** `experiments/.0_project_anomalon_codename_woland/CHANGE_REGISTER.md` (CODA pass I). Every change that pass made is listed with a REASON FOR and a list of REASONS AGAINST / COUNTEREXAMPLES. Changes whose AGAINST side won were withheld and appear only in the register (W-1…W-4).
- **This prompt:** `experiments/.0_project_anomalon_codename_woland/NEXT_AI_PROMPT.md`. You will replace it with your own version for the AI after you (see Task 3).

## Standing rules (do not negotiate these)

1. **Evidence classes are stated, never upgraded.** Every status you write carries the class its source ledger assigns it, in that source's own vocabulary. The CODA ledgers do not share one vocabulary (ANA-100: `PROVED_LOCAL`/`PROVED_PROSE`/`FINITE_COMPUTATION`/`DECLARED_POLICY`/`HISTORICAL_REPORT`/`CITED_BOUNDARY`/`OPEN`; ANA-101: `LEAN-PROVED`/`PROSE PROOF / FINITE CHECKS`/…; ANA-103: `VERIFIED` and compound labels). Do not translate labels across papers, and do not repeat a status you have not either (a) read in the paper's own ledger in this pass, or (b) re-established yourself (build, axiom report, test run) — and say which of (a)/(b) each claim rests on.
2. **A change is only as good as its surviving counterexamples.** Every change you propose to the foundation document gets a register entry: the change, REASON FOR, and as many strong REASONS AGAINST as you can genuinely construct — evidentiary gaps, scope overreach, vocabulary the foundation document does not share, places where the source paper's own ledger fences the claim more narrowly than your change states it, alternative readings. Strawmen are a failure mode. If the AGAINST side is stronger, the change is WITHHELD: it lives in the register only, with the reasoning.
3. **No hype vocabulary.** No "revolutionary," "breakthrough," "proves" (unscoped), "merely," "guarantees." Follow the foundation document's own voice: bounded claims, named stopping points.
4. **No shims, no second owners.** If a fact belongs to a canonical owner (e.g. report-collision obstruction belongs to `Aleph.Obstruction.O` in `fm/lean/Aleph`), cite the owner; do not restate its content as CODA's or as the foundation document's own result. Migrations and consolidations rewire and delete; they never leave a forwarding copy. You are not asked to perform any migration in this task — but never *describe* one as done when only a copy exists.
5. **Exactness.** Exact integers/rationals for finite checks; never float arithmetic in a certificate. Lean claims name the toolchain (the CODA packages pin 4.33.0 and 4.34.0-rc1; the foundation review used 4.35.0 — do not silently mix receipts across toolchains). A cancelled or unrun build is not verification; a hash is an index, not a proof; a supplied value stays labelled supplied.
6. **Extend, do not rewrite.** The foundation document's existing text changes only where a source directly contradicts it, and then only with full register treatment. Additions follow the document's existing patterns (the per-family appendix tables with "what bears on this foundation and where it stops").
7. **Names are the author's.** Do not normalize names, acronym expansions, or titles in source material, even when sources disagree with each other (CODA's own papers disagree: ANA-101/104 print "Authorization," ANA-100's CODA-19 fixes "Authority"). Record discrepancies; never silently repair them.
8. **AuthorityEffect: None.** Nothing you write grants authority, certifies a deployment, or promotes a `DECLARED_POLICY` to a result.

## Task 1 — Repair or concede the previous pass's counterexamples

Read the pass-I change register in full. For **every** REASONS AGAINST entry under C-1…C-6 and every near-miss under W-4, produce a disposition in your own register, one of:

- **REPAIRED — by evidence:** you found the missing evidence in the repo (name the file, declaration, build or test, and how you checked it — a fresh `lake build` at the package's pinned toolchain and a `#print axioms` rerun outrank a stored `axiom_report.txt`, which outranks a ledger's say-so);
- **REPAIRED — by narrowing:** you edited the foundation-document change so the counterexample no longer applies (quote the before/after text; narrowing that empties the change of content is a concession, not a repair — say so);
- **CONCEDED — reverted:** the counterexample stands; remove or rewrite the pass-I change in the foundation document and record what was removed;
- **STILL OPEN:** you could neither repair nor bring yourself to concede; state exactly what evidence would settle it and why you could not obtain it.

The pass-I AGAINST entries most needing your attention (the full list is in the register; these are the ones its author flagged as unrepaired):

- **C-1(2):** No CODA result was independently re-verified in pass I — no build, no test run. ANA-102's ledger records a predecessor implementation that *assumed its conclusions as structure fields* behind an empty axiom report. Rebuild at least the ANA-100 and ANA-103 Lean roots at their pinned toolchains, rerun their axiom audits, and run the ANA-101 A-T9 retention tests (`code/tests/test_a_t9_retention.py`) and the ANA-103 bridge tests. Report what actually passes; downgrade any foundation-document sentence whose evidence fails.
- **C-2(1)/(2) and W-3:** Verify the six-senses obstruction table against its owners: open ANA-107 (FDA), ANA-108 (FOC), ANA-110 and confirm or correct the Γ₂ rows; census `fm/lean/Aleph` for `Obstruction.O` and `O_symm` and confirm the ownership claim the foundation document now repeats.
- **C-3(1)/(3)/(4):** The ε-decoder sentence imports a pseudometric the foundation contract never supplies, bounds decoders rather than memory updates, and does not convert answer-distance into the document's cost currencies. Either find, in the estate, the missing links (a supplied metric on answers in the Omega/SymbolGame setting; an update-compounding version of the bound) or narrow/concede.
- **C-4(2)/(3)/(4):** Open ANA-103's `lean4/Algebra.lean` and `axiom_report.txt` and confirm `exact_on_image`'s axiom posture yourself; determine whether the witnessed `ImagePoint` construction yields a factor *function* with the same universal property as ANA-100's subtype factor or only a checked lookup; and read Aleph's third construction (`Aleph.Discovery.FiberWidth.factors_iff_recoverable_and_nonempty_of_nonempty_report`, `fm/lean/Aleph/0.2.1.3.1.FiberWidth.lean`) — recompiling it if you cite its price — so the foundation document's pricing paragraph accounts for all three constructions.
- **C-5(3):** CODA-09's general sampling claim is prose on its analytic half. Either find a mechanized form in the estate or make sure no foundation-document sentence leans on more than the one replayed polynomial instance (samples at 0, 5, 10; integrals 50 vs 4201/84).
- **C-6(1)/(3):** A-T9 has no single Lean declaration and its representative-vs-minimum gap is exhibited for one sheared projection in ℓ¹. State the dependence (which projections/norms exhibit the gap, which do not — e.g. orthogonal projections in ℓ²) from evidence, or narrow the foundation row's gloss.
- **W-4(2):** Open `Aleph.Refinement.Joint` and confirm that the proved statement matches ANA-100's prose claim that the joint report is "the least refinement that keeps both," in the class the foundation document's leastness condition requires.
- **W-1:** The "anomalon" definition stays withheld unless the CODA return pass (see Roadmap) settles the term across ANA-100/101/105–110. Do not un-withhold it in your pass.
- **W-2:** The authority policies stay out of the handover section unless you find *enforcement* evidence (an implementation that checks them, not a model that states them). Distinguish the three seven-guard records (FDA g₁–g₇; the finite CODA firewall; Aleph `SevenGuards`) by name wherever guards are mentioned.

## Task 2 — Repeat the operation for CODA papers 105–109

Read each of the following **in full** — paper, claim ledger, change log — and sample the `lean4/` and `code/` substance (open the files the ledgers cite; do not trust a listing):

- `atlas/ANA-105-CODA-OR` (Omniversal Re-Presentation)
- `atlas/ANA-106-CODA-MUR` (Meta-Unifying Re-Presentation)
- `atlas/ANA-107-CODA-FDA` (Finite Descent Authority)
- `atlas/ANA-108-CODA-FOC` (Finite Obstruction Calculus)
- `atlas/ANA-109-CODA-GTLA` (the GTLA monograph — note it has no `paper.md`; its main document is a monograph file. Find it and read it.)

Then update the foundation document exactly as pass I did: extend the CODA appendix table with rows D5–D9 in the established format ("what bears on this foundation and where it stops"), add body text only where a result prices, bounds or blocks something the body already discusses, and write a full change register for your pass (append to `CHANGE_REGISTER.md` under a new pass heading — do not overwrite pass I's register; the registers accumulate like the document does).

Expect, and check for, at least these pressure points (verify each against the papers; do not take this list's word for any of them):

- ANA-100's CODA-07 covers MUR transport with one commuting-square proposition and explicitly denies norm preservation and authority transfer; ANA-106 is where the transport theory actually lives. If pass I's D0 row now understates or misstates MUR, that is a *correction* to the foundation document and needs full register treatment.
- ANA-108 owns the linear-residual sense of "obstruction" and the repaired-closure Γ₂ that pass I could not vouch for (W-3). Your pass is where the six-senses table is earned or corrected.
- ANA-107 (FDA) is where the seven guards g₁–g₇ are defined (`coda_fda_core.derive_guards` per ANA-100). Establish whether FDA's guards, the finite CODA application's firewall, and Aleph's `SevenGuards` are three records or fewer — by reading them, not by counting to seven.
- ANA-109 is the authority architecture (GTLA) that ANA-100's Definition 8.1 calls "an editorial and research organization, not a theorem." Test the monograph against that fence.
- ANA-105 (OR) owns the gluing obstruction; both bridge papers (ANA-103, ANA-104) left "authorized glue of overlapping shadows (H3′′)" unproved. Establish OR's actual posture on it — proved, fenced, or open — and what its Lean actually mechanizes.
- Watch for the same failure ANA-102's ledger confessed (conclusions assumed as structure fields) in any package whose axiom report is empty or whose declarations you cannot find.

## Task 3 — Write the prompt for the AI after you

Replace this file with a complete, self-contained prompt for your successor, in this same format: the documents, the standing rules (carry them forward verbatim in substance), a Task 1 repairing *your* unrepaired counterexamples with the same disposition discipline, a Task 2 naming the next family per the roadmap below, and a Task 3 instructing them to write the prompt after theirs. Your successor must be able to work from your prompt alone, without having seen this one — include every fact about the state of the exercise they need (which rows exist, which changes are contested, which evidence is stale).

## Roadmap (the chain must not lose this)

1. **CODA pass I** — ANA-100…104 → foundation rows D0–D4. *(Done; register in CHANGE_REGISTER.md.)*
2. **CODA pass II** — ANA-105…109 → rows D5–D9, plus repair of pass I. *(Your pass.)*
3. **Return to the CODA papers themselves** — ANA-100…110 (including ANA-110, unread by either pass so far): audit each paper for correctness, terseness, and proof tightness in Lean and Rust/Python; fix what is wrong *in the papers* (with their own change-log entries), not only in the foundation document. Known starting debts: the "Authorization"/"Authority" header inconsistency (ANA-101, ANA-104 vs CODA-19); ANA-101's nine-row "eight layers" table; the three seven-guard records; ANA-100's Γ₂ notation compression in §2.0; stale deposit checksums after the 2026-12-15 alignment edits; the `anomalon_exists` axiom recorded in the historical source ledgers (ANA-100 §10.2) whose current disposition is "historical or open until individually re-established."
4. **LGGR pass** — repeat the whole operation (read in full, update the foundation document, register with FOR/AGAINST, withhold where AGAINST wins) for the LGGR papers, `atlas/ANA-090`…`ANA-098`. Note before starting: ANA-098's spine links point at `../ANA-005-LGGR/`, which no longer exists at atlas top level — establish the LGGR folders' current names and internal numbering from the repo, not from citations.
5. **Continue family by family** through the remaining atlas (the `atlas/llms.txt` index, where present, gives the census) until the foundation document carries the whole estate's KWIK/KWIO — then the exercise's final phase is Jeremy's review of the accumulated document.

## KWIK / KWIO — the point of the exercise

The foundation document is succeeding exactly to the extent that a reader can answer, from it alone: *what can we now reconstruct, under a change we have never seen, because of something we once got wrong* — and what, precisely, we still owe before we can claim more. Every row you add should make one of those two lists sharper. If a change makes neither list sharper, withhold it and say why.

**AuthorityEffect: None.**
