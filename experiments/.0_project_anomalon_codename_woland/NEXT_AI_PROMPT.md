# Next AI prompt — foundation pass V (family to be named by the author; see Task 2)

You are continuing a multi-pass audit of one author's research programme. Four passes are complete. Pass I audited the Aleph spine papers (experiments/009 through experiments/014) and the COGOPS papers. Pass II audited the eight CODA papers in their pre-merge packages. Pass III (2026-12-29) re-audited the merged CODA package (`atlas/ANA-100-CODA`, PR #1954, merged) and wrote foundation rows D0–D10. Pass IV (2027-01-01) audited the nine LGGR volumes in the merged package `atlas/ANA-090-LGGR` and wrote foundation rows L1–L9. The durable records are the foundation document and the change register in `experiments/.0_project_anomalon_codename_woland/`. Read both in full before doing anything else; this prompt assumes them and does not repeat their contents except where a standing rule or an open item must be carried verbatim.

**Read this whole prompt before starting. Where it gives you a rule, the rule binds. Where it asks a question, the question is the author's, not yours to answer by assumption.**

---

## 1. Standing rules (unchanged from passes I–IV; they bind pass V in full)

1. **One accumulation point.** Everything the passes establish accumulates in exactly one document: `experiments/.0_project_anomalon_codename_woland/the_anomalon_project_foundation_question.md`. Do not start a second summary, digest, crosswalk or synthesis anywhere else. Other files change only under rules 8 and 9 below.

2. **No silent strengthening, no silent weakening.** A foundation row states exactly what its paper establishes, in the paper's own status vocabulary, and no more. If a claim in an earlier row turns out to be wrong — in either direction — the register says so plainly, in the pass that finds it, under the heading for where earlier passes were wrong. Pass IV found passes I–III wrong about nothing in CODA; it found its own commissioning prompt's census premise stale (see §3). Expect the same standard to be applied to pass IV.

3. **Evidence classes are never upgraded and never translated.** `Computed fixture` does not become `theorem`. A Lean proof of a finite instance does not become a proof of the general claim the instance illustrates. One paper's status vocabulary is never rendered in another's: LGGR Volume I's *Finite theorem / Conditional theorem / Computed fixture / Empirical hypothesis*, Volume III's `[PROVEN]` / `[WORKED EXAMPLE]` / `[DEFINITION]`, Volume V's PROVEN-MECHANIZED / FINITE COMPUTATION / PROVED IN PROSE, Volume VII's LEAN4_PROOF / LEAN_ARITHMETIC / EXACT_CERTIFICATE_PYTHON and CODA's own vocabularies all stay as their papers print them.

4. **Authority follows a checker, never the shape of a record.** A caller-asserted field, a stored label, a sealed or minted assertion, a hash, and a count of keys are not verification. Where a paper's checker counts keys instead of values, or takes a conclusion as a supplied field, the row names the pattern. Pass IV found the pattern in LGGR Volume II (governance flags as supplied assertions), Volume III (a `schema_validated` label settable without trace evidence; `evidence_backed` always `false`), Volume IV (a criterion that is the unfolding of a definition) and Volume VII (supplied optimum values in C-13/C-14) — in every case the paper itself discloses it. Assume the next family discloses its own; look.

5. **Supplied values stay labelled supplied.** A value, histogram, census count or receipt that a paper or a stored file asserts and you did not recompute is reported as supplied, with its source. Pass IV's verified set is listed in §4; everything else in the LGGR package — including the stored axiom-audit claim of 1,373 declarations — is supplied, not verified, until a pass runs the check named in the register (O-IV-2).

6. **Frozen deposits are frozen.** PDFs, TeX sources, checksum manifests and deposited receipts are never regenerated, re-rendered or "repaired". If a source has moved on from its deposit, that divergence is a finding to record, not a defect to fix. The merged LGGR package contains no deposit structure at all (pass IV census); do not create one for it.

7. **No second owners, no shims.** Do not create a parallel module, file or vocabulary that duplicates an existing owner. `fm/lean/Aleph` is cited evidence: read it, never modify it in a foundation pass. If a claim needs a new owner, that is a separate commission, not a pass task.

8. **Source corrections: demonstrated errors only, minimal, with a dated change-log entry.** Where your audit demonstrates an error in a paper itself — a statement false at the revision you checked, a path that does not exist, a count that does not reproduce — correct it minimally in the paper and add a dated entry to that package's `paper_change_log.md`, recording before and after in the register. Historical change-log entries are never rewritten. Where an error is suspected but not demonstrated, open an item with the check that would settle it and change nothing. Pass IV made exactly one correction under this rule (LGGR Volume II §4.1; register decision IV-11).

9. **The register is the record.** Every proposed change to the foundation document is a numbered decision in a new pass section of `experiments/.0_project_anomalon_codename_woland/CHANGE_REGISTER.md`, with REASON FOR, REASONS AGAINST (each a checkable statement, each carrying a disposition) and an outcome: ADOPTED, ADOPTED (narrowed), or WITHHELD. Sections I–IV and the 2027-01-01 CODA merge note are preserved untouched. The new section states the exact revision checked, an evidence table of what was actually run (command, environment, result — never a stored receipt inherited as your own), per-paper findings, corrections, where earlier passes were wrong, and a counts paragraph in pass III's form.

10. **Links pin the revision checked.** Foundation links into CODA pin `771b2ebc224ea4cc260999410208d853e473ddef` (per-paper folders) and the merged-package links pin `95736c53ee151dc33a06f589481d7c06d5838204`; LGGR links pin `cfd7a26fcd4b3867f1334e9eefdf41f464832a76`. Never silently re-pin an existing row's links. New rows pin the revision the new pass actually checked, and the register states it.

11. **AuthorityEffect: None.** Nothing in a foundation pass authorizes anything. A row records; it does not certify, adopt or promote. Merging is the author's; a pass delivers one branch and one pull request, open and unmerged, and reports the PR number, head, base, file list and mergeable state read back after opening.

12. **Batch the work.** One branch, one PR per pass. Before pushing, re-pin to current main, audit the changed-file list against the intended paths (foundation document, register, this prompt, and minimally corrected source-package files only — no root files, no unrelated paths), and say plainly what was not run.

13. **Repository rules.** The repo's `AGENTS.md` binds: work in small reviewable slices; "terms" replaces "admission" in new prose (existing names stay); do not delete repository files or run cleanup sweeps; keep historical evidence and manifests unchanged; check for active builds across chats before starting Cargo or Lake and reuse a matching passing result; at most one heavy local build at a time; keep large dependency downloads outside routine verification — if a build needs one, say so and record what it stopped at rather than looping.

14. **A known rename is pending.** A separate, unapproved pass proposes renaming `atlas/ANA-090-LGGR` → `atlas/ANA-012-LGGR` and `atlas/ANA-100-CODA` → `atlas/ANA-013-CODA`. It had made no edits as of pass IV. If it has landed by pass V, re-point references as part of the census and record the re-pointing in the register; do not treat the rename itself as a pass V task.

---

## 2. Where things stand

**The foundation document** (`the_anomalon_project_foundation_question.md`) currently carries: the spine account of Aleph; the COGOPS rows C0–C8; the CODA rows D0–D10 (links pinned at `771b2ebc…`, with merged-package links at `95736c53…`); the LGGR rows L1–L9 (links pinned at `cfd7a26f…`); a checked Omega/Symbol Game lemma; and the technical notes. The LGGR section opens with the warning that *defect* names at least four different objects across the nine volumes; the CODA section's warning about *closure* is the model for it. Both warnings bind any new rows: do not merge a new family's central word across its papers without checking, at source, that it is one object.

**The register** (`CHANGE_REGISTER.md`) carries pass I (decisions C-1…C-6, W-1…W-4), pass II (II-1…II-14), pass III (dispositions of all 28 pass-I rows plus the II decisions), the 2027-01-01 CODA merge note, and pass IV (IV-1…IV-14, Task 1 dispositions, O-IV-1…O-IV-12). Read the counts paragraphs before writing yours; keep the form.

**What pass IV verified with its own runs** (Lean `leanprover/lean4:v4.35.0` throughout; full table in the register): the core-only LGGR Lean modules rebuilt (16 jobs); `LGGR.DescentAndTransport`'s documented handles `#check`ed by the package's own test (2 passed); the chord-square Lean/Rust replay byte-identical over 1,024 rows with histograms `[256, 512, 120, 136]` and `[144, 248, 104, 16]`; the Python suite in an augmented environment (425 passed, 10 failed, 4 collection errors — every failure traced to deposit material absent from the merged package); the Volume V exact replay under the pristine system interpreter (18 tests, OK). **What pass IV did not verify:** `LGGR.ObserverVisibility`, `LGGR.MathlibBridge` and `LGGR.Audit` (O-IV-2), the Volume VIII receipt replay (O-IV-4), the four release test files (O-IV-3), and the owner of Volume VII's C-13/C-14 optimality (O-IV-10). Do not cite any of those as verified.

---

## 3. Corrections and findings pass IV leaves on the record

- **One source correction:** LGGR Volume II §4.1's owner path, `experiments/ana_000_to_cog_war_asi/…` → `experiments/002_cognitive_warfare_and_asi/lean4/PairwiseGlobalObstruction.lean`, with a dated entry in `atlas/ANA-090-LGGR/paper_change_log.md` (2027-01-01). The change log's historical v1.3.2 entry keeps the old path.
- **The ANA-098 spine-link premise was stale.** The merged package has no relative `../ANA-005-LGGR/` links; Volume IX uses pinned absolute URLs (resolving at `5eb6fab6…`) and working relative links into `fm/lean/Aleph` and `dag/derivations`. Do not re-open this as a defect. The live residue is O-IV-12 (renumbered Aleph paths under the pins).
- **The merged LGGR package has no deposit structure** — no manifest, no verifier, no PDF/TeX, no `receipts/`. This is a merge-custody finding (O-IV-3…O-IV-6), not a defect in any volume's mathematics, and not a licence to build a deposit (register IV-10, WITHHELD).
- **CODA's one unchecked range:** ANA-105 calls the LGGR series "ANA-090 through ANA-093"; it runs to ANA-098 (O-IV-1). Undemonstrated as error; uncorrected.

---

## 4. Task 1 — disposition the open items that new evidence touches; carry the rest verbatim

The rule from passes III and IV stands: an item moves only on evidence that bears on it, produced in the pass that moves it. Everything else is carried forward verbatim as STILL OPEN, with its settling check. The open set at the start of pass V is:

**From passes I–III (wording is the register's; do not paraphrase the item when carrying it):**

1. **C-1(1)** — deposit identity for ANA-102 through ANA-109. Settling check: a deposit identity the author adopts, checked against the merged deposit's files. (Pass IV context: the merged LGGR package has no deposit structure at all; LGGR sets no precedent.)
2. **C-1(5)** (= II-2(b)) — custody of ANA-100's seventeen sources; `source_manifest.json` still missing. Settling check: production of the manifest or an authorial custody statement per source.
3. **C-2(1) sub-item** — the ANA-666 One link in ANA-100 is still broken; ANA-100 now has a change log to record the repair in. Settling check: repair the link, record it in `atlas/ANA-100-CODA/paper_change_log.md`, and verify the target at the pin.
4. **C-5(4)** — version-compatibility map for Q 3.1.1 / CS 1.2 / CS-Q 3.0.1. The merged paper records the versions in one table; compatibility is unchecked. (Pass IV added: LGGR declares no CODA dependency, so LGGR contributes no entries.)
5. **II-6(b)** — independent analytic replay of ANA-102's Q-T4/T5. Settling check: a replay independent of the paper's own derivation, in exact arithmetic where the claims are finite.
6. **II-10 D8(d), in part** — a mechanized numerical LP theorem for ANA-108 (FOC) and the general raw-to-repaired bridge. (The build part is repaired; this part is not.)
7. **The ANA-110 item** — whether the merged package's `Coda/Prim/Axiomatics.lean` is the same text as the external sealed derivation `dbccpage/19L57G1` at `3100c4e`; and the ledger's v2.5.1/2.5.2 passes against paper v2.10.0. Settling check: a text comparison against the sealed derivation at its pin.
8. **II-13 / W-1** — a definition of "anomalon". Withheld through four passes; the census stands at four distinct local uses in CODA and none added by LGGR. Settling check: an authorial definition, or a use in a paper that fixes the term's type and terms. Do not adopt one by accumulation.
9. **II-14 / W-2** — CODA-21 through CODA-26 as Retinue constraints on either SevenHaltGuards implementation. The author's decision; both implementations untouched.
10. **W-3** — ANA-100 §2.0's ownership table. The withholding stands; import nothing.

**From pass IV (each with its settling check in the register, §"Open items left by this pass"):** O-IV-1 (CODA's LGGR range), O-IV-2 (the unbuilt Mathlib modules and the 1,373-declaration audit claim — the cheapest item on this list to settle, and the only one that is pure verification), O-IV-3 (the missing deposit verifier), O-IV-4 (Volume VIII's receipts' home), O-IV-5 (the `generate_figures` merge collision), O-IV-6 (`scripts/build_deposit_zip.py`), O-IV-7 (Volume I §9's unexecuted protocol), O-IV-8 (PL-025-6…9), O-IV-9 (Volume IX's open ledger rows; DER-133), O-IV-10 (the CfNegativeMassFixtures owner build), O-IV-11 (the code inventory's scope), O-IV-12 (Volume IX's renumbered pins).

**Paper-level opens that live in the rows, not the register:** CODA-17 (the faithful representation) and CODA-18 (the programme obligations) in D0/D3's neighbourhood; ANA-110's S6 / PL-000-1 (reflection initiality, `[CONJECTURE, CONDITIONAL]`) in D10. A pass that touches those families re-reads the rows first.

---

## 5. Task 2 — the next family (the author names it; this prompt does not)

Pass IV's atlas census (at `cfd7a26f…`) establishes what exists. Foundation rows already cover: the Aleph spine, ANA-011-COGOPS (as COGOPS), ANA-100-CODA and ANA-090-LGGR. The atlas also holds, without foundation rows: ANA-000-ALEPH, ANA-001-OEOS, ANA-002-MOSCOW, ANA-003-WOLAND, ANA-004-SYMBOLGAME, ANA-005-OPERADS, ANA-006-EIS, ANA-007-PCIV, ANA-008-DDC, ANA-009-PRIME-ALGOS, ANA-010-NORMAL-FORMS, ANA-020-FIN-OBS-CALC, ANA-021-PROJ-OBS, ANA-030-SMPLX, ANA-200-SR-GR, ANA-300-TFQM, ANA-301-QM-FROM-CLASSICAL-ACTION, ANA-302-QM-COMPUTATION, ANA-303-QUIP-SBE-QM-TEXT, ANA-310-MUB6, ANA-311-MAJORANA, ANA-320-FSP, ANA-669-CHALMERS, ANA-670-MARK-TO-COMPUTATION, ANA-999-FRONTIER, and the 000-ANOMALON / 000-APEIRON folders.

Several orders are defensible, and the choice is the author's:

- **ANA-020-FIN-OBS-CALC and ANA-021-PROJ-OBS** are nearest the spine and the LGGR material (finite observation; projection obstruction) and would test whether the foundation's finite core is stated once or three times.
- **ANA-200-SR-GR** has fresh audit receipts from a separate 2027-01-01 pass (PR #1971 merged; the hostile review PR #1973 was open at pass IV's close), but no foundation rows; a pass there starts from another pass's receipts, which rule 9 makes the new pass re-derive or label supplied.
- **The ANA-300 series** (TFQM and its companions) is the largest unaudited mathematical family.
- **ANA-001 through ANA-010** (OEOS, MOSCOW, WOLAND, SYMBOLGAME, OPERADS, EIS, PCIV, DDC, PRIME-ALGOS, NORMAL-FORMS) are the system papers the foundation's Omega lemma already touches without rows; a pass there is a different kind of audit — implementations first, papers second — and should be commissioned as such, not folded into a paper pass.

Whichever family the author names, the pass shape is the one passes II–IV used: census first (files, paper vs ledger versions, toolchain pins, deposit-verifier status — and whether a deposit structure exists at all), read the papers in full, inspect the implementations behind every claim a row would carry (Lean declaration level: build on the package's own pin, fresh census against any stored axiom report, `#print axioms` for named declarations; Python test level: run the suites, report actual counts and verbatim failing test names, with the environment labelled pristine or augmented, with versions), cross-check against the spine, CODA and LGGR at source, write bounded rows in the family's own status vocabulary, correct demonstrated errors under rule 8, and close with the register section and the pass VI handoff in this prompt's form.

If the author names no family, pass V is Task 1 only: settle O-IV-2 (it needs a completed Mathlib cache download and one build — a large download, so say so before starting), disposition any other item that evidence in hand genuinely bears on, and write the register section recording that no new family was commissioned. Do not invent a family to have something to do.

---

## 6. Task 3 — the register section and the next handoff

Append the pass V section to `CHANGE_REGISTER.md` in the form of sections III and IV: revision checked; what the pass was asked; census; evidence table (own runs only); numbered decisions with REASON FOR / REASONS AGAINST / outcome; Task 1 dispositions; per-paper findings; corrections made (before/after); where passes I–IV were wrong, named plainly, or an explicit statement that none were found; open items left, each with its settling check; and a counts paragraph in pass III's form.

Replace this file (`NEXT_AI_PROMPT.md`) with the pass VI handoff: the standing rules of §1 verbatim in substance; the current rows (spine, C0–C8, D0–D10, L1–L9, and the new family's rows) with their pins; every STILL OPEN item with its settling check; the new pass's corrections and verification limits; and the next family named only as the atlas census then establishes it — if several orders are defensible, say so and let the author choose, as §5 does here.

Deliver one branch and one pull request against main, open and unmerged. Read the PR back (number, head, base, file list, mergeable) before reporting. The report states: the revision checked; the census; Lean receipts with the toolchain per package; Python receipts with the environment and verbatim failures; decision counts by outcome; Task 1 dispositions; source corrections; STILL OPEN items; and what was not run and remains UNVERIFIED. Never inherit a stored receipt as your own verification.

---

*Pass IV handoff written 2027-01-01. The foundation document and the register, not this prompt, are the record; if this prompt and the register disagree, the register governs and the disagreement is a finding for the next pass.*
