# Next AI prompt — foundation pass VI (family to be named by the author; see Task 2)

You are continuing a multi-pass audit of one author's research programme. Five passes are complete. Pass I audited the Aleph spine papers (experiments/009 through experiments/014) and the COGOPS papers. Pass II audited the eight CODA papers in their pre-merge packages. Pass III (2026-12-29) re-audited the merged CODA package (`atlas/ANA-013-CODA`, PR #1954, merged) and wrote foundation rows D0–D10. Pass IV (2027-01-01) audited the nine LGGR volumes in the merged package `atlas/ANA-012-LGGR` and wrote foundation rows L1–L9. Pass V (2027-01-01) was Task 1 only — no new family — and dispositioned all ten open CODA debts carried since pass III (register §V, decisions V-1–V-10) — disposition is not discharge: two conceded with their substance unexecuted, two closed as proposals pending the author's ruling, one closed by decision, and residual obligations O-V-1, O-V-3, O-V-4, O-V-5 open; it wrote no foundation rows. The durable records are the foundation document and the change register in `experiments/.anomalon_cd_woland/`. Read both in full before doing anything else; this prompt assumes them and does not repeat their contents except where a standing rule or an open item must be carried verbatim.

**Read this whole prompt before starting. Where it gives you a rule, the rule binds. Where it asks a question, the question is the author's, not yours to answer by assumption.**

---

## 1. Standing rules (unchanged from passes I–V; they bind pass VI in full)

1. **One accumulation point.** Everything the passes establish accumulates in exactly one document: `experiments/.anomalon_cd_woland/the_anomalon_project_foundation_question.md`. Do not start a second summary, digest, crosswalk or synthesis anywhere else. Other files change only under rules 8 and 9 below.

2. **No silent strengthening, no silent weakening.** A foundation row states exactly what its paper establishes, in the paper's own status vocabulary, and no more. If a claim in an earlier row turns out to be wrong — in either direction — the register says so plainly, in the pass that finds it, under the heading for where earlier passes were wrong. Pass V found two such items (the pass V prompt's expected home for the One material; pass III's conflation of the reading map's fifteen keys with the manifest's seventeen files) and recorded both in §V. Expect the same standard to be applied to pass V.

3. **Evidence classes are never upgraded and never translated.** `Computed fixture` does not become `theorem`. A Lean proof of a finite instance does not become a proof of the general claim the instance illustrates. One paper's status vocabulary is never rendered in another's: LGGR Volume I's *Finite theorem / Conditional theorem / Computed fixture / Empirical hypothesis*, Volume III's `[PROVEN]` / `[WORKED EXAMPLE]` / `[DEFINITION]`, Volume V's PROVEN-MECHANIZED / FINITE COMPUTATION / PROVED IN PROSE, Volume VII's LEAN4_PROOF / LEAN_ARITHMETIC / EXACT_CERTIFICATE_PYTHON and CODA's own vocabularies all stay as their papers print them.

4. **Authority follows a checker, never the shape of a record.** A caller-asserted field, a stored label, a sealed or minted assertion, a hash, and a count of keys are not verification. Where a paper's checker counts keys instead of values, or takes a conclusion as a supplied field, the row names the pattern. Pass IV found the pattern in LGGR Volume II (governance flags as supplied assertions), Volume III (a `schema_validated` label settable without trace evidence; `evidence_backed` always `false`), Volume IV (a criterion that is the unfolding of a definition) and Volume VII (supplied optimum values in C-13/C-14) — in every case the paper itself discloses it. Assume the next family discloses its own; look.

5. **Supplied values stay labelled supplied.** A value, histogram, census count or receipt that a paper or a stored file asserts and you did not recompute is reported as supplied, with its source. Pass V's verified set is listed in §4; everything else — including the stored LGGR audit claim of 1,373 declarations (O-IV-2) — is supplied, not verified, until a pass runs the check named in the register.

6. **Frozen deposits are frozen.** PDFs, TeX sources, checksum manifests and deposited receipts are never regenerated, re-rendered or "repaired". If a source has moved on from its deposit, that divergence is a finding to record, not a defect to fix. The merged LGGR package contains no deposit structure at all (pass IV census); do not create one for it. ANA-100's `source_manifest.json` is likewise never to be fabricated: pass V conceded its restoration (register V-2) and recorded a custody statement instead.

7. **No second owners, no shims.** Do not create a parallel module, file or vocabulary that duplicates an existing owner. `fm/lean/Aleph` is cited evidence: read it, never modify it in a foundation pass. If a claim needs a new owner, that is a separate commission, not a pass task.

8. **Source corrections: demonstrated errors only, minimal, with a dated change-log entry.** Where your audit demonstrates an error in a paper itself — a statement false at the revision you checked, a path that does not exist, a count that does not reproduce — correct it minimally in the paper and add a dated entry to that package's `paper_change_log.md`, recording before and after in the register. Historical change-log entries are never rewritten. Where an error is suspected but not demonstrated, open an item with the check that would settle it and change nothing. Pass IV made one correction under this rule (LGGR Volume II §4.1; IV-11) and pass V one (the ANA-666 One link in CODA §2.0; V-3).

9. **The register is the record.** Every proposed change to the foundation document is a numbered decision in a new pass section of `experiments/.anomalon_cd_woland/CHANGE_REGISTER.md`, with REASON FOR, REASONS AGAINST (each a checkable statement, each carrying a disposition) and an outcome: ADOPTED, ADOPTED (narrowed), or WITHHELD. Sections I–V and the 2027-01-01 CODA merge note are preserved untouched. The new section states the exact revision checked, an evidence table of what was actually run (command, environment, result — never a stored receipt inherited as your own), per-paper findings, corrections, where earlier passes were wrong, and a counts paragraph in pass III's form.

10. **Links pin the revision checked.** Foundation links into CODA pin `771b2ebc224ea4cc260999410208d853e473ddef` (per-paper folders) and the merged-package links pin `95736c53ee151dc33a06f589481d7c06d5838204`; LGGR links pin `cfd7a26fcd4b3867f1334e9eefdf41f464832a76`; pass V's CODA work pins `654e078417ba9f83a913f76d885a823ca5e87e06` and its LGGR reference pin is `89be13918e0ada6f723a54bba72b9b1983a52cc0`. Never silently re-pin an existing row's links. New rows pin the revision the new pass actually checked, and the register states it.

11. **AuthorityEffect: None.** Nothing in a foundation pass authorizes anything. A row records; it does not certify, adopt or promote. Merging is the author's; a pass delivers one branch and one pull request, open and unmerged, and reports the PR number, head, base, file list and mergeable state read back after opening.

12. **Batch the work.** One branch, one PR per pass. Before pushing, re-pin to current main, audit the changed-file list against the intended paths (foundation document, register, this prompt, and minimally corrected source-package files only — no root files, no unrelated paths), and say plainly what was not run.

13. **Repository rules.** The repo's `AGENTS.md` binds: work in small reviewable slices; "terms" replaces "admission" in new prose (existing names stay); do not delete repository files or run cleanup sweeps; keep historical evidence and manifests unchanged; check for active builds across chats before starting Cargo or Lake and reuse a matching passing result; at most one heavy local build at a time; keep large dependency downloads outside routine verification — if a build needs one, say so and record what it stopped at rather than looping.

14. **The rename has landed.** `atlas/ANA-090-LGGR` is now `atlas/ANA-012-LGGR` and `atlas/ANA-100-CODA` is now `atlas/ANA-013-CODA` (PR #2006, merged 2027-01-01). Historical identifiers and provenance strings (e.g. the ANA-090-LGGR-I custody-provenance identifiers) are historical record and stay as they are; only live paths use the new names.

---

## 2. Where things stand

**The foundation document** (`the_anomalon_project_foundation_question.md`) currently carries: the spine account of Aleph; the COGOPS rows C0–C8; the CODA rows D0–D10 (links pinned at `771b2ebc…`, with merged-package links at `95736c53…`); the LGGR rows L1–L9 (links pinned at `cfd7a26f…`); a checked Omega/Symbol Game lemma; and the technical notes. Pass V changed nothing in it. The LGGR section opens with the warning that *defect* names at least four different objects across the nine volumes; the CODA section's warning about *closure* is the model for it. Both warnings bind any new rows: do not merge a new family's central word across its papers without checking, at source, that it is one object.

**The register** (`CHANGE_REGISTER.md`) carries pass I (decisions C-1…C-6, W-1…W-4), pass II (II-1…II-14), pass III (dispositions of all 28 pass-I rows plus the II decisions), the 2027-01-01 CODA merge note, pass IV (IV-1…IV-14, Task 1 dispositions, O-IV-1…O-IV-12), and pass V (V-1…V-10, the ten-debt dispositions, O-V-1…O-V-2). Read the counts paragraphs before writing yours; keep the form.

**The ten CODA debts are dispositioned — not uniformly discharged.** Pass V's dispositions (register §V): C-1(1) CONCEDED (the file-level comparison is not executable — the packages record no DOIs of their own, ANA-104's reserved DOI excepted; three deposits located but downloads stopped at Zenodo's 429; the reconciliation is at V-1 and the residue is O-V-5); C-1(5) REPAIRED — by evidence (V-2: the manifest and the three archived transcripts restored byte-identically from this repository's own history at `6a5de225e`, 17/17 byte-verified; the custody statement is recorded at V-2); C-2(1) sub-item REPAIRED (the §2.0 One link now points at ANA-000-ALEPH Part I); C-5(4) REPAIRED (the version map at V-4: no declared compatibility relation for any pair; LGGR contributes no entries); II-6(b) REPAIRED (the exact replay passes 66/66, fence recorded); II-10 D8(d) CONCEDED (the covering Lean draft modules exist — a parallel run's, one with a two-line import defect at v4.35.0, repair recorded at V-6 — but no build completed in any of pass V's four windows; the Python certificate was verified, 18 passed; settling check O-V-1); the ANA-110 item REPAIRED in the ledger part (declaration-name census executed at the sealed pin — no declaration-name correspondence identified; structural, definitional and theorem-level equivalence untested; the ledger stands against v2.5.1/v2.5.2, not re-issued); II-13/W-1 CLOSED as PROPOSED — AUTHOR ADOPTION PENDING (the text is at V-8; it is not adopted and the foundation document does not carry it); II-14/W-2 CLOSED as PROPOSED — AUTHOR ADOPTION PENDING (both implementations located and matrixed at V-9; the Python side run, 6 passed; the Rust side not run); W-3 CLOSED-BY-DECISION (the §2.0 ownership table stays in ANA-100; nothing imported). **Two proposals await the author's ruling** — the "anomalon" definition (V-8) and the CODA-21–26 adoption text (V-9). A pass does not adopt either by accumulation; if the author has ruled by pass VI, record the ruling in §VI and make exactly the foundation change the ruling names, no more.

**What pass V verified with its own runs** (full table in register §V): the merged verifier's exit 1 on the absent manifest (both runs); the failed CODA restoration routes (connector 404; unauthenticated git failure); the One link target at source; the item 7 declaration censuses and the empty intersections at the sealed pin; the item 4 map inputs; the item 5 exact replay (66/66). **What pass V did not verify:** the Zenodo deposit files themselves (0 hashed; V-1); the Rust SevenHaltGuards run (located, not run; V-9); any Lean build of the CODA package (four windows, none completed; V-6). Do not cite any of those as verified.

---

## 3. Corrections and findings pass V leaves on the record

- **One source correction:** CODA §2.0's One link, `../ANA-666-ONE/paper.md` → `../ANA-000-ALEPH/paper.md#part-i-core-boundary`, with dated entries in `atlas/ANA-013-CODA/paper_change_log.md` (2027-01-01) covering the link (V-3), the custody statement (V-2) and the ANA-110 reconciliation (V-7).
- **The ANA-110 ledger is not re-issued against v2.10.0.** Its rows read against v2.5.1/v2.5.2 except where a row cites a later version explicitly (V-7). A re-issue is a new pass over every ANA-110 row, not a reconciliation; do not treat the reconciliation as one.
- **The merged CODA text is not the sealed derivation.** `Coda/Prim/Axiomatics.lean` shares zero declaration names with `dbccpage/19L57G1@3100c4e` (V-7); the correspondence is subject-matter only. Do not cite the sealed derivation as the in-tree text's origin.
- **Pass III's C-1(5) paragraph conflated two sets** (the reading map's fifteen keys vs the manifest's seventeen files); §V corrects it. The underlying custody findings stand.
- **CODA's one unchecked range** (from pass IV, still open): ANA-105 calls the LGGR series "ANA-090 through ANA-093"; it runs to ANA-098 (O-IV-1). Undemonstrated as error; uncorrected.

---

## 4. Task 1 — disposition the open items that new evidence touches; carry the rest verbatim

The rule from passes III–V stands: an item moves only on evidence that bears on it, produced in the pass that moves it. Everything else is carried forward verbatim as STILL OPEN, with its settling check. The ten pass-III CODA debts are dispositioned (§2); the open set at the start of pass VI is:

**From pass IV (each with its settling check in the register, §"Open items left by this pass"):** O-IV-1 (CODA's LGGR range), O-IV-2 (the unbuilt Mathlib modules and the 1,373-declaration audit claim — the cheapest item on this list to settle, and the only one that is pure verification), O-IV-3 (the missing deposit verifier), O-IV-4 (Volume VIII's receipts' home), O-IV-5 (the `generate_figures` merge collision), O-IV-6 (`scripts/build_deposit_zip.py`), O-IV-7 (Volume I §9's unexecuted protocol), O-IV-8 (PL-025-6…9), O-IV-9 (Volume IX's open ledger rows; DER-133), O-IV-10 (the CfNegativeMassFixtures owner build), O-IV-11 (the code inventory's scope), O-IV-12 (Volume IX's renumbered pins).

**From pass V:** O-V-1 (the FOC-T2 Lean mechanization; settling check in §V — build `Coda.Foc.LPDuality` with the V-6 import repair and `Coda.Foc.RawRepairedBridge` in a free window); O-V-3 (`verify_package.py` still cannot complete: the merged package has no `jupyter_notebooks/` directory; settling check in register §V); O-V-4 (`test_current_claims_custody_and_local_proof_scopes` fails at the claims stage, `KeyError: 'CODA-01'` in `build_claim_index.py`; settling check in §V); O-V-5 (the file-level deposit-identity comparison for ANA-102–ANA-109; settling check in §V — needs a non-rate-limited Zenodo session and, for four papers, first establishing that a deposit exists).

**Awaiting the author (not pass work):** the V-8 definition of "anomalon" and the V-9 CODA-21–26 adoption text, both PROPOSED — AUTHOR ADOPTION PENDING. Record a ruling if one exists; do not manufacture one.

**Paper-level opens that live in the rows, not the register:** CODA-17 (the faithful representation) and CODA-18 (the programme obligations) in D0/D3's neighbourhood; ANA-110's S6 / PL-000-1 (reflection initiality, `[CONJECTURE, CONDITIONAL]`) in D10. A pass that touches those families re-reads the rows first.

---

## 5. Task 2 — the next family (the author names it; this prompt does not)

Pass IV's atlas census (at `cfd7a26f…`) establishes what exists. Foundation rows already cover: the Aleph spine, ANA-011-COGOPS (as COGOPS), ANA-013-CODA and ANA-012-LGGR. The atlas also holds, without foundation rows: ANA-000-ALEPH, ANA-001-OEOS, ANA-002-MOSCOW, ANA-003-WOLAND, ANA-004-SYMBOLGAME, ANA-005-OPERADS, ANA-006-EIS, ANA-007-PCIV, ANA-008-DDC, ANA-009-PRIME-ALGOS, ANA-010-NORMAL-FORMS, ANA-020-FIN-OBS-CALC, ANA-021-PROJ-OBS, ANA-030-SMPLX, ANA-200-SR-GR, ANA-300-TFQM, ANA-301-QM-FROM-CLASSICAL-ACTION, ANA-302-QM-COMPUTATION, ANA-303-QUIP-SBE-QM-TEXT, ANA-310-MUB6, ANA-311-MAJORANA, ANA-320-FSP, ANA-669-CHALMERS, ANA-670-MARK-TO-COMPUTATION, ANA-999-FRONTIER, and the 000-ANOMALON / 000-APEIRON folders.

Several orders are defensible, and the choice is the author's:

- **ANA-020-FIN-OBS-CALC and ANA-021-PROJ-OBS** are nearest the spine and the LGGR material (finite observation; projection obstruction) and would test whether the foundation's finite core is stated once or three times.
- **ANA-200-SR-GR** has fresh audit receipts from a separate 2027-01-01 pass (PR #1971 merged; the hostile review PR #1973 was open at pass IV's close), but no foundation rows; a pass there starts from another pass's receipts, which rule 9 makes the new pass re-derive or label supplied.
- **The ANA-300 series** (TFQM and its companions) is the largest unaudited mathematical family.
- **The ANA-001 through ANA-010** (OEOS, MOSCOW, WOLAND, SYMBOLGAME, OPERADS, EIS, PCIV, DDC, PRIME-ALGOS, NORMAL-FORMS) are the system papers the foundation's Omega lemma already touches without rows; a pass there is a different kind of audit — implementations first, papers second — and should be commissioned as such, not folded into a paper pass.

Whichever family the author names, the pass shape is the one passes II–IV used: census first (files, paper vs ledger versions, toolchain pins, deposit-verifier status — and whether a deposit structure exists at all), read the papers in full, inspect the implementations behind every claim a row would carry (Lean declaration level: build on the package's own pin, fresh census against any stored axiom report, `#print axioms` for named declarations; Python test level: run the suites, report actual counts and verbatim failing test names, with the environment labelled pristine or augmented, with versions), cross-check against the spine, CODA and LGGR at source, write bounded rows in the family's own status vocabulary, correct demonstrated errors under rule 8, and close with the register section and the pass VII handoff in this prompt's form.

If the author names no family, pass VI is Task 1 only: settle O-IV-2 (it needs a completed Mathlib cache download and one build — a large download, so say so before starting), disposition any other item that evidence in hand genuinely bears on, and write the register section recording that no new family was commissioned. Do not invent a family to have something to do.

---

## 6. Task 3 — the register section and the next handoff

Append the pass VI section to `CHANGE_REGISTER.md` in the form of sections III–V: revision checked; what the pass was asked; census; evidence table (own runs only); numbered decisions with REASON FOR / REASONS AGAINST / outcome; Task 1 dispositions; per-paper findings; corrections made (before/after); where passes I–V were wrong, named plainly, or an explicit statement that none were found; open items left, each with its settling check; and a counts paragraph in pass III's form.

Replace this file (`NEXT_AI_PROMPT.md`) with the pass VII handoff: the standing rules of §1 verbatim in substance; the current rows (spine, C0–C8, D0–D10, L1–L9, and the new family's rows) with their pins; every STILL OPEN item with its settling check; the new pass's corrections and verification limits; and the next family named only as the atlas census then establishes it — if several orders are defensible, say so and let the author choose, as §5 does here.

Deliver one branch and one pull request against main, open and unmerged. Read the PR back (number, head, base, file list, mergeable) before reporting. The report states: the revision checked; the census; Lean receipts with the toolchain per package; Python receipts with the environment and verbatim failures; decision counts by outcome; Task 1 dispositions; source corrections; STILL OPEN items; and what was not run and remains UNVERIFIED. Never inherit a stored receipt as your own verification.

---

*Pass V handoff written 2027-01-01. The foundation document and the register, not this prompt, are the record; if this prompt and the register disagree, the register governs and the disagreement is a finding for the next pass.*
