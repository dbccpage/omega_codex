## Rename, 2027-01-01

This package was renamed from `atlas/ANA-100-CODA` to `atlas/ANA-013-CODA`
on 2027-01-01, and references to the folder were updated across the
repository. The paper, its claim ledger, and the consolidated contents
(ANA-101 to ANA-110, folded in below) are unchanged.

## Consolidation, 2027-01-01

ANA-101 to ANA-110 were folded into ANA-100: one paper, one claim ledger, one change log, one Lean package (`lean4/`) and one code folder (`code/`). Duplicate Lean declarations, shared Python modules, the repeated architecture section and the GTLA monograph copy were removed. The older entries follow.

## 2027-01-01 — foundation pass V: ANA-666 One link repaired (register C-2(1) sub-item)

AuthorityEffect: None.

§2.0's citation of ANA-666 One pointed at `../ANA-666-ONE/paper.md`, a path that does not exist in this tree. The One material now lives in `atlas/ANA-000-ALEPH/paper.md`, Part I: Core Boundary ("The saying": "Nothing further follows."; "Why nothing follows from the saying"), verified at revision `1adba5bc4bbd91b3eb69fdf3c695acff1ca31bfb` by the first pass V run and re-verified by the pass V finisher at `654e078417ba9f83a913f76d885a823ca5e87e06` (Part I heading at line 378, "Nothing further follows." at line 397, "The saying" at line 403, "Why nothing follows from the saying" at line 535 of that file at the finisher's revision). The quotation in §2.0 was checked against that text and is accurate; only the link target changed: `../ANA-666-ONE/paper.md` → `../ANA-000-ALEPH/paper.md#part-i-core-boundary`. No other text changed. (The pass V prompt had expected the One material at `atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/`; that folder does not exist on current main. ANA-000-ALEPH is the correct home.)

## 2027-01-01 — foundation pass V: seventeen-source custody restored (register C-1(5) / II-2(b))

AuthorityEffect: None.

`source_manifest.json` and `docs/source_archive/` are restored to this package, byte-identical, from this repository's own history: commit `6a5de225e` ("add ANA-100-CODA through ANA-109-CODA-GTLA paper packages"), pre-merge path `atlas/papers/000_anomalon_cosmos/ANA-100-CODA/`. Restored files: `source_manifest.json` (15,580 bytes; seventeen preserved sources, baseline commit `d435c7f86d2896b1b738d45abd7f47a690dcd388`) and `docs/source_archive/` (`coda_discipline_core.py.txt`, `test_coda_discipline.py.txt`, `coda_discipline.lean.txt`, `README.md`). The restoration is a recovery of the author's own files from the author's own repository — nothing was regenerated or re-rendered. Verification (foundation pass V, finisher's own runs): all seventeen manifest entries byte-verified against the preserved files at `6a5de225e` (17/17, bytes and SHA-256); the fourteen diagram entries also byte-verified against this package's current `images/` (14/14 — the diagrams were never lost; only the manifest, the archive folder and its three transcripts were). With the files restored, `code/verify_package.py`'s custody stage (`source_custody`) passes on this tree; the package's custody tests pass (9 passed in an augmented environment: the eight `test_source_custody_rejects_tampering` kinds and `test_immutable_original_is_checked_independently_of_active_code`). The verifier still does not run to completion: after custody it fails on the absent `jupyter_notebooks/` directory — a separate gap, recorded as foundation register item O-V-3, not part of this custody repair. The external restoration routes were attempted first, by both pass V runs, and remain closed: the GitHub connector returns 404 for `dbccpage/CODA`, and unauthenticated public git access fails (repository private or absent). The external custody object named in §2.0 remains `dbccpage/CODA@4c5c8dc5b3d974841aa47ac9789733b6834cbd66:coda_atlas/F004_papers/000_coda/`; it was not reachable and was not used. Full record: foundation CHANGE_REGISTER §V, decision V-2.

## Contents

- [Overview](#overview)
- [Primitive axiomatics](#part-prim)
- [FOC](#part-foc)
- [CODA-MUR](#part-mur)
- [CODA-CS](#part-cs)
- [CODA-CS-Q](#part-csq)
- [CODA-Q](#part-q)
- [CODA-A](#part-a)
- [CODA-OR](#part-or)
- [CODA-FDA](#part-fda)
- [CODA-GTLA](#part-gtla)

<a id="overview"></a>

## 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

Witnessed difference is separately supplied. The several meanings of obstruction are listed apart. Policy 8.7 is a historical commitment. Proposition 9.1 was not changed. The two seven-guard records stay distinct.

## 2026-09-28 — release candidate 2.0.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

# Change log — CODA

## 2026-09-27 — custody and claim-map correction

The present source inventory is seventeen local byte-verified historical files
and twenty-two externally pinned tracked inputs. Recovered three original
discipline blobs from the recorded Git commit into `docs/source_archive/`;
maintained implementations are derivatives. The earlier claims below that all
45 sources, five root manuscripts, and six ignored logs remain locally archived
are historical assertions superseded by this corrected inventory. The six
ignored logs are unavailable. Supplemental claim maps now derive from the
current ledger and preserve prose, finite, policy, external, and OPEN statuses.


## 2026-09-27 — Integrated remaining September 23 suggestions

Restated CODA-21, CODA-22, and CODA-26 as evidence-derived policy requirements. Named FDA g₁–g₇ for the selected terminal and kept external grants separate. No implementation enforcement or undecidability decision procedure is claimed.

The former top-level update-suggestions document is retired after its remaining
actions were incorporated into the maintained package sources. Prior applied
A-T8/A-T9, FDA-T9–T12, and OR-T9/T10 revisions remain in their existing logs.
This integration is not a publication-readiness verdict.

**Paper key:** `coda_atlas/F005_coda/coda`


## 2026-09-23 — CODA-24 and CODA-25 prose (external review)

§8.4 prose for CODA-24 and CODA-25 read as a description of an implementation. The only implementation in the tree contradicted it: its budget was checked only between layers, and its register was in memory and erasable. The two sentences are withdrawn in place and restated as requirements. CODA-25 no longer says "immutable" or "permanent": the `apps/coda` register is an append-only file, persistent but deletable. Both claims stay DECLARED_POLICY, so `claim_index.json` does not change. `SHA256SUMS` and `MANIFEST.sha256` were regenerated from the committed (LF) blobs; they were already stale for nine files before this entry.

## v2.0.0 (2026-09-19) — one manuscript and a reproducible finite companion

The requested source folder contained a v1.1 design-paper header, an older
v0.2.x changelog history, a separate foundational manuscript/ledger, a
discipline companion, recovery records, and diagrams. This edition resolves
that multiple-manuscript surface into one active `paper.md` and one active
`paper_claim_ledger.md`. The 2.0.0 version marks consolidation; it is not an
assertion that the research programme's open constructions are finished.

- Rewrote the paper as a connected exposition: witnessed difference;
  observation and image descent; repair scopes and ties; finite obstruction
  calculus; transport and gluing; finite shadows and continuum queries;
  evidence and grants; residuals and the eight component interfaces.
- Kept the author-fixed name **Calculus of Obstruction, Descent, and
  Authority**. Treated GTLA as the authority architecture over eight
  components, and scoped the inherited Universal/Omniversal names.
- Added explicit elementary proofs and a local Lean root. The prior
  statement that the paper “proves nothing” is superseded for this edition;
  no new physical derivation or global completion is asserted.
- Separated witnessed difference, detector/quotient data, residual vectors,
  scalar defects, mathematical admissibility, and permission records.
  Replaced unqualified “neither can select” and “no clock anywhere” wording
  with the stated regimes and declared interface.
- Proved image factorization only on the realized image, recorded classical
  selection, and included the empty-domain/off-image boundary. Search
  exhaustion stays relative to the full declared repair menu; partial
  searches withhold both exhaustion and minimum claims.
- Added exact rational examples, independent primal/dual checks, the
  contradictory parity triangle, the affine quadrature formulas, and a
  three-sample polynomial collision whose integrals differ by 1/84.
- Corrected the integral interpretation: pre-repair quadrature error is not
  a surviving FOC obstruction when an exact repair is in the full menu.
- **WITHDRAWN for the inherited candidate:** its point-span implementation
  is faithful on Z2. Distinct arrows have identical span data, although its
  checker reports success by comparing dictionary keys. The source is
  preserved unchanged; the counterexample executes it. CD-12's general
  faithful-functor target remains OPEN. Its existing cost lemmas do not
  establish category or functor laws.
- Reconciled all 48 incoming ledger entries: 31 DES, three FDN, and fourteen
  CD. Dated census/build statements remain historical, and every research
  target remains recoverable. No sibling proof status or post-tag PR state
  was refreshed by this consolidation.
- Added root `code/`, `lean4/`, `jupyter_notebooks/`, and current generated
  figures in `images/`, with a package README and replay instructions.
  The two former root manuscript/ledger alternatives now point to the
  authoritative files. The discipline subtree and fourteen older SVGs are
  explicitly historical inputs.
- Captured all 39 tracked input files at Git baseline
  `d435c7f86d2896b1b738d45abd7f47a690dcd388` in `source_manifest.json`.
  Archived the five replaced root documents byte for byte before editing.
  Original recovery notes, discipline sources, and older images retain
  their original bytes. The earlier historical entries below are unchanged.
- The final filesystem census also found six pre-existing ignored
  `recovery/lean_build/build_*.log` files. Preserved byte-identical `.txt`
  copies in the source archive, extending the substantive input manifest to
  45 files. Corrected this edition's initial “logs absent” wording: the logs
  are present locally but were not committed with the historical report;
  scratch-source reconstruction is still absent. Logged success, failure,
  mixed component results, and an empty bridge log remain distinguished in
  `docs/historical_build_logs.md`. This custody repair is not a rebuild.
- Added package-local Git attributes for raw historical files whose exact
  hashes include CRLF line endings. Their content is not rewritten; the
  attributes prevent later Git normalization from changing preserved source
  bytes. Raw source copies use binary diff presentation, while current
  authored documentation remains ordinary LF text.

The [validation record](docs/validation.md) gives current commands and
results. Hash and structural checks are evidence of package consistency;
they do not confer scientific or operational authority. This local assembly
does not claim a PDF release, repository-wide proof audit, catalog admission,
Zenodo deposit, or publication.

## Historical entries retained from the incoming changelog

The incoming changelog contains a repeated v0.2.1 entry dated 2026-09-07
after v0.2.3, while the incoming manuscript header says v1.1. These labels
are preserved as history instead of silently renumbered. Their moving-ref
citations and later in-place withdrawals are historical text, not the
current paper's citation policy.

## v0.1 (2026-09-01) — first assembly

- Written from six recovery notes produced the same day by reading agents over the original series in `F004_papers/000_coda/` and `F005_coda/{discipline,integral,planning}`, plus a census of `CODA/lean4/original_lean_20260809` against the 17 claim ledgers. The notes are filed under `recovery/` and are the evidence for every census sentence.
- Root: two primitive-difference objects (primer, witnessed irreflexive relation) with the conditional bridge; the corpus-wide drift of naming the residual as origin recorded per seat.
- Three ingredients and two rules cited to the sealed tree at 19L57G1 `main` `470eec3`; presence at tag `3100c4e` left OPEN (DES-20).
- Operation table (15 operations × 4 levels), ten laws with per-row evidence status, three schematics, a per-seat census, a priced queue of ten items.
- Sources whose Lean is lost (GT001–GT004 support modules) are recorded as lost, not smoothed; the one declared axiom in the dump is named for retirement as foundation.
- Not registered in `atlas_catalog.yaml` or `source_disposition.yaml`: registration is the author's act (queue item 10).
- Not committed by the instrument: commits in this repository are the author's.

Known defects of this version: the recovery notes quote `file:line` positions as of 2026-09-01 and are not commit-pinned (the CODA checkout's HEAD was not recorded by the agents, whose git calls were refused under worktree isolation). The census script `cited_scan.py`, its output `cited_scan.tsv`, the four scratch lakefiles, and the six build logs are filed under `recovery/lean_build/`; the scratch package copies themselves (the renamed `.lean` sources) were not filed, so re-running a build means re-copying the dump's files under their import stems as the lakefiles list them.

## v0.2 (2026-09-04) — sections 7 and 8 ported from the instrument's review of 19L57G1

- §7, *Limitations and targets of the derivation side*: ten current limitations with where each bites (L1–L10); ten nearest targets, each carried by a named rung (N1–N10: the two parallel prompts of `_ooutwire/parallel_tracks_20260904/`, rung one's pending R1-X, the operator packet's rungs four to eight, the seed's Challenges 3 and 5); nine elusive targets with their blockers (D1–D9).
- §8, *Symbols for the primitives, and the pre-mathematics they are the bottom of*: seventeen proposed symbols with class and location; the ladder L0–L9 tagged forced / definable / realization / conjecture / not yet, each tag citing its theorem or receipt; the correspondence table placing the primitives of homotopy type theory, higher category theory, and homological algebra at a level with a tag; the claim and the refusal stated in §8.4.
- The former §7 is now §9 (*Non-claims and the queue*), unchanged in content; DES-20, DES-21, DES-24 updated to cite §9; DES-25 to DES-31 added; version v0.2; a §0 sentence records the addition.
- Citations in the new sections are to 19L57G1 `main` `3f445712` (2026-09-04) and to merged pull requests #122–#132 and the open #133, not to the tag, because the cited names post-date it; DES-31 records the tag question.
- The operator packet the targets cite was copied into `_ooutwire/operator_packet_twelve_rungs_20260903.md` so the citation resolves inside this repository.
- Not registered; not committed by the instrument: both remain the author's acts (queue item 10).

## v0.2.1 (2026-09-04) — one citation corrected

- §7.1 L1 and §7.2 N5 cited `research/natural_sections/receipts/budget_meter.json` for the depth-indexed sequence of counts. That was wrong: the sequence is the cycle rank of the move graph in `research/path_dependent_cost` (PR #132), 0 / 22 / 378 at depths one to three, stated in its `STATUS.md` lines 74–76 and 111 and carried in its receipt as `cycle_rank`; the budget meter's `378` is a step count. Both rows now cite the right tree. The withdrawn wording stands here as the record.
- The operator packet the targets cite was merged into `_ooutwire/19L57G1_as_a_mathematics_20260904.md` as its Part III (with the same correction applied to rung five); §7.2 and DES-26 now point there. The standalone packet file and the primitives crosstab are withdrawn by that merge.
- Later the same day the merged file was admitted to the atlas as book `EA:004.000.000` at `coda_atlas/F004_papers/000_coda/19l57g1_as_a_mathematics/paper.md`; §7.2 and DES-26 now cite that path.

## v0.2.2 (2026-09-04) — committed and registered

- Committed to `dbccpage/CODA` on the branch of pull request #193, alongside the paper it now cites (`EA:004.000.000`), and registered in `atlas_catalog.yaml` as book `EA:004.000.001` (`F004.S000.B001`, name `design`, lifecycle `scaffold`) with one `catalog_reconciliation` row in `source_disposition.yaml`. Queue item 10 of §9 is therefore done for this paper; the other `000_coda` books remain uncatalogued.
- The six Lean build logs under `recovery/lean_build/` (`build_*.log`) are excluded from the commit by the repository's own `.gitignore` rule for `*.log` and remain a local holding; the census script, its TSV output, and the four scratch lakefiles are committed. DES-16 therefore rests on the TSV and the recovery note, not on committed logs, until the author decides whether to admit them under another name.
- No content change to §0–§9.

## v0.2.3 (2026-09-04) — exact-source and scope repair during PR #193 review

- WITHDRAWN: the v0.2.2 Atlas registration. The catalog contract requires every registered book to carry an active, author-assigned L1 producing component. Neither new paper has that assignment, and a reviewer may not invent it. The two papers remain filed under `F004_papers`; their catalog and source-reconciliation rows are removed until the author assigns a producer or amends the contract.
- WITHDRAWN: the claim that equivariant evaluation proves that authored admission is the only possible authorization bypass, and the gloss of `priced_bridge_oriented` as “cost relocated, never eliminated.” The cited theorems establish nonselection only in their declared symmetric regime; `priced_bridge_oriented` proves that its named bridge state is changed by the swap. CODA's handed-authorization rule remains a declared policy.
- WITHDRAWN: the universal reading of the interpreter construction. The committed 19L57G1 receipt says that its finite non-exhaustion result does not establish a self-interpretation impossibility.
- The twelve Beginning and No Self-Authorization names used by the design were verified at `sealed-derivation-v1` (`3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`). Post-tag research citations now use immutable merge commits; open PR #133 is pinned to head `5ec50249b08959b32f96c0504fd6dbceb046fa8a`.
- WITHDRAWN: N1 and N2 were described as frozen prompt files under `_ooutwire/parallel_tracks_20260904/`. Those files are not committed in this pull request. The two rows remain proposals and prompt custody is OPEN.
- DES-16 is narrowed to a historical build report: the ignored logs and reconstructed source copies are absent, so this pull request cannot replay the reported builds. The filed scanner is now repository-relative, requires an exact sealed-tag worktree, emits no machine-specific paths, and remains only a declaration-location census.

## v0.2.1 (2026-09-07) — the estate this paper was read from was removed

 No claim is added, upgraded, or withdrawn here.

PR #224 review removed `coda_atlas/F004_papers/000_coda/`, the duplicate estate
PR #224 had copied to `coda_atlas/F005_coda/` without deleting. Exact custody for
every file it held, including `beginning/` and `no_self_authorization/`, which have
no counterpart in the surviving home:

```text
git:dbccpage/CODA@4c5c8dc5b3d974841aa47ac9789733b6834cbd66:coda_atlas/F004_papers/000_coda/
```

Two live pointers were re-resolved: §7.2's Part III citation in the paper and
DES-26's evidence column in the claim ledger, both to
`coda_atlas/F005_coda/19l57g1_as_a_mathematics/paper.md`.

The dated entries above and the six notes under `recovery/` are **not** repointed.
They record where each quotation was read on 2026-09-01, with `file:line`. Rewriting
them to today's tree would falsify that record; the custody pointer above is how they
resolve. The NSA rows of `recovery/fda_foc_nsa.md` resolve only through it.

## v0.2.4 (2026-09-11) — the cited operator report relocated out of CODA to genesis

The report *19L57G1, read as a mathematics of its own*
(`coda_atlas/F005_coda/genesis_theory/`, formerly `19l57g1_as_a_mathematics`) was
**relocated out of the atlas** to the external Genesis hub at
`genesis/genesis_theory/`, and its three files removed here. It never held an
Atlas registration — withdrawn in its own v1.1 during the PR #193 review (no
author-assigned L1 producing component) — so `atlas_catalog.yaml` is unchanged.

Two live pointers were re-resolved to the new external home: §7.2's Part III
citation in the paper and DES-26's evidence column in the claim ledger, both now
`genesis/genesis_theory/paper.md`. A CODA claim citing an external, non-git path
is weaker provenance than an in-repo path; that is recorded here, not hidden.

The paper header is now v0.2.4 (it still said v0.2.3). GTOC/GTLA §0a: the public
design paper no longer carries an `AuthorityEffect` stamp; it states that this
design paper does not mint authority. This change log and the claim ledger keep
the internal stamp.

The dated entries above, the six `recovery/` notes, and the historical embeds in
`foundations/reconstruction_v1/legacy_dispositions.json` are **not** repointed —
rewriting them would falsify where each quotation was read.

## v0.2.5 (2026-09-13) — package directory and core files renamed to coda

The monograph package directory `coda_atlas/F005_coda/design/` was renamed to
`coda_atlas/F005_coda/coda/`, aligning with the core monograph series naming
standard. The core files were renamed to `paper.md`, `paper_change_log.md`, and
`paper_claim_ledger.md`.

<a id="part-prim"></a>

## Primitive axiomatics (was ANA-110)

### 2026-12-28 — CODA pass III return audit record

AuthorityEffect: None. No paper, ledger, or code text was changed by this entry; it records audit findings against the current tree.

- The Lean modules cited as package-local in `docs/lean_claim_map.md` and in this package's ledger (`lean4/Coda/Prim/TriangleReplay.lean`, `KappaWellDefined.lean`, `ExactSequence.lean`, `ClosureRatioBound.lean`, `ObserverPassivity.lean`, `ObserverFamilyPoset.lean`, `GrammarBound.lean`, `ConstructorIncrement.lean`, `Core.lean`) are absent from this repository tree: the package has no `lean4/` directory and no `.lean` file exists anywhere in it. The claim map's statement that they "compile under Lake with zero errors" is therefore UNVERIFIED in this repository. The map's anchor is the external sealed derivation `sealed-derivation-v1` (`3100c4e`, 2026-08-17); locating and verifying the modules there, or correcting the citations, remains open.
- Version skew: `paper.md` is v2.10.0 Pre-Print, while the claim ledger's passes are recorded against v2.5.1/v2.5.2 and entry W3 refers to a v2.8 quarantine. The ledger has not been re-issued against v2.10.0.
- Python receipts from the audit (system Python 3.12.3; augmented environment with numpy for collection): `code/prim/test_l000_replay.py` 81 passed; `code/prim/search_s6_countermodel.py` reproduces its recorded status (216 systems, 192 witnesses, 0 valid increments, INCONCLUSIVE). S6 / PL-000-1 remains open, as the ledger states.

### 2027-01-01 — Foundation pass V reconciliation (ANA-110)

AuthorityEffect: None. This entry records a comparison and a reconciliation; it changes no paper, ledger, or code text.

- Declaration comparison executed (foundation pass V, item 7): the in-tree `lean4/Coda/Prim/Axiomatics.lean` (52 declarations: 28 theorem, 21 def, 3 structure; 611 lines; blob `7400e711` — census taken by the first pass V run and re-taken identically by the finisher) was compared declaration-by-declaration against the sealed derivation in `dbccpage/19L57G1` at `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a` (tag `sealed-derivation-v1`). Matched declarations: **0**. The bare-name and fully-qualified intersections are both empty (finisher's recount of the sealed side: 56 `.lean` files — 55 modules under `lean4/Derivation/` plus `Derivation.lean` — carrying 2,293 declaration lines and 2,258 distinct names; the first run counted 2,279 declarations across 55 modules; the counting methods differ and the decisive result is identical). No declaration-name correspondence was identified. Structural, definitional and theorem-level equivalence remain untested: an empty name intersection does not establish that the in-tree text is independent of, non-equivalent to, or not a renaming of the sealed text (corrected 2027-01-01, AMBER review of PR #2026; the original entry claimed all three). The pass III finding above (package-local modules absent from this tree) stands; what the census settles is the absence of a name correspondence, nothing more.
- Ledger version reconciliation: the ANA-110 paper part stands at v2.10.0 (2026-09-21). The claim ledger for this part was generated in the v2.5.1 pass and revised in the v2.5.2 pass (ledger preamble, `paper_claim_ledger.md`); row W3 points back to a v2.8 paper change (2026-09-08). The v2.7 and v2.10.0 change-log entries claim ledger syncs, but the ledger contains no v2.7, v2.9, or v2.10.0 pass record and no occurrence of `v2.10.0` at all (finisher's counts in the current ledger: `v2.5.1` ×4, `v2.5.2` ×1, `v2.8` ×1, `v2.7`/`v2.9`/`v2.10.0` ×0). **The ledger has not been re-issued against v2.10.0**; rows are to be read as written against v2.5.1/v2.5.2 except where a row cites a later version explicitly. Full reconciliation table: foundation CHANGE_REGISTER §V, decision V-7.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

The working manuscript and a fence in the markdown source separate raw closure from ANA-108 repaired closure. The deposited PDF and TeX were not rewritten. The proposed exact sequence is not a theorem of this package.

## Primitive Axiomatics of Finite Obstruction Calculus — Change Log

### Paper MetaData

* **Author:** Jeremy H. Carroll
* **Date:** 2026-09-09

All process / version history for this paper lives here only.

### Extracted from paper body (2026-07-24)

### Changelog

#### v002 — Core Axiomatics Split

* Renamed the paper to foreground finite obstruction calculus rather than every branch of cohomological model geometry.
* Moved vector-valued SO(k), mixed `l1(E;l2)`, quantum trace-norm, CPTP, and triangle-example material out of the core body.
* Added explicit finite/separated quotient caveats for faithful quotient norms and infimum attainment.
* Preserved extracted branch material in `000_branch_notes_vector_and_quantum_observer_geometries` and pointed to Papers 003 and 005 as the active branch papers.

#### v2.1 — Canonical Gap Disposition

* Added cross-paper gap disposition table separating Paper 000 claims from CODA-MUR, GTLA, CODA-CS, and Paper 020 obligations.
* Repaired the simplicial bridge: $N(P)$ is a simplicial set; the cochain carrier is obtained only after free-module, normalized-chain, dualization, and 2-truncation choices.
* Added continuum duality boundary for Banach/separated quotients and $\varepsilon$-approximate witnesses.
* Added grammar-cardinality observer resolution bound (Theorem O6).
* Added non-claims for Dold-Kan identity, transport coherence, global role coordination, and composition-level $Q^2/H^2$ gluing theory.

#### v2.2 — Hygiene Pass and Targeted Corrections

* Added §0.0 Related Work positioning (cohomology/obstruction theory, convex duality, functional-equation aggregation, sheaf-theoretic contextuality, persistent homology/TDA, matroid rank).
* Added an explicit falsifiability statement and a front-matter notation table.
* Added a worked, dually-certified triangle example ($\Phi_1=\Gamma_2=2$, $R_{cl}=1$, saturating $\lVert d_1\rVert_{1\to1}$) with a minimal replay snippet.
* **Corrected Theorem O4:** the finite-poset claim now applies to the *declared finite observer family* $\mathfrak O$, with an explicit caveat that the set of all observer quotients over a finite-dimensional $Q^1$ is generally infinite (infinitely many subspaces, hence kernels). Summary table updated to match.
* **Corrected $R_{cl}$ Guarded Descent:** separated the per-step bound (finite or infinite sequences) from the limit claim (infinite sequences only).
* Added a Claim-Type Ledger typing every principal result; flagged Conditional Reflection (§1.9) as [CONJECTURE, CONDITIONAL] pending an initiality lemma.
* Added references: Abramsky & Brandenburger (2011); Edelsbrunner & Harer (2010).
* *Correction (superseded by v2.3):* an earlier version of this bullet stated D-3's proof was "correct as written." That was an error. D-3's *monoid* was already restricted to contractions, but the converse step of its proof was logically invalid — it inferred $j(Dx)\le\|D\|j(x)$ from the weaker $j(Dx)\le j(x)$. The repair appears in v2.3.

#### v2.3 — Second Hygiene Pass

* **Repaired Theorem D-3's converse proof** with the scaling argument: $D=mD'$, $m=\max_i|a_i|=\|D\|$, giving $j(Dx)=m\,j(D'x)\le m\,j(x)=\|D\|j(x)$. (The prior step established only $j(Dx)\le j(x)$, which does not imply $M$-compatibility when $\|D\|<1$.)
* **Corrected the homotopy classification** to $Q^1$-consistent language: closed non-exact $\iff \Theta\in\ker\kappa^1\setminus\{0\}$; open $\iff \kappa^1(\Theta)\ne0$. Removed pre-quotient "image of $d_0$" wording inconsistent with $H^1:=\ker\kappa^1$ used elsewhere; demoted to a Proposition.
* Added a "Why a researcher should care" paragraph after the abstract.
* Added an **Open Lemmas / Future Work** section (S1–S7) recording the lemmas that would discharge conditional claims or upgrade the conjecture.
* Demoted theorem-inflated headings with local labels: Carrier-General Defect → Proposition; Trace Lawvere Shadow split into a [PROVEN, CONDITIONAL] Lemma plus an [INTERPRETIVE] reading; Closure Ratio Bound → Corollary; Lift Contract Soundness → Lemma; Conditional Reflection heading → [CONJECTURE, CONDITIONAL].
* Added a front-matter pointer to §1.11 NOT CLAIMED, a citation-status note to §0.0, and an explicit reproducibility-pointer placeholder at the worked example.
* *Remaining for a manual pass:* a full rhetorical-intensifier cleanup, and filling the real repo/commit pointer if/when a repository is published.

#### v2.4 — Consistency Closure

* **Made Conditional Reflection internally consistent with its conjectural label.** The body is now a "proof sketch / required obligation (pending Lemma S6)"; the left-adjoint conclusion is stated as conditional (step 6 *assumes*, rather than proves, increment initiality); the idempotent closure monad is marked conditional on the reflection; and the status reads CONJECTURE, CONDITIONAL. (The heading, body, and claim ledger now agree.)
* **Corrected O3 (now Proposition O3).** A positive shared preimage establishes *core-compatibility*, not a unique "same core event"; uniqueness holds only when the positive fiber is a singleton. Proof framing updated to match.
* **Resolved the Theorem F / S5 mismatch.** The converse is now explicitly [PROVEN, CONDITIONAL ON the component-independence axiom], with deriving that axiom named as the open obligation Lemma S5; the claim-ledger row was updated to match.
* **Replaced the replay placeholder** with honest "inline-reproducible only; no external certificate claimed in this version" wording.
* **Added local claim labels** to the remaining theorem headings (Theorem E; Evaluation Preorder → Proposition [STANDARD]; O1, O2, O5 → Lemma; O3, O6 → Proposition; O4 retained as Theorem), so claim status sits on each heading, not only in the final ledger.

#### v2.5 — Rhetoric and Scope-Narrowing Pass (audit response)

Response to the external review audit (decision **B — publishable after hard narrowing**). The repair narrows the theorem surface and cuts language. Apart from the §1.5 M-taxonomy canonicalization (last bullet), it changes no mathematical statement, hypothesis, proof body, or displayed equation; §1.5's classification theorems are *moved* — not deleted — to their canonical home in Paper 002.

* **Completed the deferred rhetorical-intensifier cleanup** flagged in v2.3: removed the load-free intensifiers ("strictly", "exactly", "uniquely", "inherently", "rigorously", "definitively", "natively", "perfectly", "precisely", "exclusively") wherever they carried no mathematical content. Genuine mathematical uses were preserved (e.g., "strictly positive", "strictly decreasing", iff-"exactly", non-uniqueness "uniquely").
* **Replaced loaded/undefined terms** with algebraic language: "physical obstruction" → "edge-local defect"; "topological faulting" → "non-closed residual"; prose "curvature" → "closure charge / $d_1$-charge"; deleted "continuous operator obstruction engine"; "three core topological invariants" → "three associated diagnostics". The symbol `Curv¹(P)` is kept but glossed as an interpretive label for $\operatorname{im}(d_1)$, not a differential-geometric curvature.
* **De-foregrounded the Lawvere analogy:** removed "(Lawvere Shadow)" from the §1.1 heading; the Lawvere naming now lives only in the existing [INTERPRETIVE] note.
* **Renamed Lemma O5** "No Omniscient Observer" → "No Finer Repair-Compatible Quotient Observer", and scoped its statement to quotient observers of $Q^1$ (an agent with access to raw data outside $Q^1$ is out of scope). The O5 label is unchanged.
* **De-overclaimed Theorem A:** "strictly reduces the gauge class" → "reduces (by inclusion)", and the statement/proof now use $\subseteq$ — matching the proof, which establishes containment, not proper containment.
* **Added the $d_1 = 0$ guard** for the normalized closure ratio $r_{cl}$: defined only when $\|d_1\|_{(1\to1)}>0$; if $d_1=0$ all residuals are closed and $r_{cl}$ is degenerate.
* **Clarified $d_1 d_0 = 0$ scope:** automatic in the simplicial construction ($\partial^2=0$); a required certificate for an arbitrary declared carrier.
* **Added §0.2 Standing Assumptions and Scope** near the front (A0–A9 + "what this paper proves / does not prove"), consolidating existing scattered caveats with pointers to the §1.11 Claim-Type Ledger and NOT CLAIMED. No new commitment is introduced.
* **Added a companion-dependency note** at §1.4 (Theorem 003-A → Papers 002 Thm 4.2, 004 Thm 1, both load-bearing). The §1.5 dependency note was superseded by the canonicalization below.
* **Labeled framework layers:** $R_{cl}$-guarded repair policy (§1.3) and the $M$-compatible taxonomy (§1.5) marked as engineering/framework layers, not foundational axioms; §1.9 Reflective Completion banner-flagged as deferred/future-work.
* **Executed the M-taxonomy split (audit §7), Option R — canonicalized to Paper 002.** Verified that all six §1.5 classification theorems already hold in Paper 002 (Thm A = §2.4 Cor 1; Thm B = §2.4 Cor 2 / Thm 4.2; Thm C = Prop 7.1; Thm D-1 orbit form = §5 Stage 3 / §6; Thm D-2 = §3.2; Thm D-3 = §3.3), then slimmed §1.5 from full inline statements + proofs to the $M$-compatible gauge definition plus a provenance table mapping each former theorem to its canonical proof in Paper 002. No result lost; Paper 000 stops duplicating Paper 002 (the duplication Gemini flagged across 000/002/004). The Claim-Type Ledger row, the Banach-stalk INJECTED row, and the S1 reference were redirected to Paper 002. A standalone sketch of the alternative (Option U — an import-only survey paper) is recorded in `m_taxonomy_split_sketch`.
* **Release pre-flight scrub (Zenodo candidate).** Repaired a markdown artifact in §1.8.1 (literal escape sequences had collapsed the Homotopy Path Defect Classification proposition and its proof onto one line; restored as a proper paragraph plus numbered proof). Removed two orphaned references — Bhatia (1997) and Watrous (2018) — whose only uses lived in the vector/quantum branches relocated to Papers 003 and 005; no in-text citation remained. No mathematical statement, hypothesis, proof body, or displayed equation changed.

#### v2.5.1 — Claim-Typing & Ledger Pass (rigorous-editor rubric, Steps 1–4)

Verification + ledger generation pass. The v2.2–v2.5 changelog had already executed the rubric in place (Related Work, falsifiability, worked example, NOT-CLAIMED box, inline claim tags, S1–S7 open-lemmas), so this pass adds no new prose and changes no mathematical statement, hypothesis, proof body, or displayed equation.

* **Added heading-level type tags** to the seven remaining bare `Theorem` headings, each matched to its existing §1.11 Claim-Type Ledger row: Theorem 003-A conditional $\ell^1$ aggregation (§1.4) → `[PROVEN, CONDITIONAL]`; Theorem F disjoint additivity (§1.4) → `[PROVEN forward; PROVEN, CONDITIONAL converse + component-independence axiom (open derivation = Lemma S5)]`; $R_{cl}$ Guarded Descent (§1.3) → `[PROVEN, CONDITIONAL]`; Dual Observability and Primal–Dual Cohomological Duality (§1.6) → `[STANDARD; PROVEN finite application]`; Witness-Rank Invariance (§1.8) → `[PROVEN, CONDITIONAL]`; Termination (§1.9.1) → `[PROVEN, CONDITIONAL]`. Claim status now sits on every theorem heading, not only in the final ledger (completing the v2.4 convention).
* **Generated the standalone companion** `000_Primitive_Axiomatics_Claim_Ledger` (same directory), cataloging every substantive claim with its type, governing hypotheses, and proof/Lean location — the per-claim companion to the inline §1.11 ledger.
* **Registered Paper 000-proper obligations** in the dated global ledger `proof_ledger_20260609` under a new "Paper 000 (proper)" section: PL-000-1 (S6 initiality-to-reflection, the canonical home for the lemma that Papers 002/003 inherit), PL-000-2 (S5 component-independence for Theorem F), PL-000-3 (S7 worked-example reproducibility certificate, largely discharged by `PaperFOC000.L000_01`). S1 noted as migrated to Paper 002; S2/S3/S4 noted as discharged inline.
* **Definition-as-theorem audit: PASS** — the seven bare `Theorem` headings are genuine theorems, not relabeled definitions; no VERIFY tags required; no citations added or invented.

#### v2.5.2 — Primitive-Difference & Lean-Backed Core Status Pass

* **Front-loaded the Primitive Difference Contract:** $D$/$d_0$ is typed local comparison under declared carrier, comparison, repair, gauge, closure, and terminal-policy boundaries; it is not metric, ontology, or authority by itself.
* **Revised the public status upward:** Paper 000 is now stated as an EMBED-strength finite degree-1 core with compiled Lean-backed kernel lemmas, not merely prose-backed EMBED structure.
* **Replaced the old future-work framing** for S1–S7 with a Formalization Ledger: L000_01–L000_07 are compiled anchors; only S5, S6, and higher-layer upgrades remain open or out of scope.

#### v2.7 — GTOC/GTLA Compliance Pass

* **Paper 000 Core GTOC/GTLA Boundaries:** Refined to explicitly separate $\delta$ from $d_0$, removed uncertified tolerances and $\Xi$, mapped observer quotients as surjective linear maps, and required exact historical enums for the former `GtlaTerminal` and `LiftOutcome` surfaces. The former terminal spelling is decode-only migration evidence; the current non-authoritative domain is `GtocTerminal`. Ledgers synced for "Observer poset".

#### v2.8 (2026-09-08) — rip-papers packaging & baseline freeze

* **Reconciled Stale References:** Replaced all occurrences of `000_primitive_axiomatics_v2_6_claim_ledger.md` with package-local `paper_claim_ledger.md`.
* **Standardized Math Delimiters:** Normalized recurring pandoc delimiter breakers (`\(...\)` to `$...$`) in §1.3.
* **Consolidated Package-Local Lean 4 Formalization:** Mirrored and anchored all 7 sorry-free Lean 4 modules into `lean4/` under package `primitive_axiomatics` with standard kernel axioms only (`propext`, `Quot.sound`, `Classical.choice`).
* **Exact Rational Python Replay & 99% Test Coverage:** Built `code/prim/l000_replay.py` using pure standard library `fractions.Fraction` to certify coboundary nilpotency $d_1 d_0 = 0$, exact primal bound $\Phi_1 = 2$, exact divergence-free dual witness bound $\Phi_1 = 2$, zero duality gap certificate, closure charge $\Gamma_2 = 2$, and saturating closure ratio $R_{cl} = 1$. Added unit tests in `code/prim/test_l000_replay.py` achieving 99% statement coverage.
* **Scaffolded Documentation & Artifacts:** Produced `docs/quick_start.md`, `docs/descriptions.md` (Title, Abstract, Why care, Nonclaims, Closed forms, Reproduction, DOI chain), `docs/lean_claim_map.md`, `docs/nonclaims.md`, `docs/claim_code_map.yaml`, `docs/claim_ir.yaml`, `README.md`, `LICENSE` (CC-BY-4.0), `LICENSE-CODE` (Apache-2.0), and `pyproject.toml`.
* **Reframed Section 2.3:** Replaced theatrical Bulgakov dialogue with a formal Academic Adjudication Matrix while preserving mathematical fences and approvals (Claims L1–L7, M1–M5, N1–N4, and S6 open guard).
* **Deposit Scaffolding:** Added `DEPOSIT_CHECKLIST.md`, `zenodo_metadata.json`, deterministic archive builder `scripts/build_deposit_zip.py`, `scripts/capture_axiom_report.py`, and `verify_deposit.py`.

#### v2.9 (2026-09-09) — Mathematical Derivations & Extensions

* **Extended Cohomology to Arbitrary Finite Simplicial Complexes (§2.0):** Formulated abstract simplicial complexes, chain/cochain spaces, boundary/coboundary nilpotency (Claims L1, L2), degree-$k$ quotient residuals and descended closure maps (Claim L3), short exact sequences (Claim L4), generalized signature bounds (Claim L5), finite $\mathbb{Z}_p$ torsion coefficients and Bockstein homomorphism (Claim L6), and discrete holonomy/curvature (Claim L7).
* **Discrete Mathematical Physics & Combinatorial Conservation Laws (§2.1):** Formulated discrete gauge orbits as quotient moduli (Claim M1), discrete divergence and Gauss law constraint (Claim M2), exact combinatorial charge conservation via $d_0 \mathbf{1} = \mathbf{0}$ (Claim M3), discrete Bianchi identity and absence of magnetic monopoles (Claim M4), and discrete continuity with commuting invariant projections (Claim M5).
* **Finite Quantum Obstruction Calculus & Non-Commutative $\ell^1$ Structure (§2.2):** Defined local matrix observable algebras and CPTP channels (Claim N1), derived quantum phase 2-cocycles and Pauli matrix witness (Claim N2), formulated Schatten-1 trace-norm oblique projections and dual witness certificates on closed linear subspaces (Claim N3), and proved quantum observer passivity via Ruskai contractivity (Claim N4).
* **Adjudication Matrix (§2.3):** Formalized Bouts 1–4 adjudication receipts (Claims P1–P4).
* **PascalCase Lean 4 Migration:** Migrated all Lean 4 modules to PascalCase (`Core.lean`, `TriangleReplay.lean`, `KappaWellDefined.lean`, `ExactSequence.lean`, `ClosureRatioBound.lean`, `ObserverPassivity.lean`, `ObserverFamilyPoset.lean`, `GrammarBound.lean`, `ConstructorIncrement.lean`).
* **Open Lemmas Formalization:** Formally isolated Theorem F converse dependency to Component-Independence and Aczél (1966) (PL-000-2 / S5). Formalized confluent constructor increment initiality and unconstrained initiality failure in `ConstructorIncrement.lean` (PL-000-1 / S6).

#### v2.10.0 (2026-09-21) — Candidate Republication Remediation Pass

Remediation addressing the Red Team Republication Review findings:
* **PA-RP-001 (Release Identity):** Unified canonical identity across all surfaces to version `v2.10.0`, dated `2026-09-21`, concept DOI `10.5281/zenodo.20172394`, explicitly superseding public v2.6.
* **PA-RP-002 (Package Integrity & Cold Reproduction):** Self-contained package with pinned `pyproject.toml`, complete manifest `SHA256SUMS`, dual licensing (`LICENSE`, `LICENSE-CODE`), verified deposit gate `verify_deposit.py`, and content-equivalent unpacked archive reproduction. Cold reproduction documented with `python -m pip install ".[dev]"` for complete test and notebook runner dependencies.
* **PA-RP-003 (S6 Morphism Discipline):** Enforced morphism predicate `eta in find_morphisms(S, S')` in `code/prim/search_s6_countermodel.py`; retracted spurious 432 count (which evaluated non-morphisms); confirmed minimal constructor initiality is category-sensitive and remains open conjecture Lemma S6 / PL-000-1 (explicitly labeled INCONCLUSIVE).
* **PA-RP-004 (Lean Project Replay):** Verified clean Lean 4 (`v4.34.0-rc1`) Lake build across all 9 modules (`lake build` 11 jobs, 0 errors, 0 warnings, 0 sorries, standard kernel axioms only).
* **PA-RP-005 (Quantum State & Exact RP2 Ranks):** Fixed `DensityMatrix._validate()` in `code/prim/l000_replay.py` to check all $2^d - 1$ principal minors, rejecting non-PSD states. RP² rational ranks compute exact Gaussian elimination over `fractions.Fraction`; mod-2 ranks compute exact GF(2) row reduction. Quantum trace distance uses Schatten-1 distance via eigensolvers with explicit tolerance contract (`tol = 1e-12`).
* **PA-RP-006 (Publication PDF Synchronization & Formatting):** Regenerated authoritative PDF `primitive_axiomatics.pdf` (49 pages) and LaTeX source `primitive_axiomatics.tex` using `scripts/build_paper_artifacts.py` with Pandoc and XeLaTeX. Reformatted the long RP² homology display equation to eliminate margin clipping. Automated PDF text verification in `verify_deposit.py` confirms absence of stale "appears exact over Q" wording and presence of corrected non-rational-cocycle Claim L6 language.
* **PA-RP-007 (Notebook Execution):** Added standard `ipykernel` kernelspec to `jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb`, resolved mojibake, fixed fixture potential, corrected 3D trace distance test to assert exact $2/3$, and added headless execution gate of all 8 code cells in an isolated context inside `verify_deposit.py`.
* **PA-RP-008 (Scope Coherence):** Reconciled front matter and body: Section 2 framed as explicitly included finite extensions; fixed broken §1.11 references to §2.4 and §0.2. Removed non-deposited dossier assertions.
* **PA-RP-009 (Lean Scope Alignment):** Synchronized formalization ledger and claim ledger with exact Lean types in `lean4/`, clarifying that `ObserverPassivity.lean` packages the passivity inequality and contrapositive, `ObserverFamilyPoset.lean` proves kernel preorder/equivalence, and `ConstructorIncrement.lean` proves factorization under explicit surjectivity/congruence hypotheses. All 14 claim-map entries in `docs/claim_code_map.yaml` resolve.
* **PA-RP-010 (Theorem M5 Noether Conservation):** Corrected Theorem M5 to state that $P_H$ is an invariant projector commuting with $H$-equivariant discrete updates ($P_H \circ T = T \circ P_H$) preserving the invariant subspace; time-conservation holds if additionally $P_H \circ T = P_H$.
* **PA-RP-011 (Theorem 003-A Nondegeneracy):** Added explicit aggregator nondegeneracy / faithfulness hypothesis $A_{\{e\}}(1) > 0$ to exclude the degenerate zero aggregator.
* **PA-RP-012 (Theorem F Range Richness):** Added explicit Range Richness hypothesis for $J$ in Theorem F converse.
* **PA-RP-013 (Theorem N3 Trace-Norm Projection):** Formulated Theorem N3 on a closed linear subspace $V \subset M_d(\mathbb{C})$, noted non-strict convexity and set-valued argmin, and used real dual pairing $\operatorname{Re}\operatorname{Tr}$ in non-commutative Fenchel duality.
* **PA-RP-014 (Theorem L6 RP2 Concrete Witness & Stale PDF Elimination):** Implemented concrete 6-vertex triangulation of $\mathbb{R}P^2$ with 15 edges and 10 triangles in `code/prim/l000_replay.py` (`compute_rp2_torsion_witness()`), verifying nilpotency, $H_1(\mathbb{Q})=0$, $H_1(\mathbb{F}_2)=\mathbb{F}_2$, non-zero coboundary $\delta_1(\tilde c) \ne 0$ in $\mathbb{Z}$, and non-zero Bockstein action $\beta \ne 0$. Synchronized Markdown, TeX, and publication PDF to state that the integral lift is not a rational cocycle and not a rational coboundary, eliminating the rejected "appears exact over Q" statement from all publication artifacts.
* **PA-RP-015 (Guarded Descent Index):** Added initial-index hypothesis $R_0 \le R_{\max}$ (or $t \ge 1$) to Theorem E10.
* **PA-RP-016 (Pauli Phase Sign):** Corrected phase convention to $U(xz) = i \sigma_x \sigma_z = \sigma_y$.
* **PA-RP-017 (Notebook Mojibake & Fixture):** Fixed UTF-8 mojibake and fixture potential `[0, 1, 1]` in notebook.
* **Policy Compliance:** Strictly eliminated all `AuthorityEffect: None.` occurrences across all documents. Verified 81/81 Python tests pass with 99% branch coverage.

<a id="part-foc"></a>

## FOC (was ANA-108)

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

Real compactness and rational linear-programming attainment stay separate. Repaired closure stays distinct from ANA-110 raw closure. The exact sequence is proposed and not claimed as Lean.

### 2026-09-28 — release candidate 3.2.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

## Change Log — Finite Obstruction Calculus: Exact quotient diagnostics, dual witnesses, two-stage coherence, and transport (CODA-FOC)

### 2026-09-28 — Post-review republication repairs

- Enforced problem-bound verification in `terminal_route`: exact repair routing strictly requires problem data (`registry` or `packet` and `defect`) and verifies the repair equation ($x + d_0 f = 0$ with zero residual) against original inputs; un-bound exact-repair claims fail closed to `OpenObstruction`.
- Enforced registry-consistency checks before either terminal branch in `terminal_route`, rejecting conflicting `packet` or `defect` arguments for survivor routes (`test_survivor_routing_rejects_conflicting_problem_data`).
- Eliminated double iterator consumption in exact terminal routing by passing the materialized vector `x` to `diagnose(bound_packet, x)` (`test_exact_routing_accepts_iterator_defect_inputs`).
- Decomposed `finite_obstruction.py` into modular domain types and rich DDD Value Objects inside `code/foc/foc_core/` under bounded context `CODA.FOC`, retaining `finite_obstruction.py` as backward-compatible entrypoint.
- Corrected `PrimitiveDifference` axiom dependency reporting to `{propext, Quot.sound}` across `paper_claim_ledger.md` and `docs/lean_claim_map.md` (retaining `{Quot.sound}` for listed EPK declarations).
- Corrected trichotomy proof sentence in manuscript (`coda_foc.tex`, `paper.md`, and recompiled `coda_foc.pdf`) to state that the three cases partition the attainable value pairs rather than the entire nonnegative quadrant.
- Fixed empty SymPy matrix handling in `_exact_vector`: matrices with zero columns and more than one row (e.g. `Matrix.zeros(2, 0)`) now raise `ValueError` matching NumPy behavior, preventing fabricated zero defects and spuriously certified exact repairs.
- Added regression tests covering un-bound exact repairs, forged zero-residual coherent defects, and empty-matrix shape rejections.

### 2026-09-27 — review repairs

- Require exact replay of a concrete, immutable finite repair registry before a survivor route; document the finite-list completeness boundary.
- Correct the transport explanation: growth by the operator norm is allowed.
- Remove placeholder DOI strings and synchronize the scientific description and diagnostic scope.
- Clarify the exact statements covered by the Lean partition and separation kernels.
- Corrected dual box constraint in `paper_claim_ledger.md` to coordinatewise $|z_i| \le w_i$ for every $i$ (equivalently $\max_i |z_i|/w_i \le 1$), avoiding the insufficient loose bound $\|z\|_\infty \le \max_i w_i$ under nonuniform weights.
- Aligned evidence qualifications across manuscript §8 and ledger §4, consistently distinguishing abstract Lean partition/algebraic kernels, individual rational instance verification via Python certificates, and universal numerical LP duality established by the manuscript proof.
- Restricted ledger §5.3 exact-rational solvability and zero duality gap claims explicitly to rational inputs ($\mathbb{Q}$).
- Corrected least-squares comparison in the mutation verification matrix: optimal $\ell^1$ value 10 versus $\ell^1$ value 40/3 at the least-squares repair (clarifying that 40/3 is the $\ell^1$ norm of the least-squares residual, not its $\ell^2$ norm).
- Reconciled checksum documentation between `README.md` and release structure: `MANIFEST.sha256` is the canonical manifest of packaged source files contained in the release ZIP, while `SHA256SUMS` covers release assets including `MANIFEST.sha256`.


### 2026-09-27 — Integrated remaining September 23 suggestions

Added the feasible-witness warning and seven exact conformance cases plus the missed-direction regression in `code/foc/tests/test_foc_conformance.py`. The note states the small-instance scope and exponential worst-case cost of vertex enumeration.

The former top-level update-suggestions document is retired after its remaining
actions were incorporated into the maintained package sources. Prior applied
A-T8/A-T9, FDA-T9–T12, and OR-T9/T10 revisions remain in their existing logs.
This integration is not a publication-readiness verdict.

### 3.2.0 — 2026-09-18 (Republication Rereview Remediation)

- Replaced Figure 1 schematic with three distinct panels (`ExactRepair`, `CoherentResidual`, `NonclosedDefect`) strictly matching prose with exact vector arithmetic ($r = x + d_0 f$) and added coordinate assertions in `code/foc/tests/test_foc_generate_figures.py`.
- Excised all `Survivor` and `Open` backward-compatibility aliases from Lean 4 formalization (`coda_foc_20_terminal_completeness.lean`, `coda_foc_l20_a_kernel.lean`).
- Realigned `coda_foc_l20_a_kernel.lean` second-stage carrier type to quotient $Q_2 = C_2 / \operatorname{im} a_2$ and induced map $\bar{d}_1 : Q_1 \to Q_2$; renamed theorem to `nonclosed_of_gamma_pos`.
- Realigned paper-to-Lean claim mappings in `paper_claim_ledger.md` and `docs/lean_claim_map.md`: mapped `FOC-C1` strictly to `Coda.FOC.separator_exists` and scoped `FOC-T3` Lean rows to abstract decidable case-split and conditional separation kernel.
- Flattened Lean 4 layout by moving `CodaReconstruction` modules and axiom audit scripts directly into `lean4/`, eliminating the nested `reconstruction/` sub-package while preserving direct Lake Mathlib dependency and clean `lake build` verification.
- Rewrote FOC-T1 attainment proof to use compact reverse-triangle-inequality argument on compact set $M \cap \{m : \|m\|_{1,w} \le 2\|x\|_{1,w}\}$.
- Updated refutation paragraph in manuscript to distinguish implementation/certificate failure from mathematical theorem refutation.
- Added explicit operational firewall sentence separating `OpenObstruction` from mathematical `NonclosedDefect`.
- Attached in-text citations for Rockafellar, Schrijver, Boyd–Vandenberghe; removed unused Mac Lane reference.
- Verified test suite passes cleanly (23 tests collected and passed across 3 test modules).
- **Documentation Consolidation & Checksum Simplification**:
  - Consolidated supporting documentation into three maintained core documents: `README.md`, `paper_claim_ledger.md`, and `paper_change_log.md`.
  - Merged `docs/000_quick_start.md`, `docs/descriptions.md`, and `docs/artifact_manifest.md` into `README.md`, establishing an expanded component table with explicit module boundaries and verification entry points.
  - Merged `docs/nonclaims.md` (vocabulary fences, scope boundaries) and `docs/coda_foc_mutation_audit.md` (adversarial fault injection and invariant verification matrix) into `paper_claim_ledger.md`.
  - Retired `docs/claim_code_map.md` in favor of the maintained claim ledger as the sole claim record.
  - Structured two-level checksum scheme: maintained `MANIFEST.sha256` for release ZIP contents and `SHA256SUMS` covering all retained package assets including `MANIFEST.sha256`.
  - Retained `docs/lean_claim_map.md`, `docs/keywords.md`, and `docs/references.md` as focused reference companions.
  - Executed comprehensive literature deep dive for CODA-FOC references: expanded `docs/references.md` into an authoritative, pure-Unicode register of 11 foundational works spanning convex analysis (Rockafellar 1970), linear programming duality (Schrijver 1986, Boyd & Vandenberghe 2004), quotient normed spaces and annihilator duality (Rudin 1991), cochain complexes and obstruction theory (Mac Lane 1963, Steenrod 1951), Lean 4 formal verification (de Moura & Ullrich 2021), and CODA architectural layers (CODA-A, CODA-FDA, CODA-MUR, sealed derivation v1). Synchronized in-text citations and bibliography across `paper.md`, `coda_foc.tex`, and recompiled `coda_foc.pdf`.

### 3.1.0 — 2026-09-12 (CODA Modernization & Claim Ledger Reframing)

- Excised all occurrences of "General Theory of Finite Obstruction Calculus" and pre-CODA framing across manuscript, metadata, and notebooks.
- Standardized canonical paper identity as `Finite Obstruction Calculus: Exact quotient diagnostics, dual witnesses, two-stage coherence, and transport (CODA-FOC)`.
- Reframed `paper_claim_ledger.md` under exact discrete algebraic obstruction calculus: finite cochain complexes $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$, simplicial boundary maps, exact linear programming duality on polyhedral cones, explicit hypotheses, proof mechanisms, and precise bounds for all claims (FOC-D1 through FOC-NC1).
- Updated LaTeX source `coda_foc.tex`, `zenodo_metadata.json`, `CITATION.cff`, `README.md`, `docs/000_quick_start.md`, `docs/references.md`, `docs/nonclaims.md`, and Jupyter notebooks.
- Maintained strict claim hygiene across all mathematical claims.

### 3.0.0 — 2026-08-03

- Replaced the rejected frozen monograph with a compact exact finite calculus.
- Removed the false generator-annihilator equivalence, least-element claim,
  cross-carrier monoid claim, invalid iteration bound, and circular terminal
  theorem.
- Replaced L2/grid surrogates with positive weighted L1 linear programs.
- Separated diagnostics, refusals, open obstructions, and stabilization.
- Consolidated one production module, adversarial tests, and two notebooks.
- Bound quotient certificates to deterministic input digests and replaced the
  boolean terminal stub with registry-, observer-, budget-, move-, evaluator-,
  and receipt-bound stabilization evidence.
- Pinned Genesis derivation citations strictly to frozen tag sealed-derivation-v1 (commit 3100c4e) of dbccpage/19L57G1.
- Invalidated stale figures, receipts, mirrors, and release bundle.
- Kept; publication remains human-only.

<a id="part-mur"></a>

## CODA-MUR (was ANA-106)

### 2026-12-28 — CODA pass III return audit corrections

AuthorityEffect: None.

Two wording corrections, both restoring the author's own fixed forms recorded in ANA-100 (CODA-19 and the runtime-stage architecture table):

- `paper.md` head sentence: the CODA expansion read "Calculus of Obstruction, Descent, and Authorization"; corrected to "Authority". ANA-100 CODA-19 fixes the expansion as Authority and records the Authorization expansion as withdrawn.
- `paper.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. No row content changed.

Deposited PDF, TeX, and checksum manifests were not regenerated.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

Collision transport is distinguished from obstruction transport. Recorded loss-mass additivity is not information-loss additivity. The Lean ledger and the rational-mass ledger stay different types.

### 2026-09-28 — release candidate 3.1.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

## Change Log — CODA-MUR: Certified Representation Transport, Composition, and Irreversible Forgetting

### 2026-09-28 — Lean Module Path Harmonization & Release Manifest Parity

- **Lean 4 PascalCase Normalization:** Synchronized all references to Lean modules across `paper.md`, `coda_mur.tex`, and `paper_claim_ledger.md` to match canonical PascalCase filenames (`Algebra.lean`, `D01D02D03Records.lean`, `T01CertificatePasting.lean`, `T03T04T05LossNoCreation.lean`, `L02TerminalNonBypass.lean`, `Core.lean`), eliminating stale references.
- **Strict Mypy Path Configuration:** Added `mypy_path = ["code"]` to `[tool.mypy]` in `pyproject.toml` per strict typing invariants.
- **Self-Verifiable Archive Checksum Inclusion:** Updated `tools/rebuild_release.py` to package `SHA256SUMS` into `mur_2026-09-28.zip`, ensuring parity with `MANIFEST.sha256` and standalone post-extraction verifiability.

### 2026-09-27 — republication corrections

Require complete nonempty finite square evidence, bind requested artifacts and both quotient cochain/repair map, freeze quotient records and matrices. Separate notebook replay from pytest. Correct rational-mass mechanization claims and test pointers. Synchronize active version 3.1.0 and toolchain pin.

Verification results are recorded separately after execution; source edits alone do not close findings.

---

title: "CODA-MUR Change Log"
file_name: paper_change_log.md
file_location: coda_atlas/F005_coda/mur/
status: Canonical
authority_effect: None
paper_id: CODA-MUR
canonical_version: v3.1.0
### date: 2026-09-18

### v3.1.0 — 2026-09-18 (Review Remediation & Contract Hardening)

- **Provenance Exception Safety (§1):** Eliminated `except Exception: pass` in `evaluate_transport_authority`; any failure during artifact provenance evaluation returns typed refusal `R_substituted_artifact`, preventing failed provenance calculations from falling through to success.
- **Action / State Map Agreement (§1):** Required that when both `FiniteCoreAction` and `certificate.state_map` are supplied, their outputs on the requested source must strictly agree, preventing uncertified actions from silently replacing the certified morphism.
- **Finite Verification Integrity (§2):** Enforced that finite verification records require the complete carrier and all 4 maps (`carrier`, `state_map`, `observation_map`, `source_look`, `target_look`); partial constructions reject rather than silently falling back to Boolean attestation.
- **Source Carrier Binding (§2):** Bound requested source IDs to the declared verified carrier, requiring dynamic commutation verification for any point evaluated outside the declared set (`R_notransport`).
- **Quotient Defect Binding (§3):** Bound `quotient_certificate.cochain` directly to the declared `certificate.defect_vector`, rejecting evidence for irrelevant cochains (`R_malformed_quotient` / `R_obstruction`).
- **Associative Loss Pasting & Leaf Provenance (§4.1):** Retained composite loss ledgers across composition whenever non-empty, and preserved the full leaf sequence across arbitrary parenthesizations in `leg_ledgers` (e.g. `paste(paste(F, G), H)` matches `paste(F, paste(G, H))`).
- **Exact Morphism Loss-Free Invariant (§4.1):** Enforced that `EXACT` and `EMBEDDING` morphisms must be strictly loss-free, returning `is_valid() == False` and `R_unpriced_loss` if non-empty loss is declared.
- **Intermediate Presentation & Carrier Coverage (§4.2):** Verified agreement of intermediate observation/look maps (`chi_f.target_look` vs `chi_g.source_look`) on intermediate states, verified carrier coverage, and validated composite certificates before returning.
- **Incompatible Defect Vector Firewall (§4.3):** Raised `ValueError` on incompatible defect vector dimensions during pasting instead of silently discarding the first defect.
- **Exact Rational Domain & Shape Validation (§5):** Added strict matrix shape checks (rejecting multi-column cochains) and exact rational scalar validation (rejecting `Float`, `sqrt(2)`, SymPy symbols) in `QuotientDistanceCertificate.verify()`.
- **Immutable Evidence Snapshots (§5):** Created `snapshot()` method on `QuotientDistanceCertificate`, isolating returned `TransportResult` records from caller mutations.
- **Callback Strict Typing (§6):** Enforced that `target_regime.is_auth()` must return strict Python `bool` (rejecting truthy `"False"`, `1`, `[False]`), and `target_regime.terminalize()` must return `Optional[str]`.
- **Fresh Notebook Kernel Replay & Figure Tests (§7):** Added automated fresh-kernel execution testing of all 3 notebooks via `nbclient`, and added assertions for all 5 ladder step diagnostics in `test_mur_generate_figures.py`.
- **Test Suite Expansion:** Expanded test suite from 31 to 50 tests across all 5 test files, all passing cleanly.


- **Title & Metadata Alignment:** Standardized canonical paper title to `CODA-MUR: Certified Representation Transport, Composition, and Irreversible Forgetting`, version `v3.0.0`, release date `2026-09-18` across Markdown, LaTeX, PDF metadata, README, Zenodo metadata, CITATION.cff, and claim ledger.
- **Categorical Terminology Correction (MUR-T5):** Corrected mathematical terminology in Theorem MUR-T5 from "no section" / "non-section" to "no left inverse recovering every source value" after non-injective collapse ($q : \mathbf{2} \to \mathbf{1}$). Sections (right inverses) exist; left inverses do not.
- **Finite Verification Model:** Replaced unchecked boolean flags with an honest finite verification model in `DescentSquareCertificate` storing finite carrier and maps, verifying $\forall x \in \mathrm{carrier},\ D_B(F(x)) = \bar{F}(D_A(x))$. Enforced strict booleans (`type(v) is bool`) across all flags and loss dimensions.
- **Regime & Artifact Binding:** Updated `evaluate_transport_authority` to enforce strict target regime matching (`target_regime == cert.target_regime`), source regime matching, and artifact provenance verification via execution action or state-map evaluation (`R_substituted_artifact`).
- **Pasting Hygiene & Leg Receipts:** Refused pasting unless both input certificates are independently valid. Retained per-leg ledger receipts in `leg_ledgers` to prevent loss laundering across composite legs.
- **Closed 5×5 Kind Monoid:** Implemented associative total-order monoid $\mathsf{EXACT} < \mathsf{EMBEDDING} < \mathsf{QUOTIENT} < \mathsf{APPROXIMATION} < \mathsf{UNMEASURED}$ with $\mathsf{EXACT}$ as 2-sided identity and $\mathsf{UNMEASURED}$ absorbing. Verified identity and associativity across all 125 triples.
- **Verified Quotient Distance Certificates:** Required typed `QuotientDistanceCertificate` with `verify() is True` and non-negative rational distance, rejecting negative or unverified mock certificates.
- **Loss Dimension Obligations:** Required qualitative loss dimensions matching morphism kinds: quotient requires erasure $e=\mathrm{true}$, approximation requires $a=\mathrm{true}$ or $i=\mathrm{true}$, unmeasured requires $u=\mathrm{true}$.
- **Theorem Reframing (MUR-T6 & MUR-T7):** Reframed Theorem MUR-T7 as policy-level record admissibility (`loss_accounting_admissible`). Reframed Theorem MUR-T6 with a concrete commuting square countermodel (`concrete_commuting_square_uninhabited_standing`).
- **Vendored Cochain Solver:** Vendored standalone `code/shared/cochain_presentation.py` to eliminate monorepo path escapes (`omega_engine` imports).
- **Self-Contained Lean 4 Mechanization:** Embedded self-contained `Coda.MUR` core algebra in `lean4/Coda/Mur/Algebra.lean`, removing external path dependencies. All 12 Lake build targets compile cleanly with 0 `sorry`/`admit`.
- **Notebook Replay:** Executed all 3 companion Jupyter notebooks (`000`, `001`, `002`) with verified outputs and non-null execution counts.
- **Test Suite Expansion:** Expanded test suite to 31 tests in `mur/code/mur/tests` passing cleanly.
- **Claim Ledger Overhaul:** Rewrote `paper_claim_ledger.md` into exact 1-to-1 bijection with MUR-D1–D3 and MUR-T1–T8, purging unevidenced legacy bicategory and cochain claims.
- **Discrete Policy Bar Plot:** Updated `code/mur/generate_figures.py` to render discrete labeled policy bars instead of continuous descending curves. Rebuilt `coda_mur.pdf` with full embedded metadata.

---

### v2.1.0 — 2026-09-12 (Public Pedagogy Pass)

- Rewrote `paper.md` and `coda_mur.tex` into pedagogical sections: commuting squares, composition, collisions, non-recoverability, and non-bypass.
- Added 3 companion Jupyter notebooks (`000_moving_a_picture_to_a_coarser_one.ipynb`, `001_when_two_moves_compose.ipynb`, `002_what_you_cannot_get_back.ipynb`).

---

### v2.0.0 — 2026-09-07 (Lean Namespace Modernization)

- PR #224: Unified namespace to `CODA_MUR` across Lean sources.
- Verified namespace token balance across records and proofs.

---

### v1.0.0 — 2026-07-27 (CODA Tower Normalization)

- Established primary paper identity and transport certificate $\chi_F : D_B F \Rightarrow \bar{F} D_A$.
- Formalized terminal non-bypass firewall slogan.
- Documented proof obligations and Part A paper rubric.

---

### v0.1.0 — 2026-07-25 (Initial Formal Specification)

- Initial formalization of Certified Representation Transport ($\Omega\chi$).

<a id="part-cs"></a>

## CODA-CS (was ANA-104)

### 2026-12-28 — CODA pass III return audit corrections

AuthorityEffect: None.

Two wording corrections, both restoring the author's own fixed forms recorded in ANA-100 (CODA-19 and the runtime-stage architecture table):

- `paper.md` head sentence: the CODA expansion read "Calculus of Obstruction, Descent, and Authorization"; corrected to "Authority". ANA-100 CODA-19 fixes the expansion as Authority and records the Authorization expansion as withdrawn.
- `paper.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. No row content changed.

Deposited PDF, TeX, and checksum manifests were not regenerated.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

FiberDescent refinement owners and FutureEq are cited and not rebuilt. CS-T5 is labeled an operational boundary.

### 2026-09-28 — v1.2.0 Release Update & Harmonization

- Bumped package software version to `1.2.0` and manuscript version to `v1.2` across `pyproject.toml`, `CITATION.cff`, `zenodo_metadata.json`, `lean4/lakefile.lean`, `docs/claim_code_map.yaml`, `docs/lean_claim_map.md`, and `paper_claim_ledger.md`.
- Synchronized manuscript and LaTeX release metadata in `paper.md` and `coda_cs.tex`, recompiled `coda_cs.pdf` via XeLaTeX, and regenerated `cs_2026-09-28.zip` and two-tier checksum manifests (`MANIFEST.sha256`, `SHA256SUMS`).

### 2026-09-27 — Publication review repairs

- Made the Lean empty-shadow-tower authority predicate agree with Python and added empty, authorized-singleton, and unauthorized-singleton proofs.
- Corrected the README authority/unique-answer distinction, synchronized the reference list and current replay instructions, and added target-binding and certificate boundary regressions.
- Recovered the corrupt supplementary Witten PDF from the official arXiv v4 source (https://arxiv.org/pdf/1001.2933v4), preserving its 127-page version identity. SHA-256: `d10e8d591b29284dcf029c2bde74b27bf76be98f957173eeb545d04e3f79cfd6`. The root verifier found no decompression errors; a benign font-metric warning is recorded separately. Recovery does not independently establish that paper's mathematics.
- Added replay dependencies and local notebook import bindings; normalized source imports and third-party typing boundaries for reproducible static checks.

Validation receipts are recorded in the F005 review output. Test counts and coverage are measured by the coordinated runtime gate; fresh Lean and final figure/PDF receipts are separate. Earlier entries below describe historical versions.

## Change Log — The Continuum Shadow (CODA-CS)

--- yaml
title: The Continuum Shadow (CODA-CS) — Change Log
subtitle: Continuum Re-Presentations that Descend to the Finite Calculus
file_name: paper_change_log.md
file_location: coda_atlas/F005_coda/cs/
status: Canonical
authority_effect: None
paper_id: CODA-CS
canonical_version: v1.2
### date: 2026-09-28

### 2026-09-13 — v1.1.0 Fourth-Round Peer Review Resolution (All Remaining Runtime Findings Resolved)

* [P1] Verification Family Shortening & Unchecked Target Fallback:
  * Immediate `tuple(test_signals)` snapshotting at both public entry points (`evaluate_query_authority` and `verify_bridge_admissibility`), making family iteration immutable and invariant to caller callback side effects (e.g. `family.pop()`).
  * Removed unchecked fallback and display-ID fallbacks in `evaluate_query_authority`; strictly required target signal's `snapshot_key` to be present in `verified_values`, returning `inhabited=False, refusal_code="UnverifiedSignalTarget"` if missing.
* [P2] Early-Exit Reporting Inaccuracies & CS-L1 Factorability:
  * In `verify_bridge_admissibility`, when a fibre collision is witnessed, immediately set `is_factorable = False` per CS-L1 contrapositive ($\neg\mathsf{FiberConstant} \implies \neg\mathsf{Factors}$).
  * Continued the full fibre constancy check across all signals even after an early decoder mismatch, preventing false certification of `is_fiber_constant=True` on unchecked signal prefixes.
* [P2] Manuscript Editorial Synchronization:
  * Updated Introduction refutation list and Section 7 limitations in `paper.md` and `coda_cs.tex` to refer to "query-authority witness" rather than "unique answer" or "an answer". Recompiled `coda_cs.pdf`.
  * Updated `paper_claim_ledger.md` and `docs/claim_code_map.yaml` row CS-D3 to cite dedicated test `test_cs_d3_refinement_composite_identity`.
* [P2] Quick Start Synchronization (`docs/000_quick_start.md`):
  * Replaced nonexistent monorepo paths with standalone package paths (`code/cs/tests`, `code/cs/generate_figures.py`, `lean4/`).
  * Replaced superseded GTTC/BRIDGE identifiers with active claim structure (`CS-D1`–`CS-D3`, `CS-L1`, `CS-T1`–`CS-T5`).
* [P2] Mutation Audit Traceability (`docs/coda_cs_mutation_audit.md`):
  * Replaced legacy pre-v1.1 test references with active test function names from `code/cs/tests/test_cs_injected_mutations.py` and `code/cs/tests/test_coda_cs.py`.
  * Documented 8 active killed mutants and scoped claim boundaries per Claim Hygiene Rule.
* [P2] Lean Lockfile Self-Containment (`lean4/lake-manifest.json`):
  * Excised stale external package entries and monorepo path escapes (`coda_reconstruction`, mathlib, etc.) via clean `lake update`, establishing `packages: []` with zero external dependencies.
* [P2] Human-Readable Package Description (`docs/descriptions.md`):
  * Replaced raw file list and HTML markup with clear, human-readable prose explaining the mathematical core, blurry photo analogy, refinement descent, and authority refusal boundaries.
* [P2] Companion Figure Panel 1 Clearance:
  * Increased Y-axis limit in `code/cs/generate_figures.py` to `(0, 2.0)`, providing generous vertical separation between the Refusal Code Key box and the bar annotations. Regenerated `public_export/fig1_authority_descent.png`.
* [P2] Comprehensive Test Suite & Standalone Verification:
  * Added 4 new regression tests in `code/cs/tests/test_coda_cs.py` (`test_cs_d3_refinement_composite_identity`, `test_decoder_cannot_shorten_the_declared_verification_family`, `test_fibre_collision_cannot_be_reported_as_factorable`, `test_early_decoder_mismatch_must_not_certify_unchecked_fibre_constancy`), bringing test suite to 27 passed.
  * Re-executed all Jupyter notebooks in fresh kernels; rebuilt and verified standalone archive `coda_cs_v1.1.zip`.

### 2026-09-13 — v1.1.0 Second-Round Peer Review Resolution (All Held Republication Items Resolved)

* [P1] Verified-Value Cache & Duplicate Signal Identifiers: Refused duplicate `signal_id` in `test_signals` by raising `ValueError` in `verify_bridge_admissibility`. Added `snapshot_key` property to `ContinuumSignal` and keyed `verified_values` to the signal's exact snapshot to prevent family-order dependency and cross-signal value leaks.
* [P2] Signal Sample Immutability: Replaced plain dictionary copy with `types.MappingProxyType` in `ContinuumSignal.samples`, strictly forbidding item assignment and deletion. Implemented custom `__hash__` and `__eq__` on `ContinuumSignal`.
* [P2] Strict Boolean Boundary on Policy Flags: Added explicit `isinstance(..., bool)` type guards to `has_terminalizer` (in `verify_bridge_admissibility` and `evaluate_query_authority`), `ShadowSlice` flags (`has_local_authority`, `is_finite`), and `ShadowTower.is_cofinal`, rejecting strings (such as `"false"`), integers (`1`), and non-booleans with `TypeError`.
* [P2] Manuscript Limitations and Section 5 Alignment: Removed "named witness that a packet with a false terminalizer flag does not determine a query" in Section 7 limitations, aligning with CS-T5 as an authority predicate refusal rather than mathematical nondetermination of query values. Updated Abstract, Section 5, and Section 6 in both `paper.md` and `coda_cs.tex`, and recompiled `coda_cs.pdf`.
* [P2] CS-T2 Evidence Mapping: Added dedicated `test_cs_t2_family_observation_equality` in `test_coda_cs.py` to test the pointwise family-observation equivalence in both directions, and updated `paper_claim_ledger.md` and `docs/claim_code_map.yaml` accordingly. Added regressions for solver edge cases, duplicate IDs, immutability, and boolean validation.
* [P2] Companion Figure Label Spacing: Replaced multi-line refusal labels at height 1.0 in Panel 1 with compact verdicts (`PASS\n0.0`, `REFUSED\n1.0`, etc.) and an inset refusal-code key box, eliminating label collisions.
* Distribution Verification: Re-executed notebooks, re-generated figures, updated checksums (`SHA256SUMS`, `MANIFEST.sha256`), and verified clean standalone extraction outside the monorepo.

### 2026-09-13 — v1.1 Republication Package Release Resolution (Initial Review Round)

* [P1] CS-T5 Alignment: Re-scoped Theorem CS-T5 statement, proof, and limitations in `paper.md` and `coda_cs.tex` to match the formal Lean predicate (`terminalizer_absence_blocks_query_authority`): missing terminalizer blocks query authority (HasQueryAuthority conjunction fails), clarifying that lack of authority is an administrative refusal rather than mathematical nondetermination of query values (which is governed by CS-T3).
* [P1] Standalone Independence: Eliminated external monorepo `omega_engine` dependency. Packaged standalone exact rational `cochain_presentation.py` (`LinearRepairProblem` and `QuotientDistanceCertificate`). Removed external `require «coda_reconstruction»` from `lean4/lakefile.lean`; formalized CS-D1..D3, CS-L1, CS-T1..T4 self-contained in `lean4/Coda/Cs/coda_cs_algebra.lean`. All 7 Lean modules build cleanly with 0 warnings, 0 errors, 0 sorries.
* [P1] Guard 4 Non-Empty Profile & Non-Vacuous Checks: Implemented non-empty profile check in `verify_bridge_admissibility`, returning `is_profile_surjective=False` and `R_NO_PROFILE` upon empty sample points; propagated actual boolean into reports. Fixed empty tower slices and empty test signals from passing vacuously.
* [P1] Claim Ledger & Proof Maps: Rebuilt `paper_claim_ledger.md`, `docs/claim_code_map.yaml`, and `docs/lean_claim_map.md` mapped strictly to the 9 active IDs (`CS-D1`–`CS-D3`, `CS-L1`, `CS-T1`–`CS-T5`). Preserved legacy GTTC/BRIDGE mappings in an explicit historical appendix. Corrected directional proof map to note contrapositive obstruction ($\neg C \implies \neg F$) rather than equivalence.
* [P2] Exact Rational Constructor Boundary: Added `__post_init__` to `ContinuumSignal` and `ProfileMap` rejecting floats and booleans with `TypeError` on keys, values, and coordinates; enforced immutable snapshot against dictionary mutation.
* [P2] Bound Verified Return Value: Captured verified query evaluation during admissibility verification and returned it directly in `evaluate_query_authority`, preventing stateful callable re-evaluation discrepancies.
* [P2] Companion Figure & PDF / LaTeX: Updated `generate_figures.py` with 3-panel figure: assigned diagnostic score Y-axis with no text overlaps, discrete left quadrature sum $7/8$ (endpoint $t=1$ has zero weight in left sum), and Boolean fibre collision diagram in $\mathbf{2}\times\mathbf{2}$. Fixed duplicate year "2026. 2026." in `coda_cs.tex` reference 3. Recompiled `coda_cs.pdf`.
* Version Synchronization: Harmonized software package version `1.1.0` in `pyproject.toml`, `CITATION.cff`, and Lake with manuscript `v1.1`.

### v1.0 (2026-07-25) — CODA Omega Tower Normalization

* Standardized primary paper identity as `CODA-CS — Continuum Finite-Shadow Tower` (legacy file: `paper.md`, $\Omega\kappa$, Layer 4).
* Defined cofinal shadow query authority $\mathsf{Auth}_\kappa(X;q) = \Sigma(\Lambda_0 : \mathsf{CofinalSubcat}(\Lambda)) [\prod_{\lambda \in \Lambda_0} \mathsf{Auth}_\lambda(q_\lambda(X)) \times \mathsf{Compat}_\chi(X,\Lambda_0)]$.
* Re-stated doctrine: continuum coherence is not authority; authority is finite-shadow, cofinal, certificate-compatible, and query-relative.
* Consolidated in-body version history into this companion change log.

### v0.1.0 (July 2026)

* Initial specification of Continuum Finite-Shadow Tower ($\Omega\kappa$).

### 2026-07-27 — CODA-CS Rip-Papers & CODA-CS-Q Bridge Integration

* Added §5b Mechanism Inventory Table and complete Part A Paper Rubric (Lead sentence, Why a researcher should care, Related work, Worked example, Falsifiability, What this does not claim).
* Integrated CODA-CS-Q Bridge central equivalence $q = \bar{q} \circ \operatorname{Prof}_{\Lambda_0} \iff \text{fiber constancy}$ (`BRIDGE-001` through `BRIDGE-008`).
* Verified Lean 4 mechanization (`001_gtcoda_cs_1_continuum_non_creation.lean` and `GttcQBridge.lean`) with zero `sorry`/`admit` and 0 custom axioms.
* Registered proof obligations on `proof_ledger_20260727.md`.

### 2026-09-12 — Woland High Arbiter & CS/A/GTLA Comprehensive Audit

* Standardized canonical title: `CODA-CS: Continuum Sieve — Finite-Shadow Tower and Refinement Law`.
* Excised all legacy occurrences of "General Theory of the Continuum" and aligned metadata across CITATION.cff, README.md, pyproject.toml, docs, and notebook.
* Applied strict claim hygiene (`RULE[user_global]`): purged un-scoped verbs and enforced explicit query-relative non-promotion boundaries.
* Verified test suite `coda_atlas/F005_coda/cs/code/cs/tests` passes cleanly (6/6 passed).

### 2026-09-13 — v1.1 Pre-Print: Architectural Standardization & Pedagogical Elevation

* Elevated canonical manuscript to `v1.1 Pre-Print` (`paper.md`, `coda_cs.tex`, `coda_cs.pdf`).
* Standardized title: `The Continuum Shadow (CODA-CS)` with subtitle `Continuum Re-Presentations that Descend to the Finite Calculus`.
* Added 3-sentence CODA architectural definition and 9-row layer table.
* Re-generated and compiled LaTeX (`coda_cs.tex`) and PDF (`coda_cs.pdf`) with standardized bibliography across CODA series.
* Completely overhauled Jupyter Notebooks (`000`, `001`, `002`) with visual signal plots, exact rational quadrature demonstrations, 16-query Boolean truth table verification, and pre-computed execution outputs.
* Consolidated bibliographic metadata into docs/references.md.
* Registered Zenodo new-version deposit upload 22730852 (new version of record 20482296 / concept 20482295) with DOI 10.5281/zenodo.22730852.
* Excised DOI and Zenodo references from manuscript text (`paper.md`, `coda_cs.tex`, `coda_cs.pdf`).
* Synchronized `docs/descriptions.md` into clean plain human text without HTML or LaTeX math syntax.
* Enforced runtime protections in `coda_cs_core.py`: immutable snapshotting of test signals, unverified target rejection, and complete fiber constancy checking.
* Synchronized `docs/000_quick_start.md`, `docs/coda_cs_mutation_audit.md`, and purged stale Lean lockfile entries.
* Rebuilt and verified `coda_cs_v1.1.zip` standalone package with zero monorepo dependencies.

<a id="part-csq"></a>

## CODA-CS-Q (was ANA-103)

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

The FiberWidth total-factor boundary is cited. The empty-source counterexample stays. Corollary CSQ-C1 records the obstruction lower bound under a supplied pseudometric.

### 2026-09-28 — release candidate 3.0.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

### 2026-09-27 — Publication review repairs

- Replaced stale fibre caching in the factor solver with one copied finite observation snapshot per solve. Profiles/query values are observed once per state, collision checks use those same pairs, and returned values are detached from mutable inputs.
- Required actual bool values for all four admission flags, including revalidation after mutation. ImagePoint now requires a profile binding and explicit supplied factor, and revalidates its witness before factor use.
- Added the actual Lean image-factor uniqueness statement. Corrected absent helper citations, the T3 abstract monotone-scale ceiling, the T4 Boolean analogue, and all zero-error claims requiring metric separation.
- Synchronized maps, ledgers, metadata, current finite schema, README and quick start; retired generator/exponential overclaims while retaining the discrete convenience definitions.
- Corrected figure source to use Prof(D), separately supplied total extension data, and all eight admission checks; kept floats out of the bibliography. Bound notebooks to local modules and migrated their factor calls.
- Added stale-state, changed-projector, truthy-flag, witness-binding, returned-value, and exact-solver regression tests. Current binary recovery and verification receipts are maintained by the release audit.

Validation receipts are recorded in the F005 review output. Test counts and coverage are measured by the coordinated runtime gate; fresh Lean and final figure/PDF receipts are separate. Earlier entries below describe historical versions.

## Change Log: CODA-CS–Q Bridge Factorization Theorem via Algorithm Prime 000

All notable updates, structural reorganizations, and Lean4 additions for `paper.md` are documented in this file.

---

### 2026-07-26 — Initial Creation (v0.1)

* Created `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`, and `GttcQBridge.lean`.
* Formulated the CODA-CS–Q Bridge Factorization Theorem ($q = \bar{q} \circ \operatorname{Prof} \iff \text{fiber constancy}$).
* Established 14-tuple Bridge Packet $\mathcal{B}_q$ under 8-step `BridgeAdmissible` conditions.
* Formalized continuum laws as infinitesimal generators of finite transport semigroups.

### 2026-07-26 — rip-papers improver

* Added Part-A hygiene: Why care, Falsifiability, References (and §5b primitives where missing).
* No claim status upgrade.

### 2026-07-26

* Added research library shelf link (`_support/library_shelf.md`) from reindexed LIB corpus.

* **v0.4 (2026-07-26):** Phase C Kernel No-Smuggling hygiene complete. Primitive Difference status updated to CONSTRUCTION; typed residual handoff capsule attached; claim ledger retargeted.

### 2026-07-31 — Honesty demotion + residual advance (v0.6–v0.9 ledger)

* **v0.6:** Demote iff overclaims; BRIDGE statuses PARTIAL / OPEN / DEFINED.
* **v0.7:** Image reverse mechanized (`ImagePoint`, image iff).
* **v0.8:** `BridgePacket14` + `BridgeAdmissible8` typed projectors.
* **v0.9:** Named terminalizers Lean+Python; authority τ OPEN.

### 2026-08-01 — Paper hygiene to ledger v0.9 + contract skeleton

* **Paper body** rewritten to match claim ledger v0.9 (forward + image reverse; TYPED_8_STEP/14_SCHEMA; named τ; ENC hedges; claim-id index filenames).
* **Nonclaims** expanded (total-β reverse, FINITE_* fence, no seal/twin/PROD).
* **Nomos skeleton:** `omega_contracts/.../math/coda_cs_q_bridge.contract.yaml` (mathematical_wip, skeleton_only, no PROD).
* No claim status upgrade beyond ledger v0.9.

* **v0.9 land note (2026-08-01):** Nomos-shaped skeleton parked at docs/coda_cs_q_bridge.contract.skeleton.yaml (not under omega_contracts/math/ yet) because pre-commit v1 corpus gate currently fails estate-wide on concurrent nomos_debate_NOT_CANONICAL fields. Skeleton remains skeleton_only. No OMEGA_SKIP_V1_GATE.
* **Genesis Citation Pinning:** Pinned all citations to Genesis derivation repository (`dbccpage/19L57G1`) strictly to frozen tag `sealed-derivation-v1` (commit `3100c4e`).

### 2026-09-07 — PR #224 review repair

* Removed `coda_cs_q_change_log.md`, a byte-identical duplicate of this file added
  alongside it during the `cs_q_bridge/` -> `cs_q/` rename. This file remains the
  package's only change log.

### 2026-09-12 — Public math note (v3.0.0)

* Rewrote `paper.md` as a short public note: image factorization
  iff fibre constancy, $2\varepsilon$ collision bound, Lipschitz access,
  two-dot midpoint collision, image reverse versus total extension.
* Subtitle is factorization / samples, not generator semigroups.
* Notebooks: `000_two_dots_do_not_make_a_curve`,
  `001_when_a_blurry_view_still_answers`,
  `002_nearby_inputs_nearby_answers`. Removed
  `000_inline_code_companion` and `001_reviewer_coda_cs_q`.
* Named terminalizers remain in package Lean; general authority
  terminalizers are not proved. H3'' glue is not proved. Generator
  semigroups / Hamilton–Jacobi are not theorems of the note.

### 2026-09-18 — Republication Remediation (v3.0.0)

* **Title & Metadata Reconciliation:** Reconciled canonical title to `Finite Profile Factorization and Sampling Limits (CODA-CS-Q)`, subtitle to `Image factors, decoder bounds, and missing-value obstructions`, canonical version `v3.0.0`, release date `2026-09-18`.
* **Metric Separation Correction (B1):** Corrected Theorem CSQ-T2 zero-error inference in manuscript and Lean. Clarified that $\operatorname{dist}(q(x), q(y)) = 0$ in a general pseudometric does not imply value equality without the metric separation axiom. Mechanized `Coda.CSQ.metric_zero_error_implies_equality` and constructed indiscrete pseudometric countermodel `Coda.CSQ.pseudometric_zero_error_does_not_imply_equality`.
* **Self-Contained Lean 4 Project:** Excised external monorepo require path from `lean4/lakefile.lean`. Formalized all 5 paper theorems (`Coda.CSQ.exact_on_image`, `approximate_collision_bound`, `lipschitz_access`, `samples_not_query`, `whole_codomain_needs_extension`) self-contained in `lean4/Coda/CsQ/Algebra.lean`. All lake modules build cleanly with 0 `sorry` and standard kernel axioms.
* **Engine Façade & Package Isolation:** Replaced legacy 1,305-line `coda_cs_q_engine.py` with a clean backwards-compatible façade re-exporting `coda_cs_q_bridge_core.py` symbols. Vendored exact rational quotient distance solver in `code/shared/cochain_presentation.py`, eliminating ambient monorepo `sys.path` escapes.
* **Mathematical Decision Tree Figure:** Updated `generate_figures.py` to render a genuine conditional decision tree (fiber constancy test, collision witness extraction, canonical image factor, total extension audit, and terminal agreement) and embedded it into recompiled 7-page PDF.
* **Claim Ledger Overhaul:** Aligned claim ledger 1-to-1 with paper theorems CSQ-T1 through CSQ-T5, attaching explicit hypotheses, discrete bounds, Lean theorems, and legacy bijection.
* **Linter & Test Hygiene:** Resolved 100% of ruff and mypy issues with zero blanket suppressions; 100% pytest suite passes over 8 workers.
* **Scope:** No operational authority is conferred.

<a id="part-q"></a>

## CODA-Q (was ANA-102)

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

The exact finite track is separated from the analytic track. Ordinary uniform continuity is not an executable modulus. Aleph Completion.lean is not metric completion. CODA-Q is not a quantum reading.

### 2026-09-28 — release candidate 3.1.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

### 3.1.0 — 2026-09-27 — current metric-completion package

The current paper is metric completion and midpoint enclosure. Reconciled its identity across active files, replaced obsolete quarantine/quantum summaries and nonexistent APIs with current references, corrected the standalone test command, and narrowed Q-AUTH1 to the actual local sum/guard declarations. Retained the old ledger as explicitly historical provenance. Sample mappings are immutable and the zero distance of a midpoint to itself is named midpoint_self_distance; error_bound remains the half-width bound for the enclosed point. Added exact-scalar/immutability/figure-CLI regression targets. Stored outputs and old build claims do not constitute a fresh replay of this revision.

---

## Change log — paper

paper: paper.md
programme: 001_coda
authority_effect: None

| Date | Change | Actor |
|------|--------|-------|
| 2026-07-24 | Change log companion created (estate §5c layout repair). No claim status change. | lib-coda-librarian |
| 2026-09-12 | Publication readiness & quantum foundations audit pass: finite quantum obstruction calculus scoping, discrete projector decompositions, exact state defect bounds, claim hygiene, zenodo metadata. | worker_q_csq_foundations |

**Note.** Version history and release notes live only here — not in the paper body or claim ledger.

### 2026-07-25

* Claim-ID body index packaging: ensure every ledger claim ID appears as a body substring.
* AuthorityEffect None; no OPEN→PROVED flip.

### 2026-07-26 — Absorb 008 dual-home shell `010_information_q_and_gtoc`

* Absorbed thin runtime dual-home packaging from `008_engine_runtime/010_information_q_and_gtoc.md` (Information, Q & GTOC).
* Source triple parked under `008_engine_runtime/_support/absorbed_to_001_coda/`.
*  Packaging only — no OPEN→PROVED, no GlobalGreen.

### 2026-09-12 — Publication Readiness & Quantum Foundations Audit Pass

* **Finite Quantum Obstruction Calculus Scoping (§8.5, Q-A10a–c):**
  * Strictly scoped quantum obstruction calculus to finite-dimensional Hilbert spaces $\mathcal{H} \cong \mathbb{C}^d$ ($d < \infty$).
  * Formalized discrete orthogonal projector decompositions (PVMs): $\sum_{i=1}^k \Pi_i = I_d$, $\Pi_i \Pi_j = \delta_{ij} \Pi_i$.
  * Formalized exact state defect bounds: normalized trace distance $D_{\mathrm{tr}}(\rho, \sigma) = \frac{1}{2}\|\rho - \sigma\|_1 = \max_{0 \le \Pi \le I_d} \operatorname{Tr}(\Pi(\rho - \sigma))$ with discrete dual witness $W = \Pi_+ - \Pi_-$ certifying zero duality gap.
  * Established strict finiteness fence against ungrounded continuum overclaims (infinite-dimensional $C^*$-algebras, continuous spatial fields, continuous path integrals remain unadmitted Q-debts).
* **Claim Hygiene & Hype Excision:**
  * Excised all forbidden hype verbs ("proves", "merely", "guarantees") across `paper.md` and `coda_q_core.py`.
  * Confirmed zero deprecated "General Theory" phrases throughout package.
* **Claim Ledger Refinement (`paper_claim_ledger.md`):**
  * Attached explicit hypotheses and exact discrete bounds to QM residual-density claims (`Q-A8t`–`Q-A8ad`) and `Q-A10`.
  * Registered `Q-A10a` (discrete projector scoping), `Q-A10b` (exact state defect bounds), and `Q-A10c` (continuum non-promotion fence).
* **Package Infrastructure & Verification:**
  * Added `DiscreteProjectorDecomposition` and `StateDefectBound` to `coda_q_core.py`.
  * Updated `README.md` with publication architecture and test commands.
* No authority constructor added; no `OPEN` $\to$ `PROVED` status flips.

<a id="part-a"></a>

## CODA-A (was ANA-101)

### 2026-12-28 — CODA pass III return audit corrections

AuthorityEffect: None.

Two wording corrections, both restoring the author's own fixed forms recorded in ANA-100 (CODA-19 and the runtime-stage architecture table):

- `paper.md` head sentence: the CODA expansion read "Calculus of Obstruction, Descent, and Authorization"; corrected to "Authority". ANA-100 CODA-19 fixes the expansion as Authority and records the Authorization expansion as withdrawn.
- `paper.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. The one prose reference "(Layer 9)" now reads "(runtime stage 9, the GTLA architecture)". No row content changed.

Deposited PDF, TeX, and checksum manifests were not regenerated.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

A-T8 is retired from the active account and kept as a historical commitment. The projection representative C(a,b)=(a+2b,0) on x=(0,1) is recorded as distinct from the minimum-norm residual.

### 2026-09-28 — External review documentation repairs (P2 & P3)

- **P2 (Firewall comment scoping):** Corrected docstring comments in `T02ResidualNonCreation.lean` and `T03ToyAnomalonWitness.lean` from "no map sends every residual object to authority" to "residual possession alone does not imply object-level authority," matching the exact formal statement `¬ (∀ X : GtlaObject, HasResidual X → ObjAuth X)`.
- **P3 (Census replay instructions):** Added `lake env lean Census.lean` to `docs/000_quick_start.md`, `README.md`, `paper.md`, and `coda_a.tex`, providing complete replay instructions across all 73 declarations in the formal axiom census.

### 2026-09-27 — Publication review repairs

- Synchronized Markdown and TeX for the retyped A-T8 commitment and corrected A-T9; added finite rational coordinate and l1-norm hypotheses and retained the missing-image counterexample.
- Stated the exact Lean ceiling of A-T7 (unique underlying quotient function), and supplied the scalar-linearity calculation in prose. Replaced stale declaration/test mappings with existing names.
- Corrected the projection hypothesis in the README, replaced unverified companion DOI/version relations with immutable repository citations, and labeled the old selected-declaration axiom transcript as historical.
- Declared replay dependencies, bound notebooks to package-local modules, adjusted the projection label placement, and added dimension, certificate-tamper, and exact-arithmetic regressions.

Validation receipts are recorded in the F005 review output. Test counts and coverage are measured by the coordinated runtime gate; fresh Lean and final figure/PDF receipts are separate. Earlier entries below describe historical versions.

---
title: "CODA-A: Residuals of Projections, Kernels, and Cokernels Change Log"
file_name: paper_change_log.md
file_location: coda_atlas/F005_coda/a/
status: Canonical
authority_effect: None
paper_id: CODA-A
canonical_version: v0.1.0
### date: 2026-09-18

## Change Log — CODA-A: Residuals of Projections, Kernels, and Cokernels

### 2026-09-23 — A-T9 restated; A-T8 retyped (external review)

- **A-T9 withdrawn in place and restated.** The old statement related a projection $C$ and a repair map $d_0$ that were never tied together. It fails on $V = \mathbb{Q}$, $C = I$, $d_0 = d_1 = 0$, $x = 1$, and it wrote $\ker C \subset V/\operatorname{im} C$, confusing a subspace with a quotient. The restatement adds $\operatorname{im} C = \operatorname{im} d_0$ and proves retention from A-T4a and A-T6. The register and `CLOSED_RESIDUAL` clause is moved to an implementation note.
- **New test** `code/a/tests/test_a_t9_retention.py`: the counterexample, the running example, and 40 random exact instances. The ledger's former evidence, `test_layer6_a_residue_cokernel_accounting`, checked a message and is withdrawn.
- **A-T8 retyped** from THEOREM to DECLARED COMMITMENT; the `apps/coda/domain/layers/layer6_a.py` citation is withdrawn.
- `SHA256SUMS` and `MANIFEST.sha256` regenerated from the committed (LF) blobs. They were already stale for `paper.md` and `paper_claim_ledger.md` before this entry.

### The Anomalon as a Typed Leftover

### 2026-09-18 — Republication Review Remediation (v0.1.0 Release Candidate)

- **B1 — Quotient Universal Uniqueness Enforced:** Enforced surjectivity requirement $\operatorname{rank}(\pi) = \operatorname{rows}(\pi)$ and absence of free parameters in `quotient_universal_factor`. Rejects non-surjective and rank-deficient quotient maps (e.g. zero-map counterexample), guaranteeing unique exact rational factors.
- **B2 — Honest Quotient Distances (No Sentinels):** Eliminated fabricated sentinel values (`1` and `3/4`). Administrative states (`RefusedClosure`, `LiftRequired`) now carry `quotient_distance = None`. Mathematical states (`ClosureAbsorbed`, `ClosedResidual`, `OpenResidual`) compute exact $\ell^1$ distance via `LinearRepairProblem.quotient_l1_distance` prior to classification.
- **B3 — Boundary Validation & Result Invariants:** Enforced strict boolean typing on `pending_lift`, validated column dimensions for $d_1$ even when $d_1$ has zero rows, required strictly positive distance for `ClosedResidual` and `OpenResidual` (distance 0 reserved for `ClosureAbsorbed`), and enforced non-empty strings on IDs and refusal reasons.
- **B4 — Lean Direct-Sum Splitting Mechanization:** Formally mechanized internal direct-sum splitting $V = \operatorname{im}(C) \oplus \ker(C)$ (`direct_sum_decomposition` and `direct_sum_unique`) in `lean4/CodaReconstruction/A.lean` and `lean4/Coda/A/coda_a_algebra.lean` with zero extra axioms. Split `A-T4` into `A-T4a` (fixed set) and `A-T4b` (splitting) in claim ledger.
- **B5 — Replayable Lean Build & Axiom Receipt:** Validated clean `lake build` (10/10 jobs). Generated and recorded exact axiom audit receipt (`lean4/axiom_report.txt`) verifying standard Lean 4 kernel axioms `{propext, Quot.sound}` only.
- **B6 — Hermetic Test Invocation:** Added `code/a/tests/conftest.py` ensuring `code/a/` is resolved hermetically on `sys.path`. Clean `python -m pytest code/a/tests` runs out of the box without manual environment flags. Expanded test suite to 31 tests.
- **B7 — Release Inventory Integrity:** Rebuilt release candidate manifest, checksums, toolchain files, and receipts into a fully verified, self-contained bundle.
- **M1 — Figure 1 Arrow Topology Repaired:** Corrected quotient map arrow $q : V \to V / \operatorname{im}(C)$ in `code/a/generate_figures.py` to originate from the ambient $V$ box rather than $\operatorname{im}(C)$. Added inclusion $\iota : \ker(C) \hookrightarrow V$ and re-exported `public_export/fig1_projection_cokernel.png`. Added semantic figure test.
- **M2 — Disentangled Residual from Project-Specific Anomalon:** Scoped "Anomalon" at first use in Introduction strictly to the `ClosedResidual` terminal state in discrete cochain complexes ($d_1 x = 0$, dist $> 0$). Removed ambient references to undefined operational layers.
- **M3 — Complete Refutation Suite:** Expanded Introduction refutation list to provide explicit falsification conditions for each theorem A-T1 through A-T7 (including fixed set/image for A-T4a, direct-sum splitting for A-T4b, and quotient factorization for A-T7).
- **M4 — Stale Specimen Material Excised:** Excised `reproduce_section_14_worked_example`, `macdonald_*`, and replaced with clean `reproduce_worked_example` using canonical cochain specimen IDs.
- **M5 — Notebook Ancestor-Path Injection Removed:** Excised `parents[2]` sys.path injection from all three companion notebooks (`000`, `001`, `002`). Re-executed all notebooks sequentially from package root and preserved verified execution outputs.
- **M6 — Quotient Section Contract Clarification:** Clarified docstrings and manuscript text that `induced_quotient_section` computes the canonical residual representative in $\ker(C)$, whose representative independence modulo $\operatorname{im}(C)$ is established by Theorem A-T6.

---

### Historical Evolution (Archive)

#### 2026-09-12 — Woland High Arbiter & CS/A/GTLA Audit

- Explored preliminary residual note and aligned metadata across CITATION.cff and docs.

#### 2026-08-29 — Comedy Specimens & Narrative Fences

- Added exploratory §14 specimens (moth, heckler) evaluating whether non-act fences could type humor. Replaced by the 7-theorem linear algebra core.

#### 2026-07-25 — Initial Specification

- Initial exploration of typed residual taxonomy and authority disjointness.

<a id="part-or"></a>

## CODA-OR (was ANA-105)

### 2026-12-28 — CODA pass III return audit corrections

AuthorityEffect: None.

Three wording corrections, each restoring a form the package or the series already fixes:

- `paper.md` head sentence: the CODA expansion read "Calculus of Obstruction, Descent, and Authorization"; corrected to "Authority". ANA-100 CODA-19 fixes the expansion as Authority and records the Authorization expansion as withdrawn.
- `paper.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. No row content changed.
- `paper_claim_ledger.md` Paper Identity line: canonical version read "v1.0 Pre-Print"; corrected to "v1.0.1 Pre-Print", matching `paper.md` and this log's 2026-09-28 release candidate 1.0.1 entry.

Deposited PDF, TeX, and checksum manifests were not regenerated.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

OR-T8 is a scope refusal, not an impossibility theorem. OR-T9 uses the FDA and GTLA standing vocabulary. The pairwise Boolean obstruction and the LGGR series are cited.

### 2026-09-28 — release candidate 1.0.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

Change Log — Omniversal Re-Presentation (CODA-OR): Re-Presentations Transport Rules

### 2026-09-27 — republication corrections

Include object/sieve/arrow target agreement in Lean HasAuthority with concrete invalid and valid regression examples. Retype OR-T9 as scope fence; narrow OR-T10 to external policy. Correct local proof/notebook/test pointers and use Lake version 1.0.0. Wrap chart display labels; regenerate TeX/PDF from canonical Markdown.

## Verification results are recorded separately after execution; source edits alone do not close findings.

--- yaml
title: Omniversal Re-Presentation (CODA-OR) Change Log
file_name: paper_change_log.md
file_location: omega_engine/research/published/001_coda/
status: Canonical
authority_effect: None
paper_id: CODA-OR
canonical_version: v1.0 Pre-Print
legacy_filename: paper.md
### date: 2026-09-18

### 2026-09-23 — OR-T10 retyped; OR-T9 and OR-T4 notes (external review)

* **OR-T10** is retyped from THEOREM / MECHANIZED to DECLARED POLICY / HALT GUARD, withdrawn in place. Its cited file never exhausted a budget, and the "> 3.0 s" figure belonged to one app configuration. The ledger now cites two `apps/coda` tests that do exhaust a budget, typed CHECKED-FINITE.
* **OR-T9** loses its `apps/coda` citation, which tested empty-sieve refusal, a different property.
* **OR-T4** gains an implementer note: check $d_1 d_0 = 0$ before scoring $\Gamma_2$.
* `SHA256SUMS` and `MANIFEST.sha256` regenerated from the committed (LF) blobs. They were already stale for `paper.md` and `paper_claim_ledger.md` before this entry.

### v1.0 Pre-Print (2026-09-18) — Deposit Audit Remediation & Claim Alignment

* **Claim Ledger Realignment:** Rebuilt active claim matrix in `paper_claim_ledger.md` directly around the manuscript's actual definitions (**OR-D1–OR-D4**) and eight theorem statements (**OR-T1–OR-T8**). Subsumed and moved legacy GTOR claims (GTOR-01 through GTOR-21) to an explicit Historical & Research Obligations appendix with No operational authority is conferred.
* **Title & Metadata Normalization:** Re-anchored canonical package title to `Omniversal Re-Presentation (CODA-OR): Re-Presentations Transport Rules` (version `v1.0 Pre-Print`, status `first public preprint`), synchronizing `paper.md`, `coda_or.tex`, `zenodo_metadata.json`, `CITATION.cff`, `README.md`, and `pyproject.toml`.
* **Target Binding Invariants:** Enforced strict target binding across `SupportArrow`, `SupportSieve`, and `ComparisonObject`: $\text{sieve.target} = \text{object.id}$ and $\forall u \in \text{arrows}, u.\text{target} = \text{object.id}$. Mismatched targets raise `ValueError` at construction.
* **Figure Script Target Repair:** Fixed teaching fixture target mismatch in `generate_figures.py` where `sieve_valid` targeted `X_valid` while the object was named `X_cert`. Each fixture object now binds strictly to its own designated sieve target.
* **Exact Rational Differential Matrix Entries:** Enforced scalar validation across all entries of $d_0$ and $d_1$ in `EnrichedEnvironment.__post_init__`, strictly raising `TypeError` on IEEE 754 floating point numbers, booleans, and sympy symbols.
* **Defensive Matrix Immutability:** Enforced immutable snapshot copies (`sympy.ImmutableMatrix`) in `EnrichedEnvironment` ($d_0, d_1$) and `DiagramDefectResult` (`raw_defect`, `boundary_image`, `repair_2cell`), preventing post-construction alias mutation from altering complex nilpotence or classification evidence.
* **Indeterminate Closure Refusal:** In `classify_diagram_square`, indeterminate closure ($d_1 \delta$ neither provably zero nor non-zero) raises `ValueError` rather than converting `None` to open defect.
* **Protected Skeleton Input Discipline:** Normalized `ProtectedSkeleton.elements` to an immutable tuple of non-empty strings. Replaced permissive `loss_ledger is None` check with validation requiring non-empty string ledgers; empty strings raise `SilentMutationRefusal`.
* **Standalone Package Decoupling:** Vendored `cochain_presentation.py` locally into `code/or_/`, eliminating monorepo imports and removing `../../..` repository path escapes from `pyproject.toml`.
* **Interactive Notebook Assertions:** Added executable mathematical assertions to Jupyter notebooks `000` (pair gluing and incompatible countermodel), `001` (4-case square defect verification and exact repair equation), and `002` (empty support, missing terminalizer, mixed component refusals, and $L_1$ vs least-squares $L_2$ squared residual distinction). Executed all notebooks and committed output cells.
* **Isolated Figure Test Loading:** Updated `test_or_generate_figures.py` to use `importlib.util` isolated loading and verify semantic target-binding invariants behind the figure.

### 2026-09-12 — Koroviev Edge Case Critic & MUR/OR Auditor Modernization

* Modernized primary monograph title to: `CODA-OR: Observer Relativity — Gluing criterion, pair compatibility, and observer-relative quotients` (version `v3.0.0`).
* Excised legacy occurrences of "General Theory of Omniversal Representation", un-scoped "General Theory", and sweeping metaphysical claims. Clarified observer relativity, pair compatibility, and observer-relative quotients.
* Reframed all 25 claims in `paper_claim_ledger.md` (GTOR-01 through GTOR-05 and all 20 body claims GTOR-1 through GTOR-21) with explicit hypotheses, proof mechanisms, precise defect bounds, and edge cases.
* Verified zero-float adherence: strictly exact rational arithmetic (`sympy.Rational` / `fractions.Fraction`) across all defect classifications and quotient distances; floats strictly forbidden.
* Resolved figure generation test collision with `importlib.util` isolated loading in `test_or_generate_figures.py`. Verified 100% clean test pass across all 23 tests in `mur/code` and `or/code`.

### 2026-07-27 — CODA-OR Rip-Papers & Lean Mechanization Audit

* Added `5b Mechanism Inventory Table and complete Part A Paper Rubric.
* Verified Lean 4 mechanization with `lake build GtorCompletion` (0 `sorry`/`admit`, 0 custom axioms).
* Registered proof obligations on `proof_ledger_20260727.md`.
* Pinned Genesis derivation citations strictly to frozen tag `sealed-derivation-v1` (commit `3100c4e`) of `dbccpage/19L57G1`.

### v1.0 (2026-07-25) — CODA Omega Tower Normalization

* Standardized primary paper identity as `CODA-OR — Comparison Envelope` (legacy file: `paper.md`, $\Omega\mathfrak{O}$, Layer 3).
* Established authority-support sieve $\operatorname{Supp}_{\mathsf{Auth}}(X) = \{u: A \to X \mid A \in \Omega_\chi, A \text{ has inhabited authority}, \chi_u \downarrow\}$.
* Title explicitly uses *Comparison Envelope* over omniversal representation.
* Consolidated in-body version history into this companion change log.

### v0.1.0 (July 2026)

* Initial specification of Comparison Envelope ($\Omega\mathfrak{O}$).

<a id="part-fda"></a>

## CODA-FDA (was ANA-107)

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

Terminal soundness under the canonical embedding is a sufficient implication. The converse is not claimed. FDA's seven guards are not Aleph SevenGuards.

### 2026-09-28 — release candidate 0.1.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

---

### 2026-09-28 — peer review remediation (P1 & P2 fixes)

- **ExactnessCertificate Float Firewall & Immutability**: Hardened `ExactnessCertificate.verify()` with strict scalar domain validation (`_is_exact_rational_scalar`), structural shape checking, and defensive `ImmutableMatrix` attribute conversion, rejecting float and SymPy Float witnesses (reproduced at N=2^60 where floating approximation certifies false exactness).
- **Compatibility Authorization Gate Hardening**: Enforced certificate validation (`verify()`) and distance consistency reconciliation (`(cert.distance == 0) == guards.zero_residual_mass`) inside `evaluate_authority()`. Added `__post_init__` strict boolean validation across all seven fields of `HaltGuards`, strictly rejecting non-boolean truthy values (e.g. `deterministic="False"`).
- **Strict Candidate Identity Binding for Guard $g_5$**: Disallowed falling back to bare counts when candidate IDs are omitted for a declared candidate packet. Enforced count consistency between `candidates_checked` and `len(checked_candidate_ids)` in `GuardEvidence`, preventing unverified count authorization and candidate set mismatch.
- **Import Order Independence**: Replaced circular top-level pipeline re-exports in `coda_fda_core` with PEP 562 lazy `__getattr__` module exports, eliminating process import order dependence between `coda_fda_pipeline` and `coda_fda_core`.
- **Test Suite**: Added 5 dedicated peer review regression tests (`code/fda/tests/test_review_regressions.py`). Total tests: 106 passed.

### 2026-09-27 — republication corrections

Bound every candidate certificate to its cochain and repair map; aggregate maximum residual; measure stage-boundary skeletons and declared lifts; make skipped replay fail; store canonical immutable traces. Replace absent-input mapping with Option/SuppliedAuthority. Withdraw FDA-T9 categorical no-map claim with singleton-functor countermodel. Clarified relationship between operational standing (FDA-D2) and regime standing (Standing_R), restricted soundness claims to the regime model, and defined canonical regime embedding R_Pi. Synchronized PDF date (2026-09-27) and modernized Lean 4 file paths (GtfdaAuthorityCore.lean, FDA.lean, Algebra.lean, Core.lean). Documented both MANIFEST.sha256 and SHA256SUMS in README. Regenerate TeX/PDF from the corrected Markdown before release.

Verification results are recorded separately after execution; source edits alone do not close findings.
title: "CODA-FDA: Finite Descent Authority Change Log"
file_name: "paper_change_log.md"
file_location: "coda_atlas/F005_coda/fda/"
status: "Preprint"
authority_effect: "None"
paper_id: "CODA-FDA"
canonical_version: "v0.1.0"
### date: "2026-09-27"

## Change Log — CODA-FDA: Finite Descent Authority

### 2026-09-23 — FDA-T9 to FDA-T12 retyped (external review)

* The ledger cited four Lean declarations that do not exist in `lean4/Coda/Fda/gtfda_authority_core.lean`: `GTFDA.coproduct_separation`, `GTFDA.role_non_impersonation`, `GTFDA.authority_gap_fence` and `GTFDA.authority_typing_boundary`. These pointers are withdrawn in place. FDA-T9 is now a PROPOSITION whose refusal summand is FDA-C1; FDA-T10 is a POLICY; FDA-T11 and FDA-T12 are SCOPE FENCES. The paper's §7.5 headings say the same.
* `docs/lean_claim_map.md` records that FDA-T9 to FDA-T12 have no Lean declarations.
* README names `derive_guards` as the reference guard derivation, and says that the `apps/coda` guard list is a different one.
* `SHA256SUMS` and `MANIFEST.sha256` regenerated from the committed (LF) blobs. They were already stale for `paper.md` and `paper_claim_ledger.md` before this entry.

### v0.1.0 — 2026-09-18 (Republication Remediation Pass)

- **Release Identity Unification**: Unified title as *Finite Descent Authority: Packets, Pipelines, and Seven Halt Guards (CODA-FDA)*, subtitle *A proposal is not a decision*, version `v0.1.0`, status `Preprint`, and date `2026-09-18` across Markdown, LaTeX, PDF, claim ledger, change log, `pyproject.toml`, `lakefile.lean`, `CITATION.cff`, and `zenodo_metadata.json`.
- **Computational Self-Containment**: Vendored standalone `cochain_presentation.py` in `code/fda/`, eliminating monorepo `omega_engine` dependencies. Removed all `repo_root` directory escapes from `pyproject.toml`, `tests/`, and `generate_figures.py`.
- **Honest Attestation Framework**: Explicitly reframed Python companion as a policy evaluator over caller-supplied attestations rather than an operational pipeline runner. Added explicit non-authority scope fence in abstract and limitations.
- **Strict Boolean Type Invariant**: Enforced `type(val) is bool` across all boolean evidence fields in `GuardEvidence` / `GuardAttestations`, strictly rejecting strings (e.g. `"False"`), integers, and containers.
- **Guard $g_3$ Repair**: Defined $g_3$ (`zero_residual_mass`) as exact rational vanishing (`residual_mass == 0`). Integrated strict validation of supplied `residual_certificate` with distance match checking and refusal on contradictory evidence.
- **Guard $g_5$ Candidate Identifier Binding**: Bound $g_5$ to the declared packet's candidate identifier set (`evaluator_class_e`), preventing arbitrary counts from certifying exhaustiveness.
- **Formal Refusal Taxonomy**: Implemented `RefusalCode` enum (`R_nopacket`, `R_candidate`, `R_unreplayable`, `R_contradictory_evidence`, `R_obstruction`).
- **Lean 4 Self-Containment**: Vendored `CodaReconstruction.Foundations` and `CodaReconstruction.FDA` directly in `lean4/CodaReconstruction/`, allowing `lake build` to elaborate with zero external dependencies, 0 sorry stubs, and axioms strictly within `{propext}`. Emitted axiom audit receipt to `lean4/axiom_report.txt`.
- **Claim Ledger Rewrite**: Rewrote `paper_claim_ledger.md` to map paper claims 1-to-1 (FDA-D1–D3, FDA-T1–T8, FDA-C1, FDA-P1). Excised ungrounded authority-origin cochain foundation claims, properly framing the $L_1$ quotient solver as an external scalar calculator.
- **Manuscript Scholarly Revisions**: Added explicit in-text citations to Martin-Löf [1], Necula [2], CODA-FOC [3], Schrijver [4], and Boyd–Vandenberghe [5]. Corrected layer architecture wording to "eight operational layers, FOC through A, under the GTLA meta-architecture". Replaced "a genuine terminal" with "a terminal-branch value".
- **End-to-End Pipeline Integration Harness**: Added `coda_fda_pipeline.py` implementing the operational 4-stage pipeline (`route` -> `descend` -> `verify` -> `terminalize`) matching Lean 4 `FDA.lean`, serialized `PipelineTrace`, and automated `GuardEvidence` extraction directly from execution records. Added 7 integration tests in `test_fda_pipeline_integration.py`.
- **Test Suite Verification**: Clean-environment test run: `python -m pytest code/fda/tests -v` passed with 30 passed, 0 skipped, 0 deselected across all 4 test suites.
- **Notebook Replay**: Replayed all 3 Jupyter companion notebooks with verified stored outputs.
- **PDF Rebuild**: Recompiled `coda_fda.pdf` (7 pages) with updated title, author, subject, keywords, and reference URLs.
- **Documentation Consolidation & Checksum Simplification**:
  - Consolidated supporting documentation into three maintained core documents: `README.md`, `paper_claim_ledger.md`, and `paper_change_log.md`.
  - Merged `docs/000_quick_start.md` (prerequisites, one-command test commands, notebook routes) and `docs/descriptions.md` (component table with explicit module boundaries) into `README.md`, retiring the standalone files.
  - Merged `docs/coda_fda_nonclaims.md` (vocabulary fences, scope boundaries, open obligations) and `docs/coda_fda_mutation_audit.md` (reconciled fault injection mutation matrix, candidate identifier binding for $g_5$) into `paper_claim_ledger.md`, retiring the standalone files.
  - Retired stale `docs/claim_code_map.yaml` (v3.0.0 registry with conflicting claim IDs and ungrounded 'authority origin' claim) in favor of the unified claim ledger.
  - Removed empty placeholder files `code/fda/.gitkeep`, `code/fda/tests/.gitkeep`, and `lean4/.gitkeep`.
  - The v0.0.4 envelope used a single `SHA256SUMS`; the current release restored `MANIFEST.sha256` and verifies both manifests against the archive.

### v0.0.3 (2026-09-12) — CODA Modernization & Discrete Cochain Reframing

- Excised legacy naming in YAML capsules and references.
- Pinned citations to the Genesis derivation repository (`dbccpage/19L57G1`) strictly to frozen tag `sealed-derivation-v1` (commit `3100c4e`).
- Added initial `zenodo_metadata.json`.

### v0.0.2 (2026-07-31) — MUB Package Scaffolding

- Scaffolded dedicated MUB paper directory structure for `001_coda_fda`.
- Created initial docs, quick start, and test suite.

### v0.0.1 (2026-07-25) — Initial Tower Normalization

- Initial specification of Finite Descent Authority Gate.

<a id="part-gtla"></a>

## CODA-GTLA (was ANA-109)

### 2026-12-28 — CODA pass III return audit corrections and notes

AuthorityEffect: None.

Corrections:

- `coda_gtla_monograph.md` architecture table: the header "| Layer | Abbreviation | Layer / Component Name & Scope |" numbered GTLA as row 9 under a "Layer" header while the text states eight operational layers; header corrected to "| Runtime stage | Abbreviation | Component or architecture |", the form used in ANA-102, ANA-103, ANA-107 and ANA-108. No row content changed.
- `paper_claim_ledger.md` GTLA-06 evidence note: the parenthetical "(a token needs a seal minted only from a verified external grant; …)" overstated the implementation. The monograph §5.1 states the governing fence: the token's validity field and opaque signature label are assumptions and no external signature verification is implemented. The ledger note now reads "(in the declared model a token carries a seal field whose validity is an assumption; no external signature verification is implemented — monograph §5.1; …)". The cited tests are unchanged.

Audit note (no code changed): in `code/gtla/coda_gtla_core.py`, `functor_foc_sharp` receives no `a2` argument, and when `problem.d1` is absent (or has zero rows) its `gamma2` remains exactly `Rational(0)`: the FOC♯ wrapper treats an absent second differential as closed by default rather than recording an uncomputed value. The master normal form path is unaffected. Recorded here so the behaviour is not mistaken for a computed repaired closure.

Deposited PDF, TeX, and checksum manifests were not regenerated.

### 2026-12-15 — Aleph alignment fence

AuthorityEffect: None.

Source prose was aligned with ANA-666 One and with `fm/lean/Aleph`. No `Aleph.CODA` module was added. The deposited PDF, TeX, and checksum manifests were not regenerated. Those historical checksums no longer match this source. Candidate crosswalk rows are not `EXACT`. Declarations cited here were opened and not recompiled.

Section 4.3 item 5 is historical commentary. GTLA-T10 is tied to Aleph.Obstruction.O on diagnostic values versus standing. The two seven-guard records stay distinct. The coproduct withdrawal is unchanged.

### 2026-09-28 — release candidate 3.2.1

Aligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.

### 3.2.0 — 2026-09-27 — mathematical and runtime review repairs

Corrected the E2 target to a cycle quotient, rejected invalid flux/cycle representatives, and withdrew the positive canonical-triangle and dimension-complexity claims. Added a genuine finite nonzero example. Repaired profile lengths and complete gluing; bound full input/stage digests; normalized immutable input records; computed the first distance on nonclosed inputs; rechecked stage evidence; restricted token language to the declared unauthenticated model. Replaced arbitrary cyclic arrow images with the regular groupoid action and complete law checks. The two-rule routine now reports unevaluated extension/tie obligations. Corrected false companion summaries, removed unrelated Lean evidence, and reconciled release identity. New regression targets are recorded in code/gtla/tests; passing results require fresh execution. The earlier claims that all blockers were resolved are historical and superseded by this record.

---

## Change Log: CODA-GTLA (six jobs, not one machine)

### 2026-09-28 — Republication peer review remediation
- **Categorical no-map claim withdrawn**: Withdrew the general categorical no-map claim in monograph §4.3 item 3 and claim ledger GTLA-08, citing the constant singleton functor countermodel. Retained constructor disjointness (Theorems GTLA-T8 locally and FDA-C1 externally) and described promotion restrictions from residual data to standing as an interface policy of the declared system.
- **Lean instructions corrected & PDF rebuilt**: Updated `README.md` and `docs/000_quick_start.md` to instruct running `Core.lean` (and `Algebra.lean` for residual-algebra audit) instead of absent `coda_gtla_000.lean`. Recompiled `coda_gtla_monograph.pdf` from current TeX sources, ensuring page 8 reflects current PascalCase Lean module names.
- **Deposit manifest & archive assembly parity**: Included `SHA256SUMS` in the release archive and updated verification handling so post-extraction `verify_deposit.py` succeeds without assembly omission.

### 2026-09-27 — Integrated remaining September 23 suggestions

Separated prose proofs, Lean declarations, and finite checks in the ledger. Pinned historical app test sources to complete commit/blob identities and retained a regression gate for future citations. Named FDA g₁–g₇ in the manuscript and TeX, distinguishing the app firewall checklist.

The former top-level update-suggestions document is retired after its remaining
actions were incorporated into the maintained package sources. Prior applied
A-T8/A-T9, FDA-T9–T12, and OR-T9/T10 revisions remain in their existing logs.
This integration is not a publication-readiness verdict.

This document records the version history for CODA-GTLA
(`coda_atlas/F005_coda/coda_gtla/`).

### 2026-09-23 — GTLA-06..11 retyped and re-cited (external review)
- **CHECKED-FINITE** added to the status legend: a passing test on declared finite instances is not a proof. `apps/coda` citations are to the tree at the commit that last changed the citing row.
- **GTLA-08** no longer implies the FDA Lean core is in this package. It cites `GTFDA.refusal_non_creation` (FDA-C1) in `F005_coda/fda/lean4/Coda/Gtla/gtfda_authority_core.lean`, pinned by commit and blob. That file contains no declaration for the $\operatorname{Nat}$ clause, so GTLA-08 is retyped PROPOSITION.
- **GTLA-09** now cites `test_budget_exhaustion_inside_layer_one_refuses`, which exhausts a budget and asserts REFUSED. The former test asserted CLOSED_RESIDUAL. The "> 3.0s" figure is withdrawn.
- **GTLA-10** now cites `test_surviving_residual_is_read_back_from_the_register`, which reads the persistent register back. The statement adopts the restated CODA-A A-T9 ($\operatorname{im} C = \operatorname{im} d_0$). The old clause is withdrawn in place.
- **GTLA-06, 07, 11** retyped (POLICY / SCOPE FENCE + CHECKED-FINITE); GTLA-11 now cites a single test node instead of a whole module.
- Monograph items 3–5 of the Paper 004–030 synthesis updated to match.
- `SHA256SUMS` and `MANIFEST.sha256` regenerated from the committed (LF) blobs. They were already stale for `README.md`, the ledger, the monograph and three notebooks before this entry.

### [v3.1.0] — 2026-09-18 (Republication Review Remediation: Blockers B1–B8 & M1–M8 Resolved)
- **B1 (Standalone Solver Decoupling)**: Vendored `code/shared/cochain_presentation.py` directly into the package, eliminating the unfulfilled monorepo `omega_engine` dependency. Updated `pyproject.toml` with pinned dependencies and self-contained test paths.
- **B2 (Faithful Groupoid Embedding)**: Replaced the collapsed singleton representation with genuine faithful permutation spans on carriers of size $\ge 2$ for $\mathbb{Z}_2$ and $\mathbb{Z}_3$. Verified $E(e) \neq E(g)$, $E(g)^2 = E(e)$, and hom-set injectivity in `check_faithfulness()`.
- **B3 (Dual Witness Mechanical Certification)**: Deleted the heuristic nullspace fallback in `functor_foc_sharp`. Introduced `validate_dual_witness` enforcing $d_0^T y = 0$, $\|y\|_\infty \le 1$, and $\langle y, \delta \rangle = \Phi_1$. Replaced invalid witness tests with explicit rejection regressions for counterexamples $(0, 1)$ and $(1, 1)$.
- **B4 (Strict Cochain Shape & Complex Validation)**: Implemented strict `ProblemInstance.__post_init__` enforcing 1-column defect matrices, exact dimension matching, and the cochain complex condition $d_1 d_0 = 0$. Added regression tests rejecting 2-column defects and non-zero $d_1 d_0$.
- **B5 (Zero Floats Decision Boundary)**: Enforced recursive exact rational validation across matrices, local sections, profiles, and certificates, strictly rejecting IEEE 754 floats, SymPy Floats, and booleans.
- **B6 (Presheaf Section Descent Computation)**: Replaced caller boolean trust with computed section restrictions and overlap consistency across covers. Empty local sections fail gluing.
- **B7 (Typed Authority & Semantic Firewall)**: Introduced `AuthorityToken` dataclass; derived terminal booleans directly from `TerminalKind`; verified semantic invariants ($T_{\text{auth}} \iff \Phi_1 = \Gamma_2 = 0$).
- **B8 (PipelineResult with SHA-256 Digest)**: Renamed receipt to `PipelineResult` with deterministic `sha256_digest()`. Added executable `execute_two_rule_repair_loop` for GTLA-03.
- **M1–M3 (Spans, Groupoid Laws, No Fabricated Evidence)**: Enforced `ComparisonSpan` bounds and surjectivity, `FiniteGroupoid` algebraic laws, and set uncomputed distances to `None`.
- **M4–M6 (Fault Catalog, Property Tests, Non-Overlapping Figure)**: Renamed mutation tests to `test_gtla_fault_examples.py`, added quotient representative invariance property tests, and restructured `generate_figures.py` layout to eliminate bounding box overlaps.
- **M7 (Archival Notebook Execution)**: Cleaned path bootstraps to avoid monorepo escapes, pinned kernelspec, and executed all three companion notebooks capturing cell outputs.

---

### [v2.1.0] — 2026-09-07 (Repository of Record Republication)
- **Unified Republication**: Deployed canonical GTLA monograph (`coda_gtla_monograph.md`, 13 sections, ~40 KB) integrating the full 9-layer authority architecture into `coda_atlas/F005_coda/coda_gtla/`.
- **Master Normal Form Standardization**: Fixed canonical factorization $\Pi^\sharp = \tau^\sharp \circ_k \mathrm{FOC}^\sharp \circ_k D^\sharp \circ_k \rho^\sharp \circ_k R^\sharp$ in the category of finite carrier presentations and span pullback compositions.
- **33-Claim Ledger Formalization**: Established the 33-claim ledger (`paper_claim_ledger.md`) encompassing 5 master structural claims (GTLA-01..05) and 28 layer claims across FDN (3), FOC (5), FDA (4), MUR (2), OR (1), CS (3), CSQ (3), Q (4), and A (3).
- **Claim Hygiene Compliance**: Audited all text against `RULE[user_global]`: zero un-scoped hype verbs.
- **14 Architectural SVG Diagrams**: Generated and verified 14 high-precision, 100% valid XML/SVG diagrams in `coda_atlas/F005_coda/images/`.
- **Zenodo Metadata Schema**: Formulated complete deposit metadata schema (`zenodo_metadata.json`) cross-referencing historical Zenodo records 20195157, 20472345, 20472337, 20482296, 20492636, 20684936, and 20472003.
- **Discipline Preservation**: Verified that `discipline/` and test suite `test_coda_discipline.py` achieve 7/7 test passes and 100% code coverage.

---

### [v2.0.0] — 2026-08-31 (Discipline Founding & GT Prefix Elimination)
- **Founding Statement**: Incorporated CODA founding charter ("Calculus of Obstruction, Descent, and Authority").
- **Alias Retirement**: Formally retired all prior names (including RCOC, "Relational Carrier Obstruction Calculus") as withdrawn aliases.
- **GT Prefix Elimination**: Systematic renaming of legacy GT-prefixed modules to canonical CODA designations across documentation and code.
- **HoTT Subsumption Refusal**: Formally withdrew the verb "subsume" regarding Homotopy Type Theory and Higher Category Theory; adopted rigorous positioning under CD-06..CD-11.
- **CD-12 Faithful Functor Target**: Constructed presentation category $\mathrm{CODA}_{\mathrm{pres}}$, intensional trace category $\mathrm{CODA}_{\mathrm{trace}}$, erasure map $q$, and faithful groupoid embedding $E : \mathcal{G} \to \mathrm{CODA}_{\mathrm{pres}}$ with two-level cost accounting.

---

### [v1.1.0] — 2026-08-17 (Sealed Genesis Demarcation)
- **Cryptographic Root Pinning**: Established immutable citation boundary to `dbccpage/19L57G1` at frozen tag `sealed-derivation-v1` (commit `3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`).
- **Root W vs Root P Demarcation**: Separated Genesis Root W (witnessed irreflexive relation $K = (X, R, \mathrm{Irr}(R))$) from Evaluation Root P (primer $(\delta, \mathrm{Zero}, \mathrm{ZeroRel})$).
- **102-Identifier Firewall**: Enforced contact firewall between blind derivation kernel and CODA evaluation layers; prohibited raw copying of internal derivation assets into CODA.

---

### [v1.0.0] — 2026-07-30 (Nine-Layer Master Equation & Defensibility Ledger)
- **Master Equation Synthesis**: Combined exploratory tower notes (`NOTES.md`) and adversarial defensibility ledger (`gtla_master_equation_defensibility_ledger.md`) into a unified draft.
- **Tower Layering**: Formalized 9-layer progression: Level 0 (Foundations / FOC) through Level 5 (Anomalous Residuals).
- **Controlling Non-Promotion Firewall**: Proved the non-implication theorem $[\delta_b] \in Q^1_b \not\Rightarrow \mathrm{Auth}_L(x; q)$; verified that obstruction evidence does not create authority.
- **Disjoint Terminal Outlets**: Defined disjoint outcome spaces $\mathbb{T}_{\mathrm{auth}}$, $\mathbb{T}_{\mathrm{res}} + \mathbb{F}_{\mathrm{res}}$, and $\mathbb{F}_{\mathrm{term}}$.

---

### [v0.1.0] — 2026-06-15 (Initial Discovery Draft)
- **Exploratory Chain**: Formulated the preliminary 10-step sequence from Difference to Terminalization.
- **Algebraic Kernel**: Isolated the five-step core: Difference $\to$ Repair $\to$ Quotient $\to$ Closure $\to$ Authority.
- **Initial Zenodo Deposits**: Registered preliminary component preprints under Zenodo records 20195157 and 20472345 (FDA sequence).

### 2026-09-07 — PR #224 review: image count reconciled to the diagrams that exist

`images/` held 16 files and 14 distinct diagrams. `master_normal_form.svg` was a byte
copy of `core_loop_two_rules.svg` — its own title reads "The Core Loop and the Two
Rules", id `LOOP-001` — and `detail_0_foundations.svg` was a byte copy of
`detail_foundations.svg`. Both copies are removed. 14 files, 14 distinct, all parsing
as XML, which is the count this log already carried.

**There is no Master Normal Form diagram.** The name held the core-loop diagram; the
monograph's Master Normal Form section is undiagrammed and the figure is outstanding
work, not a delivered artifact. The PR description's "16 publication-grade SVGs" is
withdrawn in favour of 14.

None of the 14 is referenced by any document in the estate, the monograph included.
They are filed assets, not figures in a paper.

---

### [v2.2.0] — 2026-09-12 (Woland High Arbiter & CS/A/GTLA Comprehensive Audit)
- **Canonical Monograph Title Alignment**: Standardized primary title as `CODA-GTLA: Layered Authority and the Master Normal Form`.
- **Systematic De-Hyping & De-Generalization**: Excised the retired house title across monograph, claim ledger, math spine, README, pyproject.toml, CITATION.cff, docs, and reviewer notebook.
- **Strict Claim Hygiene Compliance**: Re-audited against `RULE[user_global]`: enforced non-promotion authority firewall $[\delta_b] \in Q^1_b \not\Rightarrow \mathrm{Auth}_L(x; q)$ and discrete finite carrier boundaries.
- **Test Suite Verification**: Verified test suite `coda_atlas/F005_coda/coda_gtla/code/gtla/tests` passes cleanly (20/20 passed).

---

### [v3.0.0] — 2026-09-12 (Public spine note)

* Rewrote public `coda_gtla_monograph.md` as a compact spine note: six
  jobs, not one machine. A leftover class is not standing. Local Lean is
  span/trace/firewall on declared finite records. FOC/FDA/MUR/OR/CS/A
  theorems are cited, not re-proved. Estate-wide `Coda.*` identifiers are
  not in this zip.
* Companion `docs/coda_gtla_math_spine.md` lists only local records and
  theorems.
* Notebooks: `000_six_jobs_not_one_machine`,
  `001_a_leftover_is_not_a_yes`, `002_when_the_layers_disagree`.
  Removed `001_reviewer_coda_gtla`.


## 2027-01-01 — Two Rules consolidation (TRC)

- TRC consolidation (2027-01-01): appended demand-preservation / certificate-custody strengthening to `paper.md`; TRC rows to `paper_claim_ledger.md`. No existing claim changed or removed.

## 2027-01-01 — TRC repair (PR #1979 review)

- TRC repair (2027-01-01, PR #1979 review): TRC-C01 downgraded — the TR-017 separation is a checked finite example plus a scope fence; `demand_change_keeps_original_obstruction` is a tautology and is no longer cited as a general theorem; the typed-residuals rule is marked as the TRC-C02 custody convention (CORRECTION), not a mechanized theorem.
