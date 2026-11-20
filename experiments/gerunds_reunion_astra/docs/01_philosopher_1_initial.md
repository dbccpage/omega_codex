# Initial Specialist Evaluation: Philosopher of Science #1

**Role:** Philosopher of Science #1 (Round 1)  
**Analytical Lens:** Philosophy of science, formal epistemology, terms-relativity (`Terms`, `supplies_terms`, `holds_on`, `receipt`), normative vs. descriptive status of witness/repair rules, and strict 4-way separation (`formal distinction`, `structural obstruction`, `operational specification`, `performed witnessing`).  
**Repository Baseline:** `c:\Users\a343o\source\repos\omega_codex` (read-only `git show` against committed SHAs; zero tracked files modified outside this deliverable).  
**Evidence Discipline:** Every substantive claim below is tagged with its exact evidence kind (`source_inspection`, `exact_finite_check`, `paper_proof`, `kernel_build`, `stipulated_case`, `reported_result`) and never conflates paper derivations or reported results with fresh kernel builds or empirical witnessing.

---

## 1. Primary Sources & Git Objects Independently Inspected

### 1.1 Repository Governance & Experiment Primary Notes
- `c:\Users\a343o\source\repos\omega_codex\AGENTS.md` (lines 1–41; 2026-11-17 Terms decision, 4-way separation rule, Rust/Lean verification rule).
- `c:\Users\a343o\source\repos\omega_codex\CONTRIBUTING.md` (lines 1–279; pinned Lean `leanprover/lean4:v4.33.0`, Rust workspace in `code/rust`, local gates).
- `experiments/gerunds_reunion_astra/gerunds_reunion_master_notes_and_astra_prompts.md` (v0.3, 338,768 bytes, SHA-256 `27f8117a0bdceb750281027a72612cb81a2e5cc5376662063a9c0efd928cdd6d`).
- `experiments/gerunds_reunion_astra/calculus_of_gerunds_gemini_prompt_pack.md` (v0.2 review/dispatch pack, 61,002 bytes, SHA-256 `6492e4ddc8ecdc3e84c9fc360c7e84647772c717a17f22941920ab231b1cb3e5`).
- `experiments/gerunds_reunion_astra/reunion_problem_working_note_v01.md` (Working note v0.1, 48,464 bytes, SHA-256 `954fb454421ae3e18818a856ba3d974411284830be7eb69c89de6b2c3ce071c7`).

### 1.2 All 11 Astra Outputs & Manifest (`experiments/gerunds_reunion_astra/`)
- `run_manifest.json` (`started_utc: 2026-11-19T04:35:36.6282023Z`, `completed_utc: 2026-11-19T05:25:12.8440481Z`, `updated_utc: 2026-11-19T19:34:06.3784962Z`; 11 `gpt-6.2-astra` runs; `G09_bell_marginal_integration` records `origin_main_baseline_sha: c2459e8700cea40e0d9287dcf48fd0f267dbc50c`).
- `G01_output.md`, `G02_output.md`, `G03_output.md`, `G03_addendum_output.md`, `G04_output.md`, `G05_output.md`, `G06_output.md`, `G06_followup_output.md`, `G07_output.md`, `G07_pinned_neon_output.md`, `G09_bell_marginal_integration_output.md` (plus `G09_bell_marginal_integration_request.json` spot-check on receipt SHA).

### 1.3 Verification Scripts, Receipts, & Prior Syntheses Inspected Critically
- `verify_finite_checks.ps1` (SHA-256 `8306fe8a3e80712a1240b9d6620b78be2bcda928f60fa258ab2d84b24dc77be4`) -> `finite_verification_receipt.json` (SHA-256 `438427c8f0d1b1e6c8c4995e124c184fe40c02f06bd866c68757d253d2d6a80f`).
- `verify_g04_g07_and_neon.ps1` (SHA-256 `5e56615f2e14580e4321f531d63fd5718ae2c23118b43023435a9015bc35aacc`) -> `g04_g07_and_neon_receipt.json` (SHA-256 `cf6b3d728aea89265136201b3d9065b28a38a50a9cbbfbf8230191d3b8a86000`).
- `verify_independent_claims.ps1` (SHA-256 `284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`) -> `independent_verification_receipt.json` (SHA-256 `5f2639f5b00f986b845d5679f13b4df811aba780ca4789c2840283c4b446d4f6`).
- `export_n2_n4_bundle.ps1` and `N2_N4_EVIDENCE_BUNDLE.md`.
- Read-only re-execution check performed in an isolated temporary copy (preserving all repo receipts unchanged): all three PowerShell scripts exited `0`, and every generated receipt field (excluding `checked_utc`) matched the preserved repo JSON receipts (`True` / `True` / `True`).
- Prior syntheses and reviews inspected critically (treated as secondary claims to audit, not settled truth): `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md`, `REVIEW_PACKET.md`, `REVIEW_G01_G03.md`, `REVIEW_G04_G07.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`.

### 1.4 Read-Only Git Objects Inspected via `git show <sha>:<path>`
- **`origin/main` (`c2459e8700cea40e0d9287dcf48fd0f267dbc50c`, ancestor `N1` = yes):**
  - `lean4/WitnessedDifference/ChshRepairFloor.lean` (861 lines)
  - `lean4/WitnessedDifference/NoSignallingCore.lean` (274 lines)
  - `lean4/WitnessedDifference/SignedBellReconstruction.lean` (244 lines)
  - `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` (671 lines)
  - `lean4/Reasoning/ReportDescent.lean` (233 lines)
  - `dag/derivations/12_reasoning/der_13000_claim_terms.md`
  - `dag/terms_ledger.md` and `dag/next_owed.md` (`OWE-11003`, `OWE-11004`, `S0_lean_core_host`, `S4_retention_state_bit`)
- **`N1` (`40baab7b09c37182eba90b447afddadae48c2daa`, ancestor of `origin/main` = yes):**
  - `lean4/Reasoning/WalkHolonomy.lean` (225 lines)
  - `lean4/Reasoning/ReportDescent.lean`
  - `lean4/Reasoning/ReportClosure.lean`
  - `lean4/SideRecordMinimum.lean`
  - `lean4/OccurrenceLadder.lean`
  - `lean4/WitnessedDifference/SequentialRetention.lean`
  - `lean4/WitnessedDifference/QuadraticPathHolonomy.lean`
- **`N2` (`57939fb502e184eef8c064774130b3e9aa3b4ac9`, local branch `w1/gate0-correspondence`, ancestor of `origin/main` = no):**
  - `dag/derivations/08_spine/der_15009_finite_correspondence_gate.md`
  - `lean4/WitnessedDifference/FiniteCorrespondenceGate.lean`
- **`N3` (`c3704b8b25726fa76f0a38dc76125383991a94d9`, local branch `w2/t1c-reasoning-refinement`, ancestor of `origin/main` = no):**
  - `dag/derivations/08_spine/der_15020_residue_refinement.md`
  - `dag/derivations/08_spine/der_15021_sample_vs_drift.md`
  - `dag/derivations/08_spine/der_15022_continuation_recovery.md`
  - `lean4/WitnessedDifference/ResidueRefinement.lean`
- **`N4` (`41ef3500ac107382b4c7d69f6a09a178f726033d`, local branch `w2/t4-engine-adapter`, ancestor of `origin/main` = no):**
  - `dag/derivations/08_spine/der_15050_engine_obstruction_gate.md`
  - `lean4/WitnessedDifference/EngineObstructionGate.lean`

---

## 2. Best Claim of What Has Been Established (Partitioned by Evidence Kind)

### 2.1 `source_inspection`
1. **Repository formal machinery at `origin/main` (`c2459e87`) and `N1` (`40baab7b`):**
   - `WalkHolonomy.lean` defines finite integer-weighted graphs (`reunion`, `direct = 40`, `twoStep = 2`, `reunion_scream : 40 - 2 = 38`, `reunion_not_exact`) and explicitly restricts itself to `S0_lean_core_host` with no physical unit calibration (`OWE-11003` open in `dag/next_owed.md`).
   - `ReportDescent.lean` (`descends_iff_fibre_constant`, `answers_iff_joint_descent`, `fibre_memory_bound`) and `ReportClosure.lean` (`closure_iff`, `residue_iff`, `copy_protocol`, `relative_offset`, `fresh_predicate_free`) establish finite-fibre descent, copy sufficiency for self-reported tallies, and independence of an unconstrained predicate on `S × (Fin n → Bool)`.
   - `OccurrenceLadder.lean` separates `WitnessedAt` (event-time receipt) from `ObservableNow` (`reread_makes_observable_retroactively`) and notes that `EvModel` supplies `Occurred` rather than generating occurrence by syntax.
   - `ChshRepairFloor.lean` (`origin/main` @ `c2459e87`) already defines `IsLocal D l` over 16 `Assign` records (`Nat` weights summing to `D`), `isoT n i`, `iso_not_local`, `local_score_bound`, `signed_negativity_floor`, and `uniform_extension_not_matched.1 : IsLocal 16 uniformT`. `NoSignallingCore.lean` defines `aliceMarg`, `bobMarg`, and `NoSignalling`. `SignedBellReconstruction.lean` establishes `deterministic_chsh` and `isotropic_positive_iff`. `LocalGlobalObstructionSchema.lean` defines `LocalGlobalSystem`, `CompleteLocalGlobalSystem`, and `no_global_of_obstruction`.
   - `der_13000_claim_terms.md` establishes that the repository's formalized `Terms`/`Receipt`/`Claim` gate checks graph shape, `terms_catalog` resolution, `supplies_terms` edges from owed providers, Claim Hygiene, and SHA-256 receipt integrity — explicitly *not* content truth outside those finite checks.
2. **Local unmerged branches `N2` (`57939fb5`), `N3` (`c3704b8b`), and `N4` (`41ef3500`):**
   - Commit inspection confirms `N2`–`N4` exist on local branches (`w1/gate0-correspondence`, `w2/t1c-reasoning-refinement`, `w2/t4-engine-adapter`) and are not ancestors of `origin/main` (`c2459e87`).
   - `N2` contains `FiniteCorrespondenceGate.lean` and `der_15009`; `N3` contains `ResidueRefinement.lean` and `der_15020`–`der_15022` (explicitly keeping `OWE-11004` open); `N4` contains `EngineObstructionGate.lean` (`Factor`, `MinResidue`, `decideTable`, `evaluateGate`, `stageA_refusal_never_emits_stageB`) and `der_15050`.
3. **Attribution & lineage in primary notes (`v0.1`, `v0.2`, `v0.3`):**
   - Jeremy-attributed starting points are separated from assistant proposals (`Act`/`Report` bound handles, figure/foil rule, tonal contrast rule), commentary (Claude Fable 5.2's $\sqrt{2}$ circular-geodesic limit and superseded particle ladder), and unattributed Track P items.

### 2.2 `exact_finite_check`
Read-only re-execution of the three PowerShell scripts (exit code `0`, exact match against preserved receipts excluding `checked_utc`) supports the following arithmetic and combinatorial facts on their finite domains:
1. **`G03_addendum` 2-element pointed-set algebra (`verify_finite_checks.ps1`, `verify_independent_claims.ps1`):** `32/32` composition cases satisfy $\chi(g \circ f; u, w) = \chi(f; u, v) \oplus \chi(g; v, w)$; `32/32` cases satisfy transported reindexing invariance; `8/8` canonical and `32/32` arbitrary-anchor enriched-report cases match $\chi(f; u, v)$; both stated weakening counterexamples (non-bijective `g = const(1)`, changed middle $v' \neq v$) break the XOR law.
2. **Stipulated decoding collisions & repairs:** `G04`'s 3-row constant-input table (`(r0, w)` -> `{Crossed, Concordant, NoSourceComparison}`) admits no exact decoder (`exact_restricted_decoder_exists = false`) and is repaired on the 2 source-present rows by a 1-bit tag and on all 3 rows by a 3-valued tag; its lexicographically first colliding row pair is `(0, 1)`. The 5-state two-look card fixture (`25` pairs: `4` licensed, `21` unlicensed) collides on the `("L", "R")` word fibre (`Some(1)` vs `None`) and is repaired by 1 `foil_given` bit per look. `G06`'s foil-side 1-bit flip (`left_dark -> "+"`, `right_light -> "-"`) decodes the predicted sign under the stipulated orderings.
3. **`G05` & Section 7 Bell rational arithmetic:** Across all 16 deterministic rows $t \in \{\pm 1\}^4$, `8` give $g(t) = +2$ and `8` give $g(t) = -2$, satisfying $2 - g(t) = 4 \cdot \mathbf{1}[g(t) = -2]$. On the 8 `(u, v, r)` tuples, postselected double clicks (rate `1/4`, uniform marginals) yield $S = 4$, while all trials with $+1$ defaults yield $S = 3/2$. The exact flat causal margin $1198/299792458 - 9/10^7 = 4640933939/1498962290000000\,\mathrm{s}$ lies strictly inside $(3.09\,\mu\mathrm{s}, 3.10\,\mu\mathrm{s})$. In exact rationals, `isoT 3 2` scaled by $1/12$ is normalized, strictly positive ($\ge 1/12$), has uniform $1/2$ marginals, and yields $S = 8/3$ ($2 - S = -2/3 < 0$), while uniform $w_t = 1/16$ gives $S = 0$ and $2 - S = 2$.
4. **`N1` modulo-$m$ and reunion walk arithmetic:** Over $m \in 1..80$, $40 \equiv 2 \pmod m$ holds iff $m \in \{1, 2, 19, 38\}$; on carrier $\{+1, -1\}$ with $z = -1$, period $m = 4$ collides at $40$ and $2$ despite $4 \nmid 38$ because exact order $d = 2$ divides $38$; Gaussian $i$ ($m = 4$) separates $40$ and $2$, while an actual 7-step `reunion` walk of tally $116 = 2 + 38 \cdot 3$ collides with $40 \pmod 4$ (whereas $44$ is an integer-domain example outside the $2 + 38\mathbb{Z}$ walk range).

### 2.3 `paper_proof`
1. **Physics benchmarks (`G01`, `G05`):** Conditional on static Schwarzschild lapses, fixed light path delay $\mathcal{T}$, and stationary endpoints over the retarded emission window, $\tau_M^{\text{emit}} = R \tau_P^{\text{receive}} + \delta$ holds with $R = N_M/N_P$ ($175{,}320$ for Case V, $20$ for Case H); near-horizon proper separation satisfies $a_P D_1 \simeq (R - 1)c^2$ and $D_1 \ge c^2 \ln R / a_{\max}$ under static acceleration cap $a_{\max}$; weak-field 10-ft ballistic jump gives $\Delta\tau \simeq gHT/(3c^2) \simeq 1.75\times 10^{-16}\,\mathrm{s}$. Under setting independence and local factorization, $|S| \le 2$ and $2 - S = 4m_- \ge 0$ follow for any normalized nonnegative measure over the 16 response rows. Under channel capacity $\mathcal{B}$ per receiving proper second, $\int \mathcal{B}\,d\tau_P \ge \log_2 M$ refutes any general receiving-time floor equal to source elapsed years within that class.
2. **Formal algebraic deductions (`G03_addendum`, `G06_followup`, `G07_pinned_neon`, `G09`):**
   - Arbitrary bijections on 2-element pointed sets satisfy $\mathbb{Z}_2$ XOR composition and reindexing invariance; an unmarked 2-element set has no swap-equivariant selector.
   - `G07_pinned_neon`: using $h(k) = \texttt{iph C z m k}$ and multiplying by $h(-2)$ (without ambient monoid cancellation), $h(40) = h(2) \iff h(38) = 1$, giving `Descends q a <-> iph C z m 38 != C.one` on `Fin 2` with `[DecidableEq A]`.
   - `G09`: scaling `isoT 3 2` by $k > 0$ (`scaleT k`) with `score_scale`, `iso_score`, and `local_score_bound` rules out all rational completions at denominator $12k$ (on paper; Lean scratch check `scaledExclusion` is uncompiled).

### 2.4 `kernel_build`
- **NONE executed in this experiment.** `run_manifest.json`, `G01`–`G09`, `verify_independent_claims.ps1`, `N2_N4_EVIDENCE_BUNDLE.md`, and this review all record `kernel_build: NOT RUN`. Neither `lake build` nor `EngineObstructionGate.decideTable` runtime execution nor `G09`'s `/tmp/G09Review.lean` scratch script was executed.

### 2.5 `stipulated_case`
- The 4-object reunion story (`Ship 1`, `Ship 2`, `Planet P`, `Black Hole B`), Cases V and H, the camera imaging stipulation, the 3-bit count-vs-ordered-record example, `G04`'s 3-row reunion reading table, `G03_addendum`'s 5-state two-look card table (25 pairs), and `G06`/`G06_followup`'s 3-case achromatic card table (`ConspicuousByPaleness`, `ConspicuousOnlyByOutline`, `NoWarrantedJudgement`, with `entry_premises_status: "assumed_for_this_case"`) are all stipulated test fixtures, not empirical measurements of travellers or of Jeremy.

### 2.6 `reported_result`
- All Lean theorem counts, Rust test pass counts (`4/4` in `N2`, `261/261` in `anomalon#1715`), mutation-kill counts (`6/6` in `N2`, `6/6` in `N4`), and benchmark matrices (`Total = 60, FP = 0, FN = 0` in `der_15050`) cited inside `der_15009`, `der_15020`–`der_15022`, `der_15050`, and `N2_N4_EVIDENCE_BUNDLE.md` are `reported_result` entries recorded in those local branch commits.
- External citations in `G01`–`G09` (Chou et al. 2010, Bothwell et al. 2022, Bailey et al., Roura, Chalmers 1995, Albantakis et al. 2023, and the 1970 CHSH erratum reported in `REVIEW_G04_G07.md:189` after being `NOT_INSPECTED` in `G05_output.md:23`) are reported literature references, not freshly checked data in this repo.

---

## 3. Philosophical & Terms-Relativity Assessment

### 3.1 Derived vs. Assumed vs. Stipulated vs. Reported
The strongest philosophical strength of the `gerunds_reunion_astra` corpus is its rigorous refusal to conflate algebraic/report-descent theorems with physical derivations or experiential explanations. Across `G01`–`G09`, the following boundary holds cleanly:
- **Derived (conditional on explicit mathematical premises):** $\mathbb{Z}_2$ parity composition and reindexing of pointed 2-element sets; absence of an equivariant selector on an unmarked pair; fibre-constancy equivalence for finite decoders; CHSH inequality $|S| \le 2$ and deficit identity $2 - S = 4m_- \ge 0$; stationary retarded-time map $\tau_M^{\text{emit}} = R\tau_P^{\text{receive}} + \delta$ and hover-acceleration tradeoff; phase collision criterion `iph C z m 38 = C.one`.
- **Assumed (benchmark or starting terms):** General relativity metric and static/geodesic trajectories; quantum singlet state, tensor-product projectors, and Born rule; setting independence and local factorization; Route P's experiential starting meaning ("figure stands out with foil still given in the same exercise"); `H_i` source-link accuracy/provenance terms in `G03_addendum`.
- **Stipulated (model fixtures):** Cases V ($R = 175{,}320$) and H ($R = 20$), camera spatial visibility, `G04`'s 3 source scenarios, the 5-state look catalogue, and `G06`'s 3 card outcomes.
- **Reported:** Committed `N2`–`N4` test/mutation metrics and external empirical/literature claims.

However, a core philosophical tension remains in **how Route P relates to Jeremy's original proposal**. In `gerunds_reunion_master_notes_and_astra_prompts.md` §1 and §10.2 and `calculus_of_gerunds_gemini_prompt_pack.md` §12, Jeremy's central claim is that *naming/distinguishing is the occurring act itself*, prior to an independently supplied object/subject division. Yet Astra's constructive Route P (`G02`–`G06_followup`) operationalizes this via a narrow perceptual-salience micro-model: a two-element local aspect pair $A_u = \{s_u, t_u\}$ (figure vs. still-given foil on a 2-mark card) and an apparent lightness ordering $b \prec_u c$ on a 3-patch achromatic card. That move **imports an already structured visual-perceptual field** (registered spatial slots, distinct patches, comparative darkness appearances) rather than formalizing how an act of naming/distinguishing constitutes its distinction without a prior object catalogue. As an illustrative control, the card model is legitimate; as a candidate *Calculus of Gerunds*, it narrows "naming as occurring" to selective visual attention.

### 3.2 `Terms`, `supplies_terms`, `holds_on`, and `Receipt` Relativity (`DER-13000` vs. Experiment Packets)
Inspecting `AGENTS.md` alongside `der_13000_claim_terms.md` (`origin/main@c2459e87`) exposes a critical conceptual gap between **repository `Terms`** and **Astra-packet terms**:
1. **In `omega_codex` (`AGENTS.md`, `DER-13000`):** A result holds only between parties on shared `Terms`, wired explicitly via `holds_on` and `supplies_terms` edges in `dag/derivation_dag.json` and checked against `Receipt` digests. Crucially, `der_13000_claim_terms.md` states: *"The validator checks terms, receipts, hygiene and graph shape, not content."* There is no outside viewer certifying semantic truth.
2. **In `experiments/gerunds_reunion_astra/`:** The Astra outputs maintain paper "Terms" tables (`CHOSEN`, `FORCED_FROM(...)`, `OWED`) that have no `terms_catalog` entries, no `supplies_terms` links, and no executable `Receipt` binding. More importantly, `G03_addendum`'s comparing rule $\Gamma_c \vdash_c$ introduces `H_i` ("linked to an actual licensed exercise, accurately articulated, delivered unchanged") as a *scoped term* for source-comparison judgements.
   - Philosophically, notice the asymmetry between `Terms` in `DER-13000` and `H_i` in `G03_addendum`: in `DER-13000`, `Terms` is what *two parties share on both sheets* (what counts as an admissible comparison between them, verifiable on disk via a `Receipt`). In `G03_addendum`, $H_u$ asserts something about an *earlier first-person exercise* (`u` actually occurred with foil co-given) that **is not present on the shared sheet** ($\Gamma_c$ only holds $(u^*, a_u, B_u)$). Treating $H_u$ as a silently supplied `Terms` entry risks turning "terms between parties" into a stipulative stand-in for an external-viewer truth oracle — the exact "outside viewer" `AGENTS.md` rejects.
3. **Legacy vocabulary leakage inside Astra outputs:** Five Astra outputs (`G03_output.md:101,124`, `G04_output.md:9`, `G06_output.md:82`, `G07_output.md:103`, `G07_pinned_neon_output.md:111`) retain the legacy A-word column header in their terms tables, despite `AGENTS.md`'s 2026-11-17 wording decision (`"terms"` replaces the legacy term). While `G01` and `G02` updated the column header, later prompts echoed the older template header.

### 3.3 Normative vs. Descriptive Status of Witness and Repair Rules
A central formal-epistemological question is whether the proposed witness and repair rules are **normative** (gating rules specifying what *counts* as a licensed judgement or valid recovery) or **descriptive** (claims about what *occurs* in experience or physical systems):
- **Report-descent and side-record repair (`ReportDescent`, `SideRecordMinimum`, `G04`, `N3`, `N4`):** Purely **normative/operational gating** relative to a declared task $(X, q, a)$. Saying "1 bit repairs the 2 source-present rows of `G04`" or "`decideTable` emits `MinResidue (0, 1)`" prescribes when a deterministic decoder exists given a fixed table; it says nothing descriptive about whether the table's tags are true of an uninspected event.
- **Selective figure/foil rule ($u \Vdash x \triangleright y$, `G02` / `G03_addendum`):** **Ambiguously dual-aspect.** As a syntactic/logical rule in $\Gamma_c \vdash_c$, it is *normative*: it withholds license for $\chi$ unless both local premises hold and $f$ was fixed independently of accent. Yet its entry premise ("the other aspect remains still given as foil in that same exercise") is *descriptive* of an experiential state. If that premise is policed normatively by retroactively withdrawing license whenever a comparison behaves awkwardly, the rule becomes unfalsifiable; if it is treated descriptively, the calculus provides no operational test separating "foil remained given" from "participant selected left after right dropped out of view."
- **Tonal prominence rule ($M_u(b, \widehat{a}(u, b))$, `G06` / `G06_followup`):** Explicitly **descriptive/conjectural** (a "phenomenological constraint" bridge claim). Unlike $\widehat{a}(u, b)$ (which is a *stipulated mathematical definition* from $F_u(b)$ and $\prec_u$), $M_u(b, +)$ is a substantive claim about *what feature makes the centre conspicuous*. `G06_followup` rightly refuses to exclude `ConspicuousOnlyByOutline` normatively, keeping the bridge falsifiable on its own terms.
- **Bell local-weighting bound ($2 - S = 4m_- \ge 0$, `G05`, `G09`):** **Normatively conditional** on the probabilistic model class (16 response rows, single setting-independent nonnegative measure, no-postselection trial accounting). Against an empirical setup, it functions as a *descriptive constraint* on any local-hidden-variable mechanism satisfying those terms; against `isoT 3 2`, it is a *mathematical obstruction* within rational/cleared-integer probability tables.

### 3.4 Strict 4-Way Separation (`AGENTS.md` Rule)
Mapping the corpus onto the four categories required by `AGENTS.md` reveals where boundaries are cleanly maintained and where confusion threatens:

| Category | What belongs here in `gerunds_reunion_astra` & `N1`–`N4` | Boundary risks if conflated |
|---|---|---|
| **1. Formal distinction** | `WalkHolonomy` exact vs. non-exact; `ReportClosure`/`ReportDescent` fibre equivalence; `OccurrenceLadder` `WitnessedAt` vs. `ObservableNow`; `G02`/`G03_addendum` `tell`/`lit`/`quote`/`read` and `field only` vs. `linked`; `N1` period $m$ vs. exact order $d$; `N3` Regimes A/B/C; `NoSignalling` vs. `IsLocal`. | Treating `new h : name` or `field only` vs. `linked` as creating an event or certifying source truth. |
| **2. Structural obstruction** | Unmarked 2-element symmetry (no equivariant selector); `G04` 3-row collision; `G03_addendum` 25-pair word-fibre collision; `ChshRepairFloor.iso_not_local` ($S=8/3 > 2$); `N2` abelian-shadow and Regge-to-cut collisions; `N3` `j <= m` channel lower bound. | Reading a report-fibre collision (`G04`) as an impossibility theorem about sharing experience, or reading `iso_not_local` at fixed $D$ as covering all `Real` weights without `scaleT k`. |
| **3. Operational specification** | `SideRecordMinimum.tableDecoder`; `G03_addendum` rule $\Gamma_c \vdash_c$; `G05` trial/latch/causal-envelope protocol; `N4` `decideTable` & Stage A/B precedence; `G07_pinned_neon` `ReunionPhaseReadout.lean` ticket; `G09` `/tmp/G09Review.lean` scratch check. | Mistaking a decoder specification (`tableDecoder`, `decideTable`) for an authentication procedure for `H_i` or for physical calibration (`OWE-11003`). |
| **4. Performed witnessing** | **ONLY** the 3 PowerShell exact finite checks (matching preserved receipts on re-run) and committed `origin/main` / `N1`–`N4` artifacts *insofar as locally built* (not built here). **ZERO** performed witnessing of phenomenal presence (`OWE-11004`), **ZERO** physical traveller/Bell experiments, **ZERO** fresh `lake build` or `decideTable` executions in this experiment. | Treating `exact_arithmetic_passed = true`, `reported_result` metrics in `der_150xx`, or `stipulated_case` rows as performed empirical or kernel witnessing. |

### 3.5 Discrepancies & Critical Findings Against Prior Syntheses and Receipts
Independent inspection of primary sources uncovered eight concrete discrepancies or omissions in the prior syntheses (`CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`):

1. **Receipt SHA drift in `G09` (`G09_bell_marginal_integration_output.md:79` vs. `independent_verification_receipt.json:6`):** `G09` cites `verify_independent_claims.ps1` SHA-256 `70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518` (embedded in `G09_bell_marginal_integration_request.json` generated at `19:30Z`), whereas the preserved `verify_independent_claims.ps1` and `independent_verification_receipt.json` (`19:38:18Z`) carry SHA-256 `284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`. Neither `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` nor `REVIEW_PACKET_v2.md` notes that `G09` read an earlier revision of `verify_independent_claims.ps1`.
2. **Phantom Python checker reference in `REVIEW_SYNTHESIS_AND_RECEIPTS.md:133,147`:** That review prescribes `python verify_finite_claims.py --output independent_verification.json`, whereas `AGENTS.md` states the repository holds no Python and the actual directory uses `verify_independent_claims.ps1` -> `independent_verification_receipt.json`. `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` silently swapped to PowerShell without recording the discrepancy.
3. **Internal receipt conflict on `G06` `NoWarrantedJudgement.predicted_sign`:** `g04_g07_and_neon_receipt.json:38` retains `"predicted_sign": null` despite `"entry_premises": "centre_fig,left_foil,left_darker"`, whereas `independent_verification_receipt.json:118` sets `"predicted_sign": "+"`. While `v2` notes the repair in `independent_verification_receipt.json`, the preserved legacy receipt remains in conflict with `G06_followup_output.md`.
4. **Unverified status of the 1970 CHSH erratum inspection:** `G05_output.md:23` states the 1970 CHSH erratum text is `NOT_INSPECTED`. `REVIEW_G04_G07.md:189` and `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md:51` claim it was inspected ("funding acknowledgment only"), while `v2` drops the mention without explicitly classifying `REVIEW_G04_G07.md:189` as an external unarchived URL check.
5. **One-sided vs. two-sided CHSH bound in `G09`'s `LocalGlobalSystem` mapping (`G09_bell_marginal_integration_output.md:64-71` vs. `v2`):** `ChshRepairFloor.lean` (`signed_negativity_floor`, `repair_floor`) bounds `|score p|` (two-sided $|S| \le 2$), whereas `G09`'s proposed `LocalGlobalSystem` adapter sets `ObstructionWitness := PLift (2 * (D : Int) < score p)` (one-sided $S > 2$), missing $S < -2$ (e.g., $S = -8/3$) and omitting `NoSignalling` overlap fields from `LocalGlobalSystem`. `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` summarizes this smoothly without flagging that a `LocalGlobalSystem` wrapper using `PLift (2 * D < score p)` does not capture `ChshRepairFloor`'s full `|score p| <= 2 * D` symmetry.
6. **Premature "accepted structural core" framing in `v2` vs. `G03_addendum` verdict:** `G03_addendum_output.md:146` returned **`REVISE`** (and `G02_output.md:155` / `G03_addendum_output.md:150` posed an unexecuted first-person card exercise to Jeremy to test whether foil co-givenness is distinguishable without inferring from answer words). `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` promotes `G02 + G03_addendum` as an "ACCEPTED" repaired core even though the prerequisite first-person test of whether its starting term is non-vacuous has never been conducted.
7. **Legacy A-word column headers unflagged in `v2`:** As noted in §3.2, `v2` omits auditing the legacy A-word column headers in `G03_output.md`, `G04_output.md`, `G06_output.md`, `G07_output.md`, and `G07_pinned_neon_output.md` against `AGENTS.md`.
8. **Scope narrowing from "naming as occurring" to visual figure/foil:** Prior syntheses treat `G06_followup`'s paleness-vs-outline question as isolating the next open sub-question of Route P, without flagging that the transition from Jeremy's pre-object "naming as the act of distinction" to a 3-patch visual card already assumes perceptual spatial slots, patch identity, and comparative darkness rankings.

---

## 4. Unresolved Questions & Contestable Points (For Adversarial Falsification)

1. **Vacuity vs. testability of "with the other still given as foil" (`G02` / `G03_addendum`):** Is there any operational or phenomenological criterion — short of circularly trusting a verbal self-report or retroactively withdrawing license — that distinguishes "selected left with right still given as foil" from "selected left after right ceased to be attended"? If not, `G03_addendum`'s 25-pair check rests on a stipulated bit (`foil_given`) whose empirical/experiential referent is ungrounded.
2. **Non-observational regress in `H_i` (`G03_addendum`):** In $\Gamma_c \vdash_c$, `linked` judgements depend on `H_i` ("linked to an actual licensed exercise, accurately articulated, delivered unchanged"). Under `AGENTS.md`'s no-outside-viewer `Terms` rule, *what* between two parties (`Ship 1` and `Ship 2` at reunion) can ever supply `H_i` without either (a) collapsing back into a purely formal/stipulated flag or (b) invoking an omniscient referee?
3. **Category mismatch between visual salience (`G06`) and "the manner of being Jeremy" (`gerunds_reunion_master_notes_and_astra_prompts.md` §1):** Does a local contrast predicate $M_u(b, \pm)$ on a grey card generalize in any principled way to non-perceptual occurring distinctions (e.g., remembering breakfast, reading a journal entry, or feeling forty years of passage), or is the tonal bridge an isolated psychophysical toy with no path back to the reunion problem?
4. **Dual-meaning hazard of `Terms`:** Should Astra's paper `Terms` tables (`CHOSEN`/`FORCED_FROM`/`OWED`) be barred from using the same term-ledger vocabulary as `DER-13000` (`holds_on`, `supplies_terms`, `Receipt`) unless they explicitly separate *formal host/benchmark assumptions* from *DAG-validated provenance contracts*?
5. **Conflation of `NoSignalling` and `LocalGlobalSystem` in `G09`:** Since `LocalGlobalSystem` has no overlap/marginal-compatibility field and `G09`'s proposed `ObstructionWitness` checks only `2 * D < score p` (ignoring `score p < -2 * D`), is `G09`'s `LocalGlobalSystem` mapping mathematically misleading compared to using `ChshRepairFloor.IsLocal` + `NoSignallingCore.NoSignalling` directly?
6. **Kernel execution gap (`kernel_build: NOT RUN`) and `N2`–`N4` branch isolation:** Given that `N2`–`N4` sit on unmerged local branches (`in_origin_main: false`) and *zero* `lake build` or `cargo test` commands were run inside `experiments/gerunds_reunion_astra/`, can any comparison claim involving `N2`–`N4` or `G09`'s proposed `scaledExclusion` proof be treated as stronger than `source_inspection` + `reported_result` until compiled?

---

## 5. Candidate Next Targets (Prioritized — Philosopher of Science #1)

1. **[Highest — Foundational / Terms-Relativity] Formalize the `Terms` / `Receipt` / `H_i` Boundary:** Specify explicitly what can appear on the shared sheet between two finite parties (`Terms`, `Receipt`, `Field only` reports) versus what is a first-person starting meaning or an external stipulation (`H_i`), resolving the `G03_addendum` no-outside-viewer tension without inventing a truth-certifying oracle.
2. **[High — Phenomenological Method] Resolve the `G02`/`G03_addendum`/`G06_followup` Non-Circularity Test:** Before building any formalism for Route P, settle on paper whether (a) co-givenness of foil (`G03`) and (b) pale-contrast prominence vs. outline (`G06`) have non-circular first-person discrimination criteria, or whether Route P collapses to ordinal/report descent and should be replaced or supplemented by an explicit **Route U** asymmetric-operation candidate.
3. **[High — Naming-as-Occurring Gap] Construct a Non-Perceptual Worked Case for "Naming as Distinction":** Reconnect the Calculus of Gerunds to Jeremy's actual target (*naming as the occurring act itself*, breakfast/remembering/reading, and the reunion "I was here") without presupposing a visual card with pre-registered spatial slots.
4. **[Medium — Formal Verification Hygiene] Execute One Scoped Kernel Check (`G09` `ChshRepairFloor` OR `N1` `ReunionPhaseReadout`):** Consistent with `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` §6, authorize at most one fresh Lean 4.33 kernel check (preferring `G09`'s `ChshRepairFloor` + `NoSignallingCore` `scaledExclusion` check on `origin/main@c2459e87`, repairing the one-sided `ObstructionWitness` to `|score p| > 2*D` if wrapped in `LocalGlobalSystem`), producing an actual `kernel_build` receipt rather than relying on `source_inspection`.
5. **[Medium — Provenance Cleanup] Reconcile `G09` Receipt Hash Drift & Legacy Headers in the Final Report:** Explicitly record the `19:30Z` (`70f19504...`) vs. `19:38Z` (`284b761d...`) `verify_independent_claims.ps1` hash change, the `g04_g07_and_neon_receipt.json` vs. `independent_verification_receipt.json` `NoWarrantedJudgement` divergence, and the non-existent `verify_finite_claims.py` citation in `REVIEW_SYNTHESIS_AND_RECEIPTS.md`.

---

## 6. 4-Part Artifact Summary

1. **What it supports:**
   - Primary source inspection confirms that `origin/main` (`c2459e87`) and `N1` (`40baab7b`) already contain the finite report-descent, side-record minimum, event-vs-reread (`OccurrenceLadder`), integer walk-holonomy (`reunion_scream`), quadratic phase-carrier, and rational CHSH repair-floor (`ChshRepairFloor`, `NoSignallingCore`, `SignedBellReconstruction`) Lean modules, while `N2`–`N4` (`57939fb5`, `c3704b8b`, `41ef3500`) exist on unpushed local branches.
   - Read-only re-execution of `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` (exit code `0`) supports all 14 groups of exact finite/rational arithmetic checks (XOR pointed-set algebra, `G04`/2-look/`G06` finite-table collisions and repairs, 16-row CHSH certificate $2 - S = 4m_- \ge 0$, postselection control, flat causal margin, `N1` modulo-$m$ / `116` vs. `44` checks, and `isoT 3 2` / `uniformT` rational fixtures).
   - Paper arguments in `G01`–`G09` cleanly separate seven distinct questions (clocks, light paths, capture, decoding, representation vs. exercise, manner, continuity) and keep `OWE-11003` and `OWE-11004` explicitly open.
2. **What it does not support:**
   - Any fresh Lean 4 kernel build (`kernel_build: NOT RUN`), live execution of `EngineObstructionGate.decideTable`, or independent verification of `N2`–`N4` Rust/Lean test counts (which remain `reported_result` in local commits).
   - Any derivation of phenomenal presence, felt unity, personal continuity, or `H_i` source-link truth from syntax, decoders, clock ratios, or Bell tables (`OWE-11004` remains open).
   - Any empirical confirmation of the reunion thought experiment, curved-spacetime ship/planet Bell margins, `G02`/`G03_addendum`'s co-given foil criterion, or `G06_followup`'s tonal-prominence conjecture.
   - Any proof that Route P's visual figure/foil card captures Jeremy's broader "naming as the occurring act of distinction" proposal.
3. **The narrowest defensible claim:**
   - Within `experiments/gerunds_reunion_astra/`, the three PowerShell scripts check out identically against their preserved JSON receipts (`exact_finite_check`), `origin/main` (`c2459e87`) and `N1`–`N4` source texts (`source_inspection`) confirm existing finite-descent, phase-carrier, and rational CHSH obstruction infrastructure alongside unmerged `N2`–`N4` spine work, and `G01`–`G09` isolate — without solving — a conditional two-element figure/foil comparison rule and a conjectural tonal-contrast bridge whose non-circularity and phenomenological scope remain open.
4. **The next test needed:**
   - (a) A philosophical/first-person boundary test with Jeremy on whether `G03_addendum`'s co-given foil and `G06_followup`'s paleness-vs-outline distinction are non-circularly discriminable and representative of "naming as occurring," paired with a formal specification of what `Terms` / `H_i` can sit on a shared two-party sheet without an external viewer; and (b) if a formal Lean build is authorized, running at most one scoped `lake build` verification (specifically `ChshRepairFloor` / `NoSignallingCore` on `origin/main@c2459e87` with two-sided CHSH bounds) to replace `source_inspection` + `paper_proof` with an actual `kernel_build` receipt.
