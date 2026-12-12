# Woland Retinue swarm — definition

**AuthorityEffect:** None. **authorized_by:** None. **GenesisEffect:** None.

**Terms.** This document `holds_on` three mining sweeps run read-only on
2026-12-11 — `experiments/anomalon` (anomalon_mining/), the PFP atlas
`atlas/papers/008_proposal_fidelity_protocol` (pfp_atlas_mining/), and the
archive-only Rust tree `code/rust/anomalon/omega_engine`
(rust_archive_mining/) — together with the uploaded registers
(`decision_closure_register.md`, 23 CLOSED / 15 OPEN; `losing_ideas.md`,
43 rows LOSS-001–LOSS-043; `paper.md`; `paper_claim_ledger.md`,
WS-01–WS-12), four decisions settled 2026-12-11 (decisions/), and the
bout fixture (`bout_fixture/bout_fixture.py`, exit 0, evidence digest
`d4c54aeecc232eab152d0d554c1dff39e5c9a56c3cd2812a36ac7f2dbac5e303`).
It `supplies_terms` one definition of the Woland Retinue swarm, the
decision record behind it, and the open obligations that remain.

**What this document is:** a definition and decision record. **What it is
not:** an implementation, a test receipt for any corpus claim, or an
efficacy claim. Evidence levels cited from the sweeps are as recorded in
source documents (supplied, not re-run), except the bout fixture, which
was run. A `Receipt` from this document is an inspection record.

## 1. The swarm in one page

Woland is the single point of entry for autonomous multi-agent work: an
**untrusted proposer and diagnostic layer** whose every record carries
`AuthorityEffect: None` and `authorized_by: None`. The retinue is its
cast of personae as removable strategy profiles, never principals. The
swarm proposes, discriminates, checks, critiques, and integrates
candidates under declared Terms; it does not authorize state changes.
Proposal is not authority: `p ∈ P ⇏ Auth(p)` (non-PFP 012, PFP-058).

### The winning stack (10 items)

Selected in the decision closure register (8 items) plus the Terms record
and the two-graph genome split (`paper.md`):

1. **Terms.** A result has force only on declared Terms. `holds_on` binds
   a record to its terms; `supplies_terms` names what it hands on;
   `Receipt` stores the check; `AuthorityEffect` and `authorized_by`
   stay `None`.
2. **Five-seat blind topology.** Construct, Discriminate, Check,
   Critique, Integrate. Construct and Discriminate stay isolated until
   both outcomes are recorded and sealed.
3. **Seven-stage perimeter.** Intake, Local declarations, Proposed
   change, Independent check, Guard review, Continuation, Close.
   Repository or publication effects stay outside stage 7.
4. **Eight-letter DDC tape** `{E, R, C, I, Λ, D, M, T}`. Motif `CP` is
   not a letter. OBS-04 stays OPEN (§6, decision #5).
5. **Thin executable seam.** The default shell links no math, quantum,
   or homology crates. `woland_protocol`/`woland_core`/`woland_cli` are
   `PROPOSED_NEW_ARTIFACT` names; v013 is the landed maintained
   implementation of the v001–v012 contracts (§7).
6. **Three-stratum operads.** Stratum 1: closed ten colours `C_10` plus
   `DdcOp`. Stratum 2: five-tier theory, estate kernel, workflow
   quotient. Stratum 3: prompt colour, `OperadTree`, hosted families.
7. **Two-signal danger gate.** Quarantine requires the pattern signal
   and an independent danger signal. Signal 2 alone is LOSS-025, not
   this gate. OBS-07, OBS-11, CHAL-12 stay OPEN (§6, decision #3).
8. **Two-graph genome split.** `PromptGenomeV1` content-addressed;
   `InheritanceEdgeV1` causal; `RetrievedPrecedent` non-causal, zero
   causal weight.
9. **Four-move witness tower.** Discharge, build, enlarge, refuse. An
   `xrx` change routes to refuse and does not write `s - d + b`.
10. **Three-state budget ledger.** `PreflightRefused` spends 0 and
    releases the reservation; `OutcomeUnknown` holds it, no refund;
    `Settled` records observed integer spend.

Hashes, prices, ranks, and grades use `int` or `fractions.Fraction`.
Float, NaN, and Inf are refused on those channels.

### Five-layer seat composition (Decisions 1 and A)

The candidate topologies are layers, each owning one property:

| Layer | Owns | Rule |
|---|---|---|
| Protocol (5 seats) | blindness | Construct/Discriminate isolated until both outcomes seal; Integrate receives no proposal raw text before the seal; host-enforced (v018). Nothing below may weaken blindness. |
| Roster (22 Teamwork entries) | ordering | Registry of who may be bound, in declared order, with v008 omission/substitution/reordering controls. Not 22 live calls; unbound entries are inert. The entries are persona names; binding selects five. |
| Persona | stance | Removable per-bout strategy profile (Woland, Koroviev, Begemot, Azazello, Margarita, Master; SwarmSpecializationV1, ANOM-049). Carries no authority; swapping it moves provenance only. |
| Wing (AgentSlice) | deployment | Which process/host a bound seat runs in. No semantic force. |
| Channel | medium | `prompt`/`glyph`/`operad_tree` executable; `logit`/`attention` registered but unexecuted, refused in a checked bout. Host checking obligation is channel-independent (PFP 017 Thm 1, PFP-030). |

A binding records (seat, persona, channel, wing). Persona, wing, and
channel swaps move the provenance digest and leave the evidence digest
unchanged; the fixture checks all three (§4).

### Omega role mapping (Decision B)

The six Omega Tower roles (non-PFP 012) are contract functions, not
seats, at three altitudes:

| Role function | Altitude | Bound to |
|---|---|---|
| detect defects | inside bout | Discriminate |
| compare candidates | inside bout | Critique |
| check finite evidence | inside bout | Check |
| track representation changes | host | ledger / genome / fold |
| retain unresolved outcomes | host | receipt / cemetery |
| gate authorization | outside the swarm | v024 three-role gate, under DX1 ceiling |

Construct and Integrate hold no Omega role. Non-impersonation is
checkable: a persona never confers a role; claiming an unbound role
refuses (`ROLE_NOT_BOUND`); any bout record claiming the authorization
gate refuses unconditionally (`ROLE_AUTHORIZATION_OUTSIDE`).

### Scheduler discipline (Decision 2, settles RQ-WOL-04 as a term)

Stage vocabularies stay **separate and named** — check perimeter,
v001 run stages, 7-act dialectic, 7-act complete bout, specialization
plan, OEARS 8, Teamwork 11/12, WF1–WF49 DAG. No list is silently
identified with another; a receipt records which list(s) it walked, by
name. One scheduler discipline: deterministic, `max_parallelism = 1`
enforced by refusal, replayable scene graph; the check perimeter
remains a perimeter, not a scene list. Council assembly feeds binding,
not scheduling. Merging any two lists later requires a fixture showing
each list's invariants preserved, or a named invariant dropped with
witness.

## 2. Architecture

### One component of seven; interfaces, not absorption

The swarm is one of seven Moscow components (woland, pfp, operads, pciv,
eis, cog_ops, operating_system; ANOM-001). Gate, genome, operads, and
sandbox are sibling-owned. The definition therefore states interfaces:

- **Operads** own `C_10`, `DdcOp`, and `ImmuneScreenPort`
  (OP-DEC-03 CLOSED: no EIS crate dependency; ANOM-028). The swarm
  consumes typed ports; colour ownership across the v001 seven / `C_10`
  boundary is decision #4 (§6), adapter at v014.
- **EIS** owns the two-signal gate and antibody lifecycle behind
  `ImmuneScreenPort`; the swarm submits candidates and receives
  candidate-bound verdicts as evidence, not authority (ANOM-059).
  Promotion ceiling is `AuthorityCeiling::TestOnly` (ANOM-036, DX1).
- **PCIV** owns genome evolution: canalized core vs plastic scaffold
  (ANOM-037), hop-bounded inheritance and cemetery headstones
  (ANOM-038), exact selection metrics (ANOM-039). The swarm reads
  precedents at zero causal weight unless an inheritance edge exists.
- **OS/sandbox** owns execution isolation. Posture is fail-closed
  `IsolationUnavailable` until a full audit exists (W-05 CLOSED as
  posture; ANOM-048, RUST-017). Provider transport is byte-level behind
  a port; raw bytes are not parsed or priced at transport (ANOM-026,
  RUST-015).
- **CogOps/government** scope is undecided (decision #12); council
  assembly is swarm-internal composition, authorization stays outside
  (RUST-006, Decision B).
- **Worlds.** Every claim names its world: A experiments, B live
  `code/rust`, C external anomalon (ANOM-002). World C prose is not
  World B state. The Rust archive is read for mechanism shape only;
  adoption is reimplementation, never a path dependency (§8).

### Bout lifecycle

One bout, under the composed rule:

1. **Bind.** Five protocol seats bound to distinct active roster
   entries, each with persona, channel, wing; Omega roles bound per
   Decision B. Duplicate, inactive-label, unknown, and partial
   bindings refuse. Unexecuted channels refuse in a checked bout.
2. **Walk the perimeter** in order: Intake → Local declarations →
   Proposed change → Independent check → Guard review → Continuation →
   Close. Stage order is enforced; the walked list is named in the
   receipt.
3. **Propose blind.** Construct and Discriminate open isolated
   contexts; neither view carries the other's text. Other-family
   routing (grader ≠ author model, no fallback) is the selected
   elaboration (ANOM-018), specified, not yet fixture-checked.
4. **Seal.** Both proposal digests seal before Check, Critique, or
   Integrate open a context. Seal before both outcomes refuses
   (`SEAL_BEFORE_BOTH_OUTCOMES`); post-seal seats before seal refuse
   (`SEAT_BEFORE_SEAL`). A revised candidate is a new candidate:
   pending-candidate continuation, unchecked revisions recorded, not
   hidden (ANOM-020).
5. **Check and critique** bind to the sealed digests. Coverage and
   residual are exact; critique names an uncovered term.
6. **Integrate** reads the sealed view only — digests, checks,
   objections, budget integers; no other seat's raw text. Stop carries
   no revision text.
7. **Receipt.** One receipt per run, no second seal; sealed means
   schema-valid and mined, not task success (ANOM-024). Intake
   distinguishes missing input (null digest + refusal reason) from
   empty input (digest of empty bytes); a fabricated digest for
   missing input refuses (ANOM-021).

### Records: evidence/provenance split

Every bout receipt splits into two digests:

- **Evidence digest** covers protocol content only: seal, check,
  critique, and integrate digests, stages walked,
  `authority_effect: "None"`, `authorized_by: null`.
- **Provenance digest** covers binding, roster indices, channels, wing.

Persona, wing, and channel changes move provenance only. This split is
the composition invariant Decisions 1/A/B rest on, and the fixture
checks it directly. Receipt claim scope (which indices a receipt
admits as checked, PFP-025) is decision C (§6), settler at v015.
Evidence provenance classes — VerifierProduced / ModelProposedUnchecked
/ FixtureDrivenStructuralDemo — must ride on numeric masses and
obstruction statuses (ANOM-012); a fixture constant presented as
computed evidence refuses. Refused proposals are retained as chained
cemetery evidence, not dropped (PFP-013; ANOM-038 headstones).

### Exactness rules

- Exact `int`/`Fraction` (or exact rational types) for hashes' inputs,
  prices, ranks, grades, budgets, residuals. Floats refused in
  hash/seal paths; display floats typed separately (ANOM-030).
- Canonical JSON on two encodings only (`omega-canonical-v1`,
  `rfc8785-jcs`; W-02 CLOSED). Single-owner consolidation is decision
  #8; duplication counts are in §5.
- Separate diagnostic masses are never merged: Γ₂ > 0 blocks
  ExactRepair/Terminalize even if Φ₁ = 0 (ANOM-014). Out-of-window
  imports terminate as `OracleNeeded`, recorded in imports, never
  disguised as a tape letter (ANOM-013).
- Accepted steps do not increase the exact residual (ΔΦ ≤ 0,
  ANOM-055) under Treg supervision; false-discovery label is
  `FP/(TP+FP)` (EIS-DEC-04 CLOSED).

## 3. Settled decisions

| Decision | Settled | Settling evidence | Digest |
|---|---|---|---|
| 1 — seat topology: layered ownership (blindness/protocol, ordering/roster, persona/profile, wings/deployment) | 2026-12-11, Jeremy | Bout fixture: one bout bound from roster, 17 entries inert, perimeter walked, receipt sealed; persona and wing swaps move provenance only; binding and blindness refusals | evidence `d4c54aee…`, provenance `7428eb91…` at that run |
| A — proposal-channel fifth layer, internal channels fenced unexecuted | 2026-12-11, Jeremy ("(a) with (c)'s fence") | Fixture extended: prompt→glyph swap, evidence stable; `CHANNEL_UNEXECUTED`, `CHANNEL_UNKNOWN` refusals | evidence unchanged `d4c54aee…` |
| B — Omega roles split mapping; authorization gate outside the swarm | 2026-12-11, standing instruction | Fixture extended: role trace in one receipt; `ROLE_NOT_BOUND`, `ROLE_AUTHORIZATION_OUTSIDE` refusals; persona swap does not move role binding | evidence unchanged `d4c54aee…` |
| 2 — stage lists separate and named; one N=1 scheduler (RQ-WOL-04 as term) | 2026-12-11, standing instruction | Fixture extended: named-list registry, `STAGE_LIST_IDENTIFIED` and `SCHEDULER_PARALLELISM` refusals; perimeter walk unchanged | evidence unchanged `d4c54aee…` |

Current fixture run: exit 0, ALL CHECKS PASSED, evidence
`d4c54aeecc232eab152d0d554c1dff39e5c9a56c3cd2812a36ac7f2dbac5e303`,
provenance `6ef5e1c9ffa730712452269136a99c81f15dc0e8e8c8c4f11e4b1d35ed688f21`
(provenance moved when the channel layer entered the binding; evidence
did not). Fixture fences: proposal texts are fixture strings, no live
model calls; WS-03 stage names are walked, not yet a Lean theorem;
host-enforced isolation in Rust is v018 work.

Rejected readings, recorded in the decision files: 22 seats as
executable topology; five seats only with roster/personae as
documentation; channel folded into persona; channels excluded whole;
Omega governance above the swarm; Omega roles as theory only; stage
lists merged by default.

## 4. Candidate register summary

Three sweeps, 164 rows, disposition against the winning stack and
settled decisions:

| Corpus | Rows | extends | supports | already-registered | contradicts-current-state | losing |
|---|---:|---:|---:|---:|---:|---:|
| experiments/anomalon (ANOM) | 70 | 38 | 14 | 13 | 3 | 2 |
| PFP atlas 008 (PFP) | 64 | 33 | 25 | 4 | 1 | 1 |
| Rust archive (RUST) | 30 | 17 | 6 | 3 | 1 | 3 |
| **Total** | **164** | **88** | **45** | **20** | **5** | **6** |

**Headline:** no row in any corpus contradicts the winning stack as
selected or Decisions 1/A/B/2. Contradictions are between current built
state and the stack — the gate, tape, scheduler, and canonicalizer
drift already registered. The corpora elaborate the stack; the atlas
is its theory layer; the archive holds executable shapes of several
selected mechanisms (scheduler RUST-001, gate RUST-011/012, tape
RUST-013/014) under archive-only terms.

### Extends worth adopting (named, with owning milestone)

- ANOM-012 evidence provenance classes on masses/statuses (v015/v019);
  ANOM-013 `OracleNeeded` terminal (v016); ANOM-018 other-family
  routing (v018); ANOM-020 pending-candidate continuation (v018);
  ANOM-021 intake refusal taxonomy (v015); ANOM-026 HttpPort layering
  (v017); ANOM-033 ThymusGate self-panel + non-vacuity (v021).
- PFP-005 detector admission unit, defect + near miss (v021); PFP-013
  cemetery sink with predecessor digests (v015/v022); PFP-025
  J_checked receipt scoping (v015, decision C); PFP-027 gluing
  obstruction retention (v023); PFP-029 future-faithful compression
  (v020); PFP-035/036 evidence-bound harness evolution and
  failed-answer accounting (v017/v022, decision F); PFP-040 boost on
  typed residual, checker unchanged (v017/v018, decision E).
- RUST-004 repair cycle as executable loop (v020/v023); RUST-005
  descent-gate custody checks incl. transplant catch (v019/v020);
  RUST-008 seat-cover NoGlue certificate (v023); RUST-023 signed
  transfer score with NO_HEADROOM/REFUSED (v019/v022); RUST-026 burned
  methods registry as executable refusal (v021/v022).

### Losing and contradicts-current-state rows

- ANOM-004 call-chain hazards (OPP-02: HIDDEN_KEYS denylist, secret
  headers); ANOM-019 stage-list plurality against single-list readings
  (absorbed by Decision 2); ANOM-045 FFI fragmentation (3 surfaces +
  PyO3 + tempfile, OPP-07). ANOM-029 BoundaryRecord scaffolds losing
  (223 generated structs, 0/84 cross-file callers, supplied); ANOM-070
  master file list losing as current census (2,622 rows, old layout).
- **PFP-024 host blockers F01–F07, inherited as falsifiers:**
  extraction laundering to `checked_accept`, topology cycle accepted,
  fabricated default member, schema not validated, string-as-array,
  raw custody/billing gaps, status prose overstatement. Reproduced
  offline (supplied); as-built, not as-selected. The swarm definition
  inherits these as refusal cases for v015/v017. PFP-032 channel
  trials C001–C020 losing as evidence (replay unavailable).
- RUST-018 canonicalizer duplication (≥8 implementations in the
  archive alone, 176 B–24,088 B, beside 11 live files ANOM-007
  counted); RUST-020 refuted sign-problem claims, fenced in-file;
  RUST-024 CycleHub losing as a resolving lift; RUST-028 pinned
  8.1 MB derivation DAG losing as packaging (port digest + fixture,
  not blob).
- The 43 LOSS rows stand as the negative register; Signal-2-alone
  lockdown (LOSS-025) and its collapse variants (LOSS-026) are the
  load-bearing ones for decision #3.

## 5. Open decisions remaining

Twenty remain: original #3–#13 (11), atlas C–G (5), archive R-A–R-D
(4). Ranked by load; options and settler as recorded in the sweeps.

1. **#3 Two-signal gate as live path** (OBS-07/11, CHAL-12). Matzinger
   4-conjunct gate everywhere vs legacy lockdown in live crates.
   Archive holds the executable form with lockdown downstream of both
   signals (RUST-011/012); atlas supplies collapse lemmas (PFP-007)
   and calibration (PFP-056). Settler: TWO_SIGNAL_COLLAPSE permutation
   suite across all four engines. Load: v004/v021, antibody promotion.
2. **#4 Colour universe ownership** (OBS-03). v001 seven owned by
   woland, `C_10` by operads, adapter at v014 — vs unify either way.
   Atlas operads paper claims OP-19/OP-20 verified 2026-12-08 where
   the experiments ledger had them OPEN (PFP-042/043, supplied, not
   re-run); if that holds, v014 is adapter-plus-recheck. Settler:
   OP-18 port-binding fixture with swap falsifier, after recheck.
3. **R-B Core-5 council vs protocol-5 binding.** Council seats carry
   role names (PRODUCER/CRITIC/TESTER/EVALUATOR/SELECTOR) on personae
   (RUST-006); mapping to Construct/Discriminate/Check/Critique/
   Integrate is unstated. Settler: explicit binding table in the bout
   fixture, or a ruling that council is a separate composition layer.
   Load: Decision 1 binding schema, v018.
4. **C Receipt claim-scope schema.** Adopt J_checked scoping (PFP-025)
   vs current v001 receipt key set. Settler: v015 schema decision with
   false-prose falsifier. Load: every receipt, WS rows.
5. **#5 Tape drift** (OBS-04). Closed 8-letter tape, `CP` refused
   (v003 as built; code converged, RUST-013/014) vs admitting `CP`/`L`
   from legacy tapes. Settler: census of recorded tapes containing
   CP/L plus migration or refusal rule. Load: v003/v016, solver.
6. **#7 Transport + budget reconciliation** (OPP-02/03). HttpPort +
   intent journal + 3-state ledger vs file-relay split. Archive
   supplies transport/journal shapes, not the budget ledger
   (RUST-015/016/030); PFP-036 and blocker F06 give refusal cases.
   Settler: scripted-transport tests (preflight zero-send;
   post-intent timeout holds across restart). Load: v002/v017.
7. **#8 Canonicalization single owner** (W-02 remainder). One core
   canonicalizer vs per-crate with parity vectors; duplication is
   worse than registered (RUST-018). Settler: 45-family golden digest
   equivalence run, archive copies included or explicitly excluded.
   Load: every digest and receipt.
8. **R-A Archive port list and order.** Which of 30 archive mechanisms
   get fixture ports (reimplementation), bound to v014–v025, one
   fixture each. Load: the roadmap's build-vs-port split.
9. **D Detector admission as gate component.** Admission unit +
   calibration record (PFP-005/056) vs two-signal-only framing.
   Settler: one detector admitted end-to-end under both rules,
   divergence recorded. Load: v021.
10. **#6 Isolation posture** (W-05, OS-DEC-01/02). Fail-closed
    `IsolationUnavailable` until audit vs Restricted Token/AppContainer.
    Settler: isolation audit on the candidate mechanism. Load: any
    live execution, v024.
11. **#9 Signing / authority ceiling (DX1) — human ruling only.**
    `AuthorityCeiling::TestOnly` forever vs production signing path
    for one-change grants. Atlas supplies guard vocabulary
    (PFP-055/058/060); OP-24 NONCLAIM bars automated promotion; no
    test settles a policy ceiling. Load: v024, any state change.
12. **#10 Retinue specs home and governance binding**
    (WOL-DEC-01/02). Single-home crate vs versioned snapshot for 36
    gate YAMLs (hashes recorded, unequal); Rust-only governance check
    vs Python→Rust binding. Load: gate YAML drift.
13. **#11 PCIV reserve split and selection policy** (PCIV-DEC-01..05).
    60/30/10 vs 60/25/15 (parameterized, PCIV-DEC-02 CLOSED as
    presets; policy choice open), PageRank/Pareto authority,
    Lamarckian curvature admission. Load: v005/v022.
14. **#12 CogOps scope and government layer** (COG-DEC-01/02). Thin
    probe vs full port (DEFER_TIER2 recorded); councils above the
    swarm or outside it. Decision B fixes authorization outside;
    council composition is internal (RUST-006). Load: Tier 2, dispatch.
15. **E Boost as named mechanism.** β escalation on typed residual,
    checker unchanged, λ=0 cases (PFP-040) vs ad-hoc retry. Settler:
    bout fixture with one boost and one λ=0 refusal. Load: budget, v018.
16. **F Harness self-evolution inside or outside the definition**
    (PFP-035). Settler: human ruling plus frozen-protocol run or
    explicit deferral. Load: v022, #13, #9.
17. **R-C BoundaryRecord pattern provenance** (RUST-027). Generated by
    a tool (then maintained code needs the tool or the convention) or
    hand-copied drift. ANOM-029 already marks the scaffolds losing.
    Load: v015 receipt schema, review surface.
18. **R-D Archive pin rule.** The archive changed between 2026-12-08
    and 2026-12-11 with no inventory update; ports need pinned source
    revision (commit + path + blob) per fixture. Load: v019, v025.
19. **G Atlas hygiene.** Dangling `index/INDEX.md`/`RENUMBERING.md`,
    stale pre-moscow paths, 540 B stub ledgers 014–018. Repair in
    place vs record as known drift. Load: citability of PFP rows.
20. **#13 Empirical efficacy bar — measurement owed** (CHAL-03,
    OPP-10). Protocol exists (PFP 003 §6; 019 $40 campaign frozen,
    NOT_RUN; zero-delta controls WF52/WF53 stand); no matched-spend
    result against `direct_with_public_checks` exists in any corpus.
    Until one does, "best" in this definition is structural, not
    empirical. Load: the definition effort's success criterion.

## 6. Implementation spine

**v013 landed:** PR #1234 merged 2026-12-11 — single maintained Rust
implementation of the v001–v012 contracts, `--compat v001`–`v012`
profiles, 64 tests passing, 52/52 parity fixtures byte-identical
against the originals (representative, not exhaustive). v001–v012
remain compatibility oracles. Roadmap milestones v014–v025 (one bounded
milestone per version) and what each discharges:

| Milestone | Discharges |
|---|---|
| v014 OP-18 port binding | decision #4 (after OP-19/OP-20 recheck); ANOM-022/028/040, PFP-031/041–044 |
| v015 sealed intake and run receipt | decision C, #8 (canonicalizer owner), R-C; ANOM-012/021/024, PFP-013/024/025/059, RUST-010/027; WS-03 stage records |
| v016 checked DDC steps | decision #5 (with tape census); ANOM-013/051, PFP-017/034, RUST-013/014/019/024 |
| v017 durable budget and transport | decision #7, E (budget half); ANOM-004/026/027/045/046, PFP-035/036, RUST-015/016/030 |
| v018 blind handoff and candidate recheck | Decisions 1/A/B in Rust; R-B, E; ANOM-017/018/020/049/050/052, PFP-019/026/030/039/040, RUST-006/007 |
| v019 scoped evidence replay | R-D (pin rule); ANOM-005/008/062, PFP-004/011/018/022/063, RUST-005/023/028/029 |
| v020 declared projection and graph repair | ANOM-011/014/055, PFP-003/029/046/047/050, RUST-004/005/021 |
| v021 evidence-bound screening | decisions #3, D; ANOM-015/023/032–035/059, PFP-005–007/014/042/045/052/056, RUST-011/012/026 |
| v022 deterministic mining proposals | decision F (with human ruling); ANOM-037–039, PFP-013–015/035/061, RUST-022/023/026 |
| v023 checked gluing and continuation | ANOM-016/060, PFP-026/027/028/048/049, RUST-004/008/025 |
| v024 one-change authority boundary | decision #9 (DX1 ruling), #6; ANOM-003/036/048, PFP-055/057/058/060, RUST-009/017 |
| v025 retained-source release | ANOM-002/025/029/031/061/069/070, PFP-022/064; retirement as separate change |

Retirement of historical sources remains a separate, later change
after replacement checks pass; nothing in this definition deletes
anything. Open obligations RQ-WOL-04 (settled as term, WS-03 theorem
owed), DX1, OBS-04, OBS-11, CHAL-12, NEXT-W-1 stay open until a
receipt discharges each.

## 7. Fences

- **Evidence levels are source-recorded, not re-run.** No corpus tests
  were executed in the sweeps; "implemented+tested" and "verified"
  are supplied claims bound to their source pins. Deposit packages
  pin older commits in other repos. The bout fixture is the one
  executed check behind §3.
- **Coverage is partial.** Anomalon: 489 entries listed, 50 files read,
  level-3 partial, woland_v0000's 403 paths not re-walked. Atlas: 712
  entries listed, code/Lean interiors and monograph bodies unread.
  Archive: ~1,470 of 1,492 top-level src files unread, subdirectories
  unrecursed, build not attempted. Counts are listed entries, not
  censuses.
- **Archive licence:** workspace declares PolyForm-Noncommercial-1.0.0.
  Adoption is reimplement-don't-copy, same fence as the Moscow
  operads crate; the maintained Woland code is MIT OR Apache-2.0.
- **Path drift:** register citations use a flat pre-moscow layout;
  the rule (insert `omega_engine_moscow/`, lowercase, two renames,
  education nesting) re-anchors the sampled set, with ~inferred
  mappings not individually existence-checked. Two cited files were
  not located: `woland/design/P5_CROSS_PILLAR_SEAM_GLUING.md` (13
  citations, the most-cited path in the registers; OBS-03/04/06/07/10
  rows cite it) and `test_wave1_woland.py`. Citations to either are
  not evidence until located.
- **WS-01–WS-12 all OPEN.** No paper claim row is marked checked;
  wider paper sentences stay wider than their theorem/test pairs.
  WS-03 has neither theorem nor test in the ledger; the fixture walks
  the stage names, which does not close it.
- **Efficacy unmeasured** (decision #13). Zero-delta controls stand;
  the $40 harness campaign is NOT_RUN; self-scores are retained as
  limitations.
- **Internal channels unexecuted** (Decision A fence): logit/attention
  have no replayable trial; C001–C020 do not discharge this.
- **Per-file revision unpinned** in all three sweeps; `main` moved
  during 2026-12-11 (PR #1234 landed mid-sweep). Archive contents
  changed between 2026-12-08 and 2026-12-11 (decision R-D).

## 8. Claim ledger for this document

Status OPEN unless fixture-checked. Each claim: holds_on /
supplies_terms / boundary check / does-not-establish.

- **WR-01** The swarm is a proposer/diagnostic layer with
  `AuthorityEffect: None` throughout; no bout, seat, or persona holds
  the authorization gate. holds_on: winning stack items 1–2, Decision
  B, PFP-058, RUST-009. supplies_terms: v024 boundary. Boundary:
  `ROLE_AUTHORIZATION_OUTSIDE` refusal in fixture. Status:
  fixture-checked (evidence `d4c54aee…`). Does not establish: that any
  live engine enforces this today (PFP-024 F01 says one does not).
- **WR-02** Blindness, ordering, persona, wing, and channel are
  separate layers; persona/wing/channel changes move provenance only.
  holds_on: Decisions 1/A, ANOM-017/049/052, PFP-030/039/044.
  supplies_terms: binding schema for v018. Boundary: three swap
  variants in fixture, evidence digest stable. Status:
  fixture-checked. Does not establish: host-enforced isolation in
  Rust, or other-family routing (ANOM-018) in any live path.
- **WR-03** Stage vocabularies are separate named lists under one N=1
  scheduler discipline. holds_on: Decision 2, ANOM-019, PFP-038,
  RUST-001/002/003/007. supplies_terms: receipt stage records.
  Boundary: `STAGE_LIST_IDENTIFIED`, `SCHEDULER_PARALLELISM`
  refusals. Status: fixture-checked as discipline. Does not
  establish: WS-03 (no Lean theorem), or that archive scheduler code
  is adopted (reimplementation owed, R-A).
- **WR-04** The winning stack (10 items) is the selected architecture.
  holds_on: decision closure register, `paper.md`. supplies_terms:
  §§1–2 of this definition. Boundary: 164 register rows, none
  contradicting the stack as selected. Status: OPEN (selection
  record, not a check). Does not establish: implementation of any
  item beyond v013 contracts, or efficacy.
- **WR-05** The two-signal gate is the selected quarantine rule;
  Signal 2 alone never quarantines. holds_on: stack item 7,
  LOSS-025/026, ANOM-034, PFP-007, RUST-011/012. supplies_terms:
  v021 falsifier suite shape. Boundary: collapse lemmas and
  TWO_SIGNAL_COLLAPSE form exist on paper and in archive code.
  Status: OPEN. Does not establish: live path in any of the four
  engines (decision #3).
- **WR-06** The tape is the closed 8-letter alphabet; `CP` refuses.
  holds_on: stack item 4, RUST-013/014, PFP-043. supplies_terms:
  v016 checked steps. Boundary: strict canonical parser in archive
  code (supplied). Status: OPEN. Does not establish: that recorded
  legacy tapes contain no CP/L (census owed, decision #5).
- **WR-07** Exact arithmetic on hash/price/rank/grade channels; floats
  refused there. holds_on: stack Terms, ANOM-030, OP-DEC-06,
  PCIV-DEC-01. supplies_terms: canonicalization decision #8.
  Boundary: f64 gating sites named in OBS-10 still open. Status:
  OPEN. Does not establish: single canonicalizer owner (≥8 archive +
  11 live implementations, RUST-018/ANOM-007).
- **WR-08** Receipts split evidence from provenance; sealed ≠
  succeeded; missing input carries null digest. holds_on: ANOM-021/
  024, PFP-025, fixture receipt shape. supplies_terms: v015 schema
  input, decision C. Boundary: fixture receipt split checked;
  J_checked scoping not yet adopted. Status: OPEN (split
  fixture-checked; scope schema open). Does not establish: custody
  against F01/F06-class host failures.
- **WR-09** The swarm definition needs interfaces to sibling pillars,
  not absorption of them. holds_on: ANOM-001/028, PFP-033,
  OP-DEC-03. supplies_terms: §2 interface list. Boundary: gate,
  genome, operads, sandbox each have a named owner outside the swarm.
  Status: OPEN. Does not establish: that the interfaces as built
  match these terms (ANOM-004/045 say parts do not).
- **WR-10** "Best" is currently a structural claim. holds_on:
  decision #13, ANOM-005/008, PFP-006/035, RUST-029. supplies_terms:
  efficacy protocol candidates (003 §6, 019 frozen campaign).
  Boundary: zero-delta controls WF52/WF53 stand; campaign NOT_RUN.
  Status: OPEN, measurement owed. Does not establish: any
  matched-spend advantage over `direct_with_public_checks`.

---

*End of definition. AuthorityEffect: None. authorized_by: None.*
