# Woland roadmap v013–v025

**AuthorityEffect:** None
**authorized_by:** null

**Terms:** This roadmap `holds_on` the v001–v012 callable contracts as
preserved by `woland_v013` (`src/rust/omega_engine/woland_v013/`, one
library, one CLI, `--compat v001`–`--compat v012` profiles around one
shared implementation) and on the design entry point
`../design.md`. It `supplies_terms` one bounded milestone per version,
v014 through v025. Each milestone names a single owner, its terms, the
currently failing positive case, the near miss it must refuse, the
exact test command, a rollback point, and open obligations. A plan is
not a `Receipt`; a milestone has a receipt only after it is built and
run. Where current code already performs the scoped operation, the
milestone is an integration or replay test against that code, not a
parallel runtime.

`RQ-WOL-04`, `DX1`, `OBS-04`, `OBS-11`, `CHAL-12`, and `NEXT-W-1`
stay OPEN unless a separate receipt discharges a specific obligation.
No milestone below closes one by assertion.

## v013 — the maintained implementation (landed with this roadmap)

`woland_v013` preserves the v001–v012 contracts: v001 `validate`,
`canon`, `mine-operads`, `screen`, `receipt` (seven-colour protocol,
SHA-256, strict fields, integer cost zero, clean-control screening);
v002 `budget` (three-state ledger at integer spend 0); v003 `tape`
(closed `E R C I Λ D M T`, `Lambda` spelling accepted, `CP` refused);
v004 `quarantine` (two independent signals; Signal 2 alone unwritten);
v005 `genome` (exact UTF-8 content IDs, replayable events, self-edge
refusal, zero-weight precedents, locking, atomic writes); v006 `lean`
(strict snippet intake, pinned Lean 4.33.0 exit record, quiet success
vs error vs unavailable compiler); v007 `symbol` (deterministic dry
run, typed refusal or sealed replay ID); v008 `roster` (22 ordered
Teamwork seats); v009 `tower` (exact arbitrary-precision `s - d + b`,
`xrx` writes no new demand); v010 `collapse` (adjacent equal labels);
v011 `mine-operads` with `prompt_template_id` (13 declared template
references); v012 `catalog` (11 stage and 20 mode references at
upstream Anomalon commit `9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e`,
lookups with no execution effect).

Default contract (no `--compat`): every command callable, mining
route is the v011 template-aware route, refusals carry `row: null`.
Per-profile wire differences are preserved: v001–v004 refusals emit
`ok`/`error` only, v005–v012 also emit `row: null`; v001 mining
accepts `traces` alone and refuses `prompt_template_id`, v011
requires both, each profile rejects the other's input.

The crate requires Rust 1.90 or later. The `lean` command invokes Lean 4.33.0
with the caller's OS permissions. Its import check restricts the source
syntax and the receipt records the compiler exit and output flags. Use
trusted snippets when running the command on the host.

v001–v012 remain available as compatibility oracles and recorded
source versions. Their status as maintained implementations retires
when callers select the v013 routes and the comparisons in the v013
receipt pass; that retirement is recorded separately, not here.

## v014 · OP-18 port binding

- **Owner:** Woland maintainer (single owner; name recorded in the
  milestone receipt).
- **Terms:** OP-18 review in `08_op18_review.md`. The live owner is
  `omega_moscow_operads` (`PolyForm-Noncommercial-1.0.0`); the
  standalone prototype is an independent oracle. No live-crate source
  is copied into the thin v013 binary without a license decision.
  v001's seven response colours stay distinct from OP-18's `C_10`.
- **Obstruction:** wire boundaries lose subtype identity after
  erasure (`Audit.hype_hits` and `Audit.verdict` both erase to
  `Audit`).
- **Operation:** one versioned port-and-facet adapter in v013 against
  the live owner and the prototype oracle, with the §3 mismatch cases
  frozen under named profiles or converted under a versioned rule.
- **Positive case (currently failing):** a settled `Audit.verdict`
  port with the five facets binds through the v013 wire boundary.
- **Near miss (must refuse):** the same port with `Audit.hype_hits`
  swapped in; also the profile-specific base-only (`Audit` as
  actual), unknown-colour (`Audit.unknown`), and mixed
  missing-plus-unknown facet cases from the review.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test op18_port_binding`
- **Rollback point:** the v013 tag/commit before the adapter; the
  adapter is additive behind its own command/profile.
- **Open obligations:** license decision for any live-crate reuse;
  JSON non-string intake case (`42` → `OI2_PORT`) exercised at the
  JSON boundary.

## v015 · Sealed intake and run receipt

- **Owner:** Woland maintainer.
- **Terms:** retinue outline receipt gap (JSON null for missing input
  plus refusal fields vs v001 `receipt` string digest and fixed keys)
  decided as a versioned receipt under this milestone; v001 legacy
  wire profile stays intact.
- **Obstruction:** a run can conflate missing input, empty input,
  sealed output, and a checked final candidate.
- **Operation:** explicit intake states, candidate IDs, stage/stop
  outcomes, and one versioned run receipt; receipt construction and
  replay for the canned v001 lane (five-seat dry-run, five mined
  groups, zero kept/dropped antibodies, zero calls, integer zero
  cost) assigned here and to v013.
- **Positive case (currently failing):** replay the canned v001 lane
  with zero calls, including an incomplete branch that still mines
  and seals.
- **Near miss (must refuse):** a fabricated digest for missing input;
  a second seal of the same run.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test sealed_intake`
- **Rollback point:** v014 receipt commit; legacy `receipt` command
  unchanged.
- **Open obligations:** `NEXT-W-1` replay kept separate from the
  canned dry-run; historical receipts stay frozen.

## v016 · Checked DDC steps

- **Owner:** Woland maintainer.
- **Terms:** retinue solver finite pieces mapped here (explicit
  demand/report/witness/terms, exact arithmetic, repair-before-lift,
  refusal and `OracleNeeded`, loss and transport receipts, acyclic
  solution record). Historical v003 fixture scope stays callable.
- **Obstruction:** a legal tape letter alone carries too little
  evidence for a transition.
- **Operation:** check before/after states and the typed witness for
  one selected finite tape segment.
- **Positive case (currently failing):** a checked repair preserves
  its carrier and records replay.
- **Near miss (must refuse):** an `I` state change without its
  witness, a terminal with open residuals, a lift missing one
  required bit.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test checked_ddc_steps`
- **Rollback point:** v015 receipt commit; v003 `tape` profile
  unchanged.
- **Open obligations:** `OBS-04` stays OPEN; live motif not edited.

## v017 · Durable budget and transport boundary

- **Owner:** Woland maintainer.
- **Terms:** crate-boundary review items mapped here (thin dependency
  graph, opaque envelope, byte transport vs seat orchestration,
  budget hold, canonical float policy, immune port ownership);
  scripted transports only, offline fixtures.
- **Obstruction:** v002 represents ledger states without durable
  intent or reconciliation.
- **Operation:** a scripted byte-transport port and a reconciled
  intent/reply journal over the v002 three-state ledger.
- **Positive case (currently failing):** pre-send refusal calls
  transport zero times and releases at zero spend; a post-intent
  timeout stays `OutcomeUnknown` with its reservation held across
  restart.
- **Near miss (must refuse):** replayed settlement; a premature
  refund of a held reservation.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test durable_budget`
- **Rollback point:** v016 receipt commit; v002 `budget` profile
  unchanged.
- **Open obligations:** paid dispatch stays off; `DX1` signing stays
  outside the machine.

## v018 · Blind handoff and candidate recheck

- **Owner:** Woland maintainer.
- **Terms:** five blind roles and stage/input matrix from the retinue
  outline; roster binding remains data (v008), not orchestration.
- **Obstruction:** an integration can reuse evidence after candidate
  bytes change.
- **Operation:** host-enforced isolated proposal inputs and
  digest-bound Check, Critique, and Integrate records.
- **Positive case (currently failing):** both proposal outcomes seal
  independently and a revised candidate gets its own check.
- **Near miss (must refuse):** a leaked sibling proposal, a stale
  critique, a reused digest for altered bytes.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test blind_handoff`
- **Rollback point:** v017 receipt commit.
- **Open obligations:** `RQ-WOL-04` scheduler merge stays OPEN; the
  seven-act, OEARS, and Teamwork stage lists stay unmerged.

## v019 · Scoped evidence replay

- **Owner:** Woland maintainer.
- **Terms:** Swarm3 pilots kept as scoped fixtures (TFQ-2520
  local-to-global counterexample, DER-10568 catalogue/unit/link
  distinctions, WF52 custody drift, WF53 no-delivery-delta controls);
  historical receipts preserved.
- **Obstruction:** a recorded verdict can stand in for a fresh check.
- **Operation:** evidence returned bound to claim, candidate,
  checker, source, and toolchain.
- **Positive case (currently failing):** replay one pinned finite
  Swarm3 fixture and reproduce its recorded verdict from the bound
  evidence.
- **Near miss (must refuse):** a mismatched coefficient system; a
  compared snapshot whose bytes changed since the receipt.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test evidence_replay`
- **Rollback point:** v018 receipt commit.
- **Open obligations:** frozen claims rechecked after byte changes;
  no live runner wrappers revived.

## v020 · Declared projection and graph repair

- **Owner:** Woland maintainer.
- **Terms:** declared human projection with its loss ledger and graph
  tasks from `005_oewoland`; retinue solver repair-before-lift order.
- **Obstruction:** a report can omit a load-bearing distinction.
- **Operation:** one declared finite graph task with measured
  projection loss and a permitted repair on the same carrier.
- **Positive case (currently failing):** a valid repair recomputes
  the residual and retains source correspondence.
- **Near miss (must refuse):** a dropped witness, a forbidden edge
  edit, an unmeasured residual presented as zero.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test projection_repair`
- **Rollback point:** v019 receipt commit.
- **Open obligations:** unresolved verification/custody terms from
  `005_oewoland` carried explicitly, not closed by the fixture.

## v021 · Evidence-bound screening

- **Owner:** Woland maintainer.
- **Terms:** v001 screen and v004 quarantine contracts preserved as
  separate profiles; `OBS-11` and `CHAL-12` stay OPEN.
- **Obstruction:** a quarantine or antibody candidate may have no
  independent witness or may hit benign controls.
- **Operation:** compose screening with candidate-bound evidence and
  independent signal handling.
- **Positive case (currently failing):** a candidate matches its
  failing witness, clears benign controls, and obtains a
  candidate-only two-signal row.
- **Near miss (must refuse):** a self-matching benign control; danger
  signal alone leaves quarantine unwritten.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test evidence_screening`
- **Rollback point:** v020 receipt commit; v001 `screen` and v004
  `quarantine` profiles unchanged.
- **Open obligations:** no Signal-2-alone lockdown status is
  selected, under any string.

## v022 · Deterministic mining proposals

- **Owner:** Woland maintainer.
- **Terms:** deterministic miner with independent checker replay from
  `005_oewoland`; mined observations are inert proposals, never
  adopted rules.
- **Obstruction:** a precedent can be mistaken for causality, or a
  mined observation for an adopted rule.
- **Operation:** mine inert proposals from exact frozen observation
  bytes and an independent replay result.
- **Positive case (currently failing):** a complete observation
  yields the same proposal digest on replay.
- **Near miss (must refuse):** a substituted checker receipt; a
  zero-weight precedent counted as a causal edge; a demand to install
  a proposal.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test mining_proposals`
- **Rollback point:** v021 receipt commit; v001/v011 mining profiles
  unchanged.
- **Open obligations:** template provenance stays outside the operad
  ID.

## v023 · Checked gluing and continuation

- **Owner:** Woland maintainer.
- **Terms:** bounded gluing and stasis counterexamples from the
  workflows material, with their terms; retinue solver acyclic
  solution record mapped here.
- **Obstruction:** locally green handoffs can omit compatibility
  conditions needed globally.
- **Operation:** compose one finite set of sealed boundary
  observations under explicit terms and record the solution graph.
- **Positive case (currently failing):** compatible handoffs with
  complete evidence produce a bounded continuation candidate.
- **Near miss (must refuse):** a local/global counterexample, a cycle
  in use-before edges, or a missing transport record leaves a
  contradiction or unresolved result, not a continuation.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test checked_gluing`
- **Rollback point:** v022 receipt commit.
- **Open obligations:** finite evidence stays distinct from a
  research programme or a licensed action.

## v024 · One-change authority boundary

- **Owner:** Woland maintainer.
- **Terms:** proposer/evaluator/authorizer separation; the existing
  `code/rust/three_role_gate` is the authority owner; Woland's own
  output remains non-authorizing (`AuthorityEffect: None`, null
  `authorized_by`); test-only grant path only.
- **Obstruction:** a candidate or a check can be confused with
  permission.
- **Operation:** verify the separate test-only handoff to the
  three-role gate: one license, one scoped change.
- **Positive case (currently failing):** an authorized test fixture
  consumes its license and records its single scoped change
  atomically.
- **Near miss (must refuse / no-write):** replay of a consumed grant;
  expired, revoked, or wrong-scope grant; aborted commit leaves no
  write.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml --test authority_boundary`
- **Rollback point:** v023 receipt commit.
- **Open obligations:** `DX1` production signing stays outside the
  machine; no production grant path is created.

## v025 · Retained-source release

- **Owner:** Woland maintainer.
- **Terms:** retirement disposition in
  `09_moscow_coverage_retirement.md`; retirement itself is a
  separate, reviewable change after the replacement is at a stable
  revision.
- **Obstruction:** runtime and validation still depend on deprecated
  sources.
- **Operation:** close the compatibility and migration checks on a
  fresh checkout using only retained sources and pinned history.
- **Positive case (currently failing):** v013 parity and the
  implemented milestone suites run with the retirement paths absent.
- **Near miss (must block final retirement):** a live import, a
  dangling doc link, a missing fixture, or a weakened historical
  coverage check.
- **Test command:**
  `cargo test --offline --locked --manifest-path src/rust/omega_engine/woland_v013/Cargo.toml`
  plus the documentation-set checker named in the retirement
  disposition, run on the post-deletion tree.
- **Rollback point:** the pre-deletion commit recorded in the
  retirement change; deletion stays pending for any uncovered path.
- **Open obligations:** exact old evidence reachable by immutable
  source and blob references; historical receipts intact.
