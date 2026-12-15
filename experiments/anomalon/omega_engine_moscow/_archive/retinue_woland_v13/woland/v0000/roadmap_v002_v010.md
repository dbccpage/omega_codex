# Woland roadmap v002–v010

**AuthorityEffect:** None
**authorized_by:** None

**Terms:** These are rough drafts for review. Each section `holds_on` the v001 design in `experiments\anomalon\omega_engine_moscow\woland_retinue_v01_outline.md` and the source lines named in that section. It `supplies_terms` one new capability over the previous version, one demo, and one falsifier. A `Receipt` for a version does not exist until that version is built and run. This file is not a `Receipt`. `authority_effect` stays `None`. `authorized_by` stays null.

v001 is the base: five seats, one stage list, closed colours, candidate antibodies, integer `cost_usd` `0`. Each later version adds one capability and does not repeat an earlier one. Signal-2-alone lockdown is not assigned. The research-stack scheduler merge is not assigned (`RQ-WOL-04` stays OPEN). Production signing is not assigned (`DX1` stays OPEN). No version links to `code\rust\` or builds `code\rust\anomalon\`.

## v002

**Goal.** Record the three budget states on a run that still spends integer `0`.

**New capability.** `PreflightRefused` (spend `0`, reservation released), `OutcomeUnknown` (reservation held, refund refused), and `Settled` (observed integer spend, which v002 still requires to be `0`). v001 only stores `cost_usd` `0` and does not keep these states.

**Draws on.** `woland_crate_boundary_review.md` lines 53–56 and `woland_swarm\paper.md` lines 146–150, read in the design pass. This draft does not edit those files.

**Demo.** A scripted pre-send refusal lands in `PreflightRefused` with spend `0`. A scripted post-send timeout lands in `OutcomeUnknown`, and a refund call is refused. A finished free call lands in `Settled` with spend `0`.

**Falsifier.** A test that refunds `OutcomeUnknown`, a `Settled` row whose spend is a float, or a `Settled` row whose integer spend is not `0`, must fail. Paid dispatch stays off.

## v003

**Goal.** Attach a closed eight-letter tape to a mined pattern.

**New capability.** A mined operad may carry a letter sequence from `{E, R, C, I, Λ, D, M, T}` only. The string `CP` is refused. v001 stores stage names, not these letters.

**Draws on.** `woland_swarm\paper.md` lines 86–90. `OBS-04` stays OPEN. v003 does not edit the live motif list.

**Demo.** A fixture trace of legal letters is mined. A fixture that contains `CP` is refused before mining.

**Falsifier.** A test that accepts `CP`, or a ninth letter, must fail.

## v004

**Goal.** Add a two-signal quarantine record next to v001 antibodies.

**New capability.** A quarantine row is written only when a pattern signal and an independent danger signal both match. Signal 2 alone does not select a lockdown status. Row status stays `CANDIDATE`. v001 antibodies stay the regex or `field_equals` screen; they do not gain this rule.

**Draws on.** `woland_swarm\paper.md` lines 114–124 and `LOSS-025` in `losing_ideas.md`. Those two texts do not use one status string for Signal 2 alone: the paper's reference object names `TWO_SIGNAL_COLLAPSE` there, and `LOSS-025` names `DIAGNOSTIC_ONLY` on the OEEIS branch. v004 does not pick one of those strings. `OBS-11` stays OPEN. No version adopts Signal-2-alone lockdown. `CHAL-12` is not this row.

**Demo.** A fixture with Signal 2 only, severity marked high, does not write a quarantine row. A fixture with both signals writes a quarantine row whose status is `CANDIDATE`.

**Falsifier.** A test where Signal 2 alone selects a lockdown status must fail.

## v005

**Goal.** Split a prompt genome from a causal edge and a non-causal precedent.

**New capability.** One content-addressed genome record, one causal edge that refuses a self-edge, and one retrieved precedent whose causal weight is `Fraction(0)`. No promotion step. `authority_effect` stays `None`. v004 does not store genomes.

**Draws on.** `woland_swarm\paper.md` line 22 calls `PromptGenomeV1` the content-addressed genome and says `RetrievedPrecedent` carries zero causal weight. Lines 132–134 name no self-edge and `Fraction(0)` for a retrieved precedent. Curvature is not filled in by this version. `LOSS-030` is not reversed here.

**Demo.** A fixture with two different genome byte strings stores two ids. A retrieved precedent does not increment the causal-edge count.

**Falsifier.** A self-edge that is stored, or a precedent that changes the causal count, must fail.

## v006

**Goal.** Check one bounded Lean snippet with `import Init` only.

**New capability.** The host runs one Lean command on a snippet the Integrate seat emitted, and records the exit code. A pass is a toolchain record. It is not a result about the prompt task. Imports other than `Init` are refused before the command. v005 does not call Lean.

**Draws on.** `woland_swarm\paper.md` line 34 says `WolandSwarmCore.lean` imports `Init` only. Line 35 says `WolandSwarmMachine.lean` imports `Init` only. Line 33 names those two libraries in `lakefile.toml` and does not state an import. This draft does not claim those files were built in the design pass.

**Demo.** A fixture snippet with a type error is recorded with a non-zero exit. A one-line `Init` snippet the test expects to compile is recorded with exit `0`. An empty submitted snippet is refused before the command. A missing process result is refused. Exit `0` with empty stdout and empty stderr is quiet compiler success and is stored with that exit. Lean prints diagnostics rather than an unconditional success message, so empty stdout and stderr on exit `0` is a legal success record.

**Falsifier.** A snippet whose import line is not `Init` must be refused. An empty submitted snippet, or a missing process result, must not be stored as a pass. Quiet compiler success must not be refused for empty stdout or empty stderr.

## v007

**Goal.** Add a local Symbol Game shell that returns a typed refusal or a replay id.

**New capability.** One local action accepts a sealed candidate and returns either a typed refusal or a replay id, with `authority_effect` `None`. The crate does not gain a Cargo path dependency on `code\rust\runtime\symbol_host_runtime`. That directory may be read for ideas. v006 does not talk to a symbol host.

**Draws on.** The directory `code\rust\runtime\symbol_host_runtime` was present in the design pass. Its sources were not copied.

**Demo.** A dry-run of the new action returns a typed refusal and does not open a network socket.

**Falsifier.** A `Cargo.toml` path dependency on `symbol_host_runtime`, or a host reply with no refusal code and no replay id, must fail.

## v008

**Goal.** Hold the retinue roster as data while the live call set stays the five v001 seats.

**New capability.** A roster file whose active seats are Construct, Discriminate, Check, Critique, and Integrate. Other names, re-read from disk in that version, are inactive labels. This draft does not fix those strings. A default run that calls a sixth model seat is refused. v007 does not load a roster.

**Draws on.** The heading `2.1 The Retinue Roster, Personas & Registries` in `woland_v0001\02_woland_retinue_gates_and_teamwork.md`. The body of that file was not used to copy names.

**Demo.** A default dry-run calls exactly the five seats. A fixture that enables a sixth seat without a review flag is refused. This roadmap does not set that flag.

**Falsifier.** A default run whose call list is not exactly those five names must fail.

## v009

**Goal.** Record the four tower moves without authorizing a next demand.

**New capability.** The moves are discharge, build, enlarge, and refuse. Discharge and build write the demand step. Enlarge and refuse keep the prior demand. `s_next` is `s - d + b` on `int` or `fractions.Fraction`, and only discharge and build write it. An `xrx` change routes to refuse and does not write `s - d + b`. `authorized_by` stays null. v008 does not record these moves.

**Draws on.** `woland_swarm\paper.md` line 23 states the refuse route and `s - d + b`. Line 90 states `s_next` on `int` or `fractions.Fraction`. Line 140 states four legal moves: discharge a witnessed obstruction, record a witnessed structure, enlarge the glyph inventory by a forced positive cost, or refuse. Line 142 defines `Move` as `discharge`, `build`, `enlarge`, and `refuse`. On that line, `demandAfterMove` writes `demandStep` for discharge and build and keeps the prior demand for enlarge and refuse, and `changeIsXrx` on `addXrx` forces the prior demand through `demandAfterChange`. `0_asi\README.md` links `experiments/woland_swarm/0_asi/code/zero_asi/witness_tower.py`. That module was not opened, and that link target was not checked on disk. v009 reads the module before any copy.

**Demo.** One integer discharge on a fixture updates the demand by `s - d + b`. One enlarge leaves the demand unchanged.

**Falsifier.** An enlarge that changes the demand, or an `xrx` step that writes `s - d + b`, must fail.

## v010

**Goal.** Add one stratum-2 collapse fixture on top of v001 operad counts and the v003 letters.

**New capability.** On a fixture, adjacent identical idempotent stage labels collapse to one label, and two distinct labels keep their order. v010 does not add a second `omega_moscow_operads` workspace member.

**Draws on.** `woland_swarm\paper.md` lines 102–112, which describe three strata and an `A` then `A` collapse versus an `A` then `B` order split. The design pass did not execute that function.

**Demo.** Fixture `A` then `A` stores one collapsed id. Fixture `A` then `B` stores both ids in order.

**Falsifier.** A test that collapses `A` then `B` into one id must fail.

## Claim boundary

1. **What this supports:** Nine short drafts, v002 through v010, each with one new capability, one demo, and one falsifier, aligned with the leave-out list in the v001 design.
2. **What this does not support:** That any of these versions is built, that OPEN decision-register rows are closed, or that a demo fixture is a mathematical result.
3. **Narrowest defensible claim:** The capability named in each section is the only new one that section assigns, and the same capability is not assigned to two versions in this file.
4. **Next test needed:** Review these drafts against the v001 design before any v002 build starts. A version whose demo cannot be stated as a failing test does not start.
