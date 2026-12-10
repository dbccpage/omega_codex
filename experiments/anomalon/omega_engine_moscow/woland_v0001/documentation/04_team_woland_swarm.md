# Team woland_swarm

**Team: woland_swarm**
**AuthorityEffect: None**

Source root: `experiments/anomalon/omega_engine_moscow/woland_v0000/woland_swarm`. This pass reads that tree. It does not run pytest or `lake`. Paths below are repo-relative.

## Role: researchers

`woland_v0000/woland_swarm/README.md` is an architecture map. It sets **AuthorityEffect: None** and **authorized_by: None**. It says the map `holds_on` files outside this tree, including `experiments/anomalon/MOSCOW_SYSTEM_MAP.md` and `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md`. The register that is on disk here is `woland_v0000/woland_swarm/decision_closure_register.md`. The README is not itself a receipt. Toolchain evidence, if any, is `verification_receipt.json`, which this pass did not re-execute.

### Winning stack, as the README states it

Each item stays its own claim. Source: `woland_swarm/README.md`.

- Thin zero-math boundary. Protocol traits and opaque payloads stay on `woland_protocol`. Gateway, providers, specialization, and generic stage stay on `woland_core`. The cli, daemon, and mcp shell depend on those crates and not on math, quantum, or homology crates. `AuthorityEffect` is described there as the single variant None. `Woland::enforce()` stays fail-closed (`WOL-DEC-02`). The same README says `woland.exe` is not established by this map. `paper.md` calls the shell crates `PROPOSED_NEW_ARTIFACT`.
- Five-seat blind protocol: Construct, Discriminate, Check, Critique, Integrate. Construct and Discriminate do not see each other until both outcomes are recorded. Critique is candidate-bound. Integrate may reuse a witness by digest and must open a new candidate when the bytes change.
- Seven-stage perimeter, kept as its own list: (1) Intake, (2) Local declarations, (3) Proposed change, (4) Independent check, (5) Guard review, (6) Continuation, (7) Close. `authorized_by` stays None inside the machine. Repository effects stay outside stage 7.
- Eight-letter DDC tape `{E, R, C, I, Λ, D, M, T}`. Motif `CP` is not on this tape. `OBS-04` remains OPEN.
- Four-move witness tower, cited from `experiments/myasi/README.md`: discharge a witnessed obstruction, record a witnessed structure, enlarge the glyph inventory by a forced positive cost, or refuse. Demand accounting `s_next = s - d + b` only when the discharged set is a subset and births are disjoint. The machine does not authorize the next demand.
- Three-stratum operads. Stratum 1 is the closed ten colours plus `DdcOp`. Stratum 2 is the five-tier theory and the workflow quotient. Stratum 3 is prompt colour, `OperadTree`, and hosted families.
- Two-signal danger gate. Quarantine requires both the pattern signal and the danger signal. Signal 2 alone does not select lockdown. `OBS-07`, `OBS-11`, and `CHAL-12` stay OPEN.
- Three-state budget ledger. The README names `PreflightRefused` (spend 0, reservation released), `DispatchedInFlight` / `OutcomeUnknown` (reservation held, no auto-refund), and `Settled` (observed cost). Hashes, prices, ranks, and grades use exact int or `fractions.Fraction`.

The README says the map does not place the seven-act retinue, the OEARS stage count, or the Teamwork stage count inside the executable. They are not merged. `RQ-WOL-04` is OPEN. The seven-stage perimeter is the check perimeter only. `DX1` is OPEN. `omega_retinue_specs` is `PROPOSED_NEW_ARTIFACT` (`WOL-DEC-01` is OPEN).

The README's own non-support sentence: it does not support that OPEN register rows are repaired, that World C crates compile, or that the map promotes any result.

`decision_closure_register.md` records `RQ-WOL-04` OPEN. The row's inherited replay note says on-disk labels included `wf_research_pfp_acts` 7, `wf_research_pfp_packets` 8, `oears_rip_papers` 7, `oears_code` 7, and `teamwork_panel` 22, that lengths 11 and 12 were absent in that replay, and that `stage_counts_merged` is false because `merge_refused_because` is `kl_interval_does_not_hold`. This pass does not re-run that pytest. `DX1` is OPEN on the same register. `authorized_by` stays None.

`paper.md` restates the stack as WS-01 through WS-12 and says it does not support that `lake` or pytest has run, that the proposed shell crates exist, that OPEN rows are repaired, or that `authorized_by` is anything but None. `paper_claim_ledger.md` and `paper_change_log.md` then say several of those non-support sentences are wider than the opened tests and the stored receipt. That tension stays open: the paper file is still not the receipt.

`losing_ideas.md` says it supports forty-three losing rows and does not support that pytest or Lean was rerun for them. `file_inventory.md` holds on `experiments/anomalon/MASTER_FILE_LIST.tsv` and does not support a disk re-hash of those paths. `file_inventory.tsv` is one large inherited inventory file. Its rows were not re-audited. Survey notes `_survey/b1_alpha_v0.md`, `b2_woland_moscow.md`, `b3_pfp_eis_pciv.md`, and `b4_myasi_genesis.md` are source files for those losing rows, not a second winning stack.

`0_asi/README.md` describes a different package in the same tree: exact-rational checks and an Init-only Lean core, with `AuthorityEffect` None. It does not support general asymptotic theorems, authorization of edits, or empirical claims about external LLMs.

## Role: dev python

Two packages live in this tree.

`code/woland_swarm/` is the five-seat package. `0_asi/code/zero_asi/` is a separate package (`solver.py`, `types.py`, `witness_tower.py`, `conflict_chromatic.py`, `open_terms_bisim.py`, `quantum_finite.py`, plus `0_asi/code/cli.py`). `zero_asi` is not the five-seat machine. Its README claims an 8-letter tape and `AuthorityEffect="None"` inside that package. That claim is not a reading of `seats.py`.

Checked against the README winning stack, from the modules named:

| README item | Python on disk | Where |
| --- | --- | --- |
| Thin zero-math boundary | PARTIAL. No `woland_protocol` or `woland_core` crate is in this tree. The Python seam is the code that is present. | `README.md`; `code/woland_swarm/` |
| Five seats Construct, Discriminate, Check, Critique, Integrate | MATCH. `SEATS` is that tuple. Construct and Discriminate are the proposal seats. Check, Critique, and Integrate are post-seal. | `code/woland_swarm/seats.py` |
| Eight-letter DDC tape | MATCH on letters, with spelling `Lambda` in `CLOSED_TAPE` and alias `Λ`. `CP` is refused as outside the closed alphabet by the tests' expectations. | `code/woland_swarm/machine.py` |
| Two-signal danger gate | MATCH on the rule that signal 2 alone takes `TWO_SIGNAL_COLLAPSE` and not the both-signals path. Both signals can record `QUARANTINED` or `DEFENSIVE_LOCKDOWN` inside the both-signals branch. | `code/woland_swarm/operad_eis_pciv.py` |
| Three-state budget ledger | PARTIAL. Code constants are `PreflightRefused`, `OutcomeUnknown`, and `Settled`, plus a `Reserved` label. The README name `DispatchedInFlight` does not appear in this package. | `code/woland_swarm/ledger.py` |
| authorized_by None | MATCH. `AUTHORIZED_BY: None = None` on seats, ledger, fold, and checkers. | `seats.py`, `ledger.py`, `fold.py`, `checkers.py` |
| AuthorityEffect None | MATCH as the string `"None"` on those modules. | same files |

`fold.py` folds events and refuses a receipt whose authority effect or `authorized_by` moves off None. `woland_port.py` returns `IsolationUnavailable` from `sandbox_result` and `RuntimeRefusalV1` from `offline_seam`. Its `_base_stage_plan` is seven act ids `intake`, `retinue_debate`, `carrier_measurement`, `gauge_break`, `gluing_audit`, `compost`, and `terminal_gate`. That plan is not the README's seven-stage perimeter and not the Bulgakov scene names in `005_oewoland`. `w4_receipts.py` and `checkers.py` are further refusal surfaces. None of these modules were re-run.

Test modules, not executed here: `code/tests/test_woland_swarm.py` imports the package and states seat seal, the eight-letter tape, and `authorized_by` None. `code/tests/test_adversarial_bypasses.py` refuses a true `authorized_by`. `code/tests/test_operad_op18_terms.py` checks operad terms and `authorized_by` None. `code/tests/test_w4_scheduler_os_uid.py` expects the receipt string `"None"`. `0_asi/code/tests/test_zero_asi.py` imports `zero_asi`, not `woland_swarm`.

Dev python verdict: the five-seat package binds seats, the tape, the two-signal refusal, and `authorized_by` None; the README's crate boundary and the name `DispatchedInFlight` are not what this Python defines.

## Role: dev lean

Toolchain file `lean4/lean-toolchain` contains `leanprover/lean4:v4.33.0`, which matches the README reproduction line. `lakefile.toml` is the package file the README says enforces `-DwarningAsError=true`. This pass did not open a build log and did not run `lake build --wfail`. `verification_receipt.json` and `0_asi/verification_receipt.json` are stored receipts, not builds performed for this document.

`lean4/wolandswarmcore.lean` imports `Init` only. `AuthorityEffect` has one constructor, `none`. `AuthorizedBy` has `none`. `coreReceipt` sets both to `none`. Theorems present include `core_receipt_on_terms` and `quotient_factorization_iff`. The file's term ids are `quotientFiber`, `carrierCollision`, `threeBitJoin`, `tagWidth`, `componentBound`, `improvementHorizon`, and `lggrDefect`.

`lean4/wolandswarmmachine.lean` imports `Init` only. `AuthorityEffect` has `none` and `kernelCertified`. Moves are `discharge`, `build`, `enlarge`, and `refuse`. `demandStep` is `s - d + b` on `Int`. The effect type includes `kernelCertified`, but `HostStep` can be constructed only at `none`; `host_effect_is_none` and `no_kernel_host` establish this restriction.

`0_asi/lean4/zeroasicore.lean` is a third Lean file, Init-only, with theorems such as `sealed_blind`, `exhausted_iff`, and `twoPointNotZero`. It is the `0_asi` core, not `WolandSwarmCore`.

The five seat names do not appear in these Lean files. The eight DDC letters do not appear as the Python `CLOSED_TAPE`. Those bindings are in `seats.py` and `machine.py`. `paper_claim_ledger.md` already says no opened Lean theorem states the five seats, and that machine `AuthorityEffect` has two constructors while core has one.

`lean4/lake-manifest.json` is the lake package pin file. It was not treated as a successful build.

Dev lean verdict: Lean on disk fixes `authorized_by` to `none` and states finite receipts and the four moves; it does not state the five seats, and the machine's `AuthorityEffect` is wider than the core's single constructor.

## Role: opponent

### seven-act retinue

`README.md` says the seven-act retinue is not merged into the executable. `RQ-WOL-04` is OPEN. The seven acts are not the seven-stage perimeter.

### OEARS stage count

The same sentence leaves the OEARS stage count unmerged. The register row cited above records more than one OEARS label (`oears_rip_papers` 7 and `oears_code` 7) and a separate packet count of 8. Those numbers stay as recorded labels.

### Teamwork stage count

The Teamwork stage count stays unmerged. The same register note records `teamwork_panel` 22 and says lengths 11 and 12 were absent in that replay, while `losing_ideas.md` LOSS-007 records other documents assigning Teamwork 11 and Teamwork 12. This pass does not pick one count.

### seven-stage perimeter

README list only: Intake, Local declarations, Proposed change, Independent check, Guard review, Continuation, Close. `paper.md` says the Python package has no seven-stage walker. The perimeter remains a named check list.

### literary cast

Literary names are not the seat tuple in `seats.py`. This tree does not redefine Hella, Koroviev, or the household list. Those names stay in the `005_oewoland` cast.

### PFP gate personas

PFP gate ids such as `PFP-01-HELLA` are not the five seats. This package does not assign a gate persona to Construct.

### five protocol seats

The only seat roster this package defines is Construct, Discriminate, Check, Critique, Integrate.

### Open objections

1. README says `AuthorityEffect` is the single variant None. `wolandswarmcore.lean` has only `none`. `wolandswarmmachine.lean` also has `kernelCertified`. Both files stay.
2. README names `DispatchedInFlight`. `ledger.py` names `Reserved`, `PreflightRefused`, `OutcomeUnknown`, and `Settled`. The three-state budget ledger is the README claim. The constants are the code.
3. Rejected ideas that stay rejected: LOSS-001 (a healing step that raises purity because entropy falls, refuted on a three-weight rational example in `losing_ideas.md`), LOSS-004 (`CRYSTALLIZED` treated as promotion; `authorized_by` stays None), LOSS-007 (one `DeterministicScheduler` over WF_RESEARCH_PFP, OEARS, and Teamwork). The winning replacement named there is still `PROPOSED_NEW_ARTIFACT` and `RQ-WOL-04`.
4. `file_inventory.tsv` is one source file. Listing it is not a re-audit of every path it names.
5. `0_asi` and `code/woland_swarm` are two packages. Theorems in `zeroasicore.lean` are not seat proofs.
6. OPEN register rows stay OPEN, including `RQ-WOL-04`, `DX1`, `OBS-04`, `OBS-07`, `OBS-11`, and `CHAL-12`. `paper_claim_ledger.md` leaves `WS-01` through `WS-12` OPEN. `paper.md` says `experiments/woland_swarm/code/tests/` is absent; this checkout contains `code/tests/`. That conflict stays open. `authorized_by` remains None. This document describes no promotion path.
