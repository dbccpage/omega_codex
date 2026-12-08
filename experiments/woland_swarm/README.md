# woland_swarm architecture map

**AuthorityEffect:** None.
**authorized_by:** None.
**GenesisEffect:** None.

**Terms:** This map `holds_on` `experiments/anomalon/MOSCOW_SYSTEM_MAP.md`, `experiments/anomalon/WOLAND_RETINUE_V01_OUTLINE.md`, `experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md`, `experiments/anomalon/PHASE2_RESEARCH_DESIGN.md`, `experiments/anomalon/wave0_spine_lock.json`, `experiments/anomalon/README.md`, `experiments/anomalon/MASTER_FILE_LIST.tsv`, and the rows in `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md`. It `supplies_terms` the winning stack and the reproduction procedure below. A `Receipt` appears only after those commands are run and their outputs are stored. This file is not that `Receipt`.

## Winning stack

The stack selected for this tree is the one in the decision register:

- Thin zero-math woland executable boundary. Protocol traits and opaque payloads stay on `woland_protocol`. Gateway, providers, specialization, and generic stage stay on `woland_core`. The cli, daemon, and mcp shell depend on those crates and not on math, quantum, or homology crates. `AuthorityEffect` is the single variant None. `Woland::enforce()` stays fail-closed as a diagnostic referral, not a Python runtime bridge (`WOL-DEC-02`).
- Five-seat blind protocol: Construct, Discriminate, Check, Critique, Integrate. Construct and Discriminate do not see each other until both outcomes are recorded. Critique is candidate-bound. Integrate may reuse a witness by digest and must open a new candidate when the bytes change.
- Seven-stage perimeter: (1) Intake, (2) Local declarations, (3) Proposed change, (4) Independent check, (5) Guard review, (6) Continuation, (7) Close. Repository or publication effects stay outside stage 7 and require a separate human grant. `authorized_by` stays None inside the machine.
- Eight-letter DDC tape `{E, R, C, I, Λ, D, M, T}`. Motif `CP` is not on this tape (`OBS-04` remains OPEN).
- Four-move witness tower from `experiments/myasi/README.md`: discharge a witnessed obstruction, record a witnessed structure, enlarge the glyph inventory by a forced positive cost, or refuse. Demand accounting on that tower is `s_next = s - d + b` only when the discharged set is a subset and births are disjoint. The machine does not authorize the next demand.
- Three-stratum operads. Stratum 1 is the closed ten colours plus the eight-letter `DdcOp`. Stratum 2 is the five-tier theory, estate kernel, and workflow quotient `A` composed with `A` equals `A`. Stratum 3 is prompt colour, `OperadTree`, and hosted families. `pfp_operads` owns `ImmuneScreenPort` with no EIS crate dependency (`OP-DEC-03`).
- Two-signal danger gate. Quarantine requires both the pattern signal and the danger signal. Signal 2 alone does not select lockdown. `OBS-07`, `OBS-11`, and `CHAL-12` stay OPEN until that rule is the live path.
- Three-state budget ledger. `PreflightRefused` spends 0 and releases the reservation. `DispatchedInFlight` / `OutcomeUnknown` holds the reservation with no auto-refund. `Settled` records the observed cost. Hashes, prices, ranks, and grades use exact int or `fractions.Fraction` only.

Live World B ownership stays on `code/rust/protocol/` and `code/rust/runtime/symbol_host_runtime/` (`D-wo_005-1`). `code/rust/anomalon/` stays unwired. `cog_ops` stays Tier 2 (`COG-DEC-01`). Sandbox posture stays `IsolationUnavailable` (`W-05`). Canonical JSON profiles are `omega-canonical-v1` and `rfc8785-jcs` (`W-02`).

## What this map does not place inside the executable

Math crates stay behind an optional adapter, not on the default shell. The seven-act retinue, the OEARS stage count, and the Teamwork stage count are not merged (`RQ-WOL-04` is OPEN). The seven-stage perimeter is the check perimeter, not a claim that those three schedulers share hysteresis bounds. Production signing stays outside the repo (`DX1` is OPEN). `omega_retinue_specs` is `PROPOSED_NEW_ARTIFACT` (`WOL-DEC-01` is OPEN).

## Reproduction

These are the only reproduction commands. Run the first from `experiments/woland_swarm/lean4` with toolchain `leanprover/lean4:v4.33.0` (`lakefile.toml` enforces `-DwarningAsError=true`):

```
lake build --wfail
```

Then, from the repo root, run:

```
py -3.12 -m pytest -q experiments/woland_swarm/code/tests --basetemp=experiments/woland_swarm/.pytest_tmp
```

The verifier deletes `experiments/woland_swarm/.pytest_tmp` after that command. The recorded toolchain output lives in `experiments/woland_swarm/verification_receipt.json` (this map is not itself a `Receipt`).

## Claim boundary

1. **What this supports:** A disk-backed architecture map of the eight-part winning stack, the AuthorityEffect None firewall, and the two reproduction commands above for `experiments/woland_swarm/lean4` and `experiments/woland_swarm/code/tests`.
2. **What it does not support:** That OPEN rows in the decision register are repaired, that World C crates compile, or that this map promotes any result (toolchain execution evidence resides in `verification_receipt.json`, not this map).
3. **Narrowest defensible claim:** On the stated `Terms`, `woland_swarm` is specified as the thin zero-math boundary plus the five-seat protocol, seven-stage perimeter, eight-letter DDC tape, four-move witness tower, three-stratum operads, two-signal danger gate, and three-state budget ledger, with `authorized_by` None.
4. **Next test needed:** Re-run the two commands above after any edit to `experiments/woland_swarm/lean4` or `experiments/woland_swarm/code`, delete `experiments/woland_swarm/.pytest_tmp`, and update `experiments/woland_swarm/verification_receipt.json` with `AuthorityEffect: None`.
