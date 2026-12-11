# Moscow Operads: Woland Swarm Operads Wiring

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Declared protocol contracts across `experiments/woland_swarm/`, `experiments/anomalon/MOSCOW_SYSTEM_MAP.md`, `experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md`, `anomalon/omega_engine_woland/`, `anomalon/omega_engine/pfp/`, `anomalon/omega_engine/operads/`, and `anomalon/omega_engine/crates_rs/{omega_woland,omega_symbol_game,omega_symbol_game_runtime}`.
- **`supplies_terms`:** End-to-end wiring of Woland swarm operads across the 5-seat blind protocol, 7-stage perimeter, 22 primary gates, `TypedWolandOperad`, staged PFP composition, `GateIdeal`, `ExplicitInputAction`, 3-state `BudgetLedger`, `TwoSignalDangerGate`, and `SYMBOL_GAME_PROTOCOL_V2` mediation.
- **`Receipt`:** Wiring diagrams capture static source correspondence and target contracts; runtime execution holds only when verified by crate tests and offline replay receipts.

---

## 1. Thin Zero-Math Executable Boundary & Swarm Specialization

Following [`../../../woland_swarm/README.md`](../../../woland_swarm/README.md) and [`../../../woland_swarm/DECISION_CLOSURE_REGISTER.md`](../../../woland_swarm/DECISION_CLOSURE_REGISTER.md):

- **Layer Separation (`WOL-DEC-02`):** `woland_protocol` and `woland_core` own traits, opaque payloads, gateway routing, providers, and specialization narrowing without direct or transitive math, quantum, or homology dependencies on the default shell.
- **Diagnostic-Only Enforcement (`enforcement_governance_woland.rs`):** `Woland` acts strictly as a `DiagnosticFunctor` returning `InspectionOutcome` and `WolandRecommendation::ReferToBlackrod`; `Woland::enforce()` fails closed with `GovernanceError`.
- **Specialization Narrowing (`SwarmSpecialization`):** Child specialization profiles may only narrow (subset) parent `PortName`s and `SwarmWing`s; widening under composition (`graftAt`) is refused (`SLICE_VIOLATION`).

---

## 2. Five-Seat Blind Protocol, Seven-Stage Perimeter & 22 Primary Gates

1. **Five-Seat Blind Protocol:**
   - Seats: `Construct`, `Discriminate`, `Check`, `Critique`, `Integrate`.
   - `Construct` and `Discriminate` remain mutually isolated until both outcomes are recorded.
   - `Critique` is bound to frozen candidate bytes (`candidate_sha256`); `Integrate` may reuse a witness by digest only when candidate bytes are unchanged, opening a fresh candidate whenever bytes differ.
2. **Seven-Stage Perimeter:**
   - Stages: `(1) Intake`, `(2) Local declarations`, `(3) Proposed change`, `(4) Independent check`, `(5) Guard review`, `(6) Continuation`, `(7) Close`.
   - Repository or publication effects remain outside Stage 7 behind explicit human authorization (`authorized_by: None` inside the machine).
3. **22 Primary Gates & `TypedWolandOperad`:**
   - `primary_gates::typed` (`omega_woland`) and `domain/contracts/gate_contracts.py` bind discriminated request/witness records for all 22 primary gates.
   - `TypedWolandOperad` (`omega_engine_woland/infrastructure/typed_operad.py`) composes four typed operations checked by the OEOP native plan prior to port execution:
     - `woland.hella.sanitize.v1`: `RawPacket -> SanitizedPacket` (strict UTF-8 JSON & declared schema; syntax check only)
     - `woland.begemot.propose.v1`: `(Contract, Context) -> CandidateProposal` (PFP preparation & provider; candidate stays `UNVERIFIED`)
     - `woland.koroviev.audit.v1`: `(CandidateProposal, GroundTruth) -> FlawAudit` (candidate-bound host checker; unavailable check never upgrades to `PASS`)
     - `woland.margarita.verify-duality.v1`: `(PrimalResidual, DualMultiplier) -> DualityReceipt` (exact unweighted L1 residual/dual feasibility/zero gap)
   - All four operations carry `AuthorityEffect: None` and retain `Unheld` / `Unchecked` estate status.

---

## 3. Staged PFP Operad Composition & `SYMBOL_GAME_PROTOCOL_V2` Mediation

### 3.1 Native Staged Pipeline (`RunNativeStagedPfpUseCase`)

- `RunNativeStagedPfpUseCase` (`omega_engine_woland/infrastructure/pfp_staged_operad.py`) executes a linear unary operad tree over `StageFrame0`..`StageFrame11` (`pfp-staged.0.3`):
  - Frame colour $k$ denotes state after the $k$-th requested stage; any prefix-closed subset under `requires` runs natively.
  - Native host checks operation order, arity, and frame colours; Python refines stage payloads through domain checks.
  - Host stages (`1, 5, 7, 8, 9, 10`) never contact a model; Stage 9 derives terminal status from host facts (`VERIFIED_WITH_RESIDUALS` when open obligations remain).

### 3.2 Mediated LLM Transport Chain (`SYMBOL_GAME_PROTOCOL_V2`)

```text
[1] omega_engine_woland/runtime.py
      require_mediated_transport() -> refuses OpenRouterTurnExecutor / RoutedSeatExecutor
[2] omega_engine_pfp/infrastructure/seat_transport/transport.py
      SYMBOL_GAME_PROTOCOL_V2 ("omega.symbol_game.protocol.v2")
[3] omega_engine_woland/infrastructure/live_openrouter_transport.py
      LiveOpenRouterSymbolGameTransport (canonical import from
      omega_engine_pfp.domain.bounded_contexts.verification.contracts.pfp_runtime)
      -> requires DurableRunGateway; binds (task_id, attempt_id, input_sha256)
[4] omega_engine_woland/use_cases/providers/completion.py :: CompletionService
      3-state BudgetLedger: PreflightRefused (0 spend) | DispatchedInFlight/OutcomeUnknown (held) | Settled
[5] omega_engine_woland/infrastructure/providers/http.py -> OEOS RustSymbolGameHost ("provider_http_file")
      Zero Python HTTP sockets; OMEGA_PROVIDER_SECRET_HEADERS in child env -> omega_woland VerifiedHttpClient
[6] omega_engine_pfp/use_cases/pfp_proposal.py :: CheckPfpTaskTurnUseCase
      Returns ModelCompletionOutcomeV1 with AuthorityEffect: None
```

### 3.3 `AntiSkillGatePort`, `TwoSignalDangerGate` & `BudgetLedger`

- **Four-Checkpoint Anti-Skill Gating (`AntiSkillSpecV2`):** `PRE_DISPATCH`, `POST_PRODUCTION`, `PRE_SELECTION`, `PRE_SEAL`, backed by canonical digest binding, `>= 2`-context fixture banks, external human-signed registry, and scoped activation (`FINDING` | `HOLD` | `REFUSE`).
- **Two-Signal Danger Gate (`TwoSignalDangerGate`):** Quarantine requires **both** pattern match (Signal 1) and confirmed danger (Signal 2). Signal 2 alone refuses lockdown (`TWO_SIGNAL_COLLAPSE` on missing signal independence).
- **Three-State `BudgetLedger` (`OPP-03`):**
  1. `PreflightRefused`: local/import/FFI pre-wire failure (`0` micro-USD spend, reservation released).
  2. `DispatchedInFlight` / `OutcomeUnknown`: post-transmit crash or timeout (reservation held, no auto-refund).
  3. `Settled`: observed exact integer micro-USD cost recorded.

---

## 4. Formal Woland Swarm Operad Obligations (`OmegaEngine.Moscow.Operads.WolandSwarm`)

The retired `anomalon/lean4/research_programs/woland/*.lean` specification documented in `omega_engine_woland/documentation/formal_operad_contract.md` is reconstructed in `omega_codex_1` under `fm/lean/OmegaEngine/Moscow/Operads/WolandSwarm.lean` (`import Init` only, zero `Classical.choice`):

| Obligation | Reconstructed Core Model | What It Establishes (On Declared Terms) |
|---|---|---|
| **Swarm Specialization Closure** | `SwarmSpecialization` + `graftAt` | Composing narrowed slices never widens `PortName` or `SwarmWing` sets |
| **Bounded `SkillOperand` Filter** | `SkillOperand` (`Promoted`-only, `<= 3`, `<= 1200` tokens) | Unpromoted (`Candidate`/`Suppressed`) and over-budget operands never pass selection |
| **`TwoSignalScreen` Truth Table** | `TwoSignalScreen` (`ImmuneScreenPort`) | Both signals -> `Quarantine`; single signal -> `TWO_SIGNAL_COLLAPSE` refusal; clean -> `AllowDiagnostic` |
| **`WorkflowQuotient` Idempotence** | `WorkflowQuotient` ($A \circ A = A$) | Adjacent idempotent collapse preserves port typing and noncommuting order |
| **`GateIdeal` Hereditary Rejection** | `GateIdeal` two-sided closure | Rejected execution occurrences close two-sidedly under `graftAt`; `identityTree` remains outside a non-trivial ideal |
| **`ExplicitInputAction` Equivariance** | Finite bijection input reindexing | Action identity/composition/inverse, nested `i + j`, and disjoint `k + arity - 1` equivariance with `graftAt` |
| **`DemandStep` / `HostStep` Accounting** | `demandStep s d b = s - d + b` | Disjoint birth/discharge accounting, `addXrx` refusal, and `AuthorityEffect.none` indexing |

---

## 5. Claim Hygiene Summary

1. **What this document supports:** Complete architectural wiring of the Woland swarm operad stack from Python orchestration and `SYMBOL_GAME_PROTOCOL_V2` mediation down to Rust (`omega_woland`, `omega_moscow_operads`) and core-only Lean (`WolandSwarm`).
2. **What it does not support:** Live execution of World C `omega_symbol_game` without building its binary, empirical LLM delivery gains (contradicted by `WF52`, `WF53`, `GUEST_SHOWCASE_V1RC`, `R2`–`R4`), or any automated promotion authority (`AuthorityEffect: None`).
3. **Narrowest defensible claim:** Under the declared `Terms`, Woland swarm operads separate blind seat execution, mediated PFP transport, 3-state micro-USD accounting, two-signal gating, and hereditary rejection closure behind `AuthorityEffect: None`.
4. **Next test needed:** Verify `WolandSwarmOperad` Rust tests (`cargo test --offline -p omega_moscow_operads`), `test_typed_operad.py` / `test_native_staged_operad.py` in `anomalon`, and `lake -d fm/lean build OmegaEngineMoscowOperads`.
