# Coloured Planar Polarized Operads for Non-Authoritative Multi-Agent Composition and Woland Swarm Workflows

**AuthorityEffect:** None.  
**GenesisEffect:** None.  
**Collection:** Archive Band 008 ([`../README.md`](../README.md)) — Single Canonical Operads Paper (`R1`).  
**Canonical Documentation Hub:** [`experiments/anomalon/moscow/operads/README.md`](../../../../experiments/anomalon/moscow/operads/README.md).  
**Terms (`holds_on`, `supplies_terms`, `Receipt`):**
- **`holds_on`:** Closed ten-colour universe $\mathcal{C}_{10}$, eight settled `OP-18` subcolours (`Base.sub`), strictly planar non-symmetric tree syntax (with explicit finite input reindexing where declared), exact integer/rational arithmetic (zero floats), `AuthorityEffect: "None"`, and checked offline replay in Lean `4.33.0`, Python `3.12`, and Rust `1.99.0`.
- **`supplies_terms`:** Unified mathematical and systems specification covering `OP-01`–`OP-24`, `OP-18` subcolour erasure, `OP-19` four-polarity completion, the three-stratum Rust/Python/Lean architecture, Woland swarm operadic composition (`SW-01`–`SW-02`, `WOL-OP-01`–`WOL-OP-05`) and bounded DDC repair, mandatory negative controls, and explicit `NONCLAIM` boundaries.
- **`Receipt`:** Prose carries `AuthorityEffect: None`. Substantive claims hold only where bound to checked witnesses and falsifiers in [`paper_claim_ledger.md`](paper_claim_ledger.md).

---

## 1. Purpose and Canonical Consolidation

Across the Proposal Fidelity Protocol (`PFP`) and Anomalon/Moscow estates, operadic typing and composition emerged across three overlapping arenas:

1. **The `v0.0` + `OP-18` Reference Oracle ([`experiments/pfp/operads/`](../../../../experiments/pfp/operads/README.md)):** Self-contained core-only Lean `4.33.0` (`PfpOperads.lean`, `Subcolours.lean`), pure-stdlib Python (`39/39` passing tests), and standalone `std`-only Rust (`26/26` passing tests) verifying `parity_vectors.json` byte-for-byte.
2. **Live World B & World C Three-Stratum Crates and Python Compilers:** `omega_operad_canon`, `engine_operad_theory` / `omega_operad_theory`, `omega_operads`, `pfp_operads`, `omega_obstruction_transfer`, `symbol_host_runtime`, and `omega_engine_operads`.
3. **Woland Swarm Operads & Bounded DDC Repair ([`experiments/woland_swarm/`](../../../../experiments/woland_swarm/README.md) and [Paper 018](../pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md)):** Five-seat blind protocol, seven-stage perimeter, twenty-two primary gates (`TypedWolandOperad`), staged PFP operad pipelines, hereditary `GateIdeal` rejection closure, `ExplicitInputAction`, three-state micro-USD `BudgetLedger`, and two-signal danger gating.

This manuscript serves as the **single canonical operads paper** under Archive Band 008, preserving in place the earlier `v0.0` baseline paper ([`experiments/pfp/operads/paper.md`](../../../../experiments/pfp/operads/paper.md)) and the frozen author-review DDC repair study ([Paper 018](../pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md)).

---

## 2. Three-Stratum Architecture (`C_10`, `OP-18`, 5-Tier Kernel, Prompt & Workflow Operads)

Operadic typing separates three distinct strata rather than collapsing all labels into one untyped string set (detailed in [`01_architecture_and_three_stratum_spec.md`](../../../../experiments/anomalon/moscow/operads/01_architecture_and_three_stratum_spec.md)):

| Stratum | Canonical Owner | Closed Sort / Alphabet | Core Mechanism |
|---|---|---|---|
| **Stratum 1 — Skill Ports & Lifecycle** | `omega_operad_canon`, `engine_types::ddc_op` | Closed $\mathcal{C}_{10}$ (`Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`), `8` settled `SUBCOLOUR_SCHEMAS` (`OP-18`), `8`-letter `DdcOp` (`E, R, C, I, Λ, D, M, T`), `4` `SwarmWing`s, `5`-axis `LifecycleFacets` (`TermsFacet`) | `OP-01`, `OP-18`, `OBS-04` (`"CP"` -> `"CM"`), `TermsFacet` (`Unheld`/`Held`/`Retired`) |
| **Stratum 2 — 5-Tier Algebra, Kernel & Quotient** | `engine_operad_theory`, `omega_operads`, `omega_obstruction_transfer` | `5` colour families + `15` `declared_extensions` (`operad_colours.v1.json`) | `PlanarColoredOperad`, `kernel/{canonical,terms,reindex,capability,cells}`, `OperadColour::try_admit` (`OBS-03`), structural `OperationKind::Identity`, `OperationalWorkflowQuotient` ($A \circ A = A$), `ImmuneScreenPort` (`OP-DEC-03`), exact `BigRational` `skill_garden` (`OP-DEC-06`) |
| **Stratum 3 — Prompt Spans & Workflow Families** | `symbol_host_runtime::{operad,operand}`, `pfp_operads` | `PromptColour` (`7` built-in + `Custom(AdmittedColour)`), `task_value_colour` | `OperadTree` / `NullTree` `CongruenceIdeal`, `AnnihilatorDecoy`, `SkillOperandV1` (`Promoted`-only, `<= 3` ops, `<= 400` tok/op, `<= 1200` total, `<= 1600` B/op; `OBS-05`), `48` workflow families (`45` hosted + `3` CLI; `OP-DEC-04`) |

---

## 3. Formal Core: Planar Composition, `OP-18` Subcolour Erasure, and `OP-19` Polarity

### 3.1 Operations, Structural Identity, and Planar Grafting (`OP-01`–`OP-08`)

An operation `OperadOp` binds ordered input colours `inputs : List Colour`, a single `output : Colour` in $\mathcal{C}_{10}$, a polarity, a 4-valued `ResidualEffect`, a `SwarmWing`, declared `Terms` (`holdsOn`), integer cost (`0..=2^63 - 1`), and an explicit Boolean flag `isIdentity : Bool` (`OP-01`, `OP-02`). Arity is derived (`inputs.length`), and identity recognition inspects `isIdentity` and well-formedness (`inputs = [output]`, constructive polarity, neutral residual, zero cost) rather than string prefixes (`id_*`), eliminating prefix spoofing.

Checked partial composition `graftAt t i u` (or `compose_at`) requires `0 <= i < |leaves t|` and `treeOutput u = (leaves t)[i]`, preserving `WellTyped`, `treeOutput`, and left-to-right `leaves` splicing (`OP-03`), while failing closed on out-of-bounds slots, arity mismatches, and colour mismatches (`OP-04`). Under structural identity normalization `normalize`, Lean establishes left and right unit laws (`OP-05`), sequential associativity $(t \circ_i u) \circ_{i+j} v = t \circ_i (u \circ_j v)$ (`OP-06`), and parallel interchange $(t \circ_i u) \circ_{k + |leaves(u)| - 1} v = (t \circ_k v) \circ_i u$ for $0 \le i < k < |leaves(t)|$ including nullary $u$ (`OP-07`). Concrete post-order evaluation in Python and Rust consumes ordered leaf values without duplicate-colour collapse, preserves 1-tuple payloads atomically, accumulates node costs/residuals once, catches executor exceptions (`EXECUTOR_FAILED`), and distinguishes nested trees by canonical SHA-256 digest (`OP-08`).

### 3.2 `OP-18` Subcolour Refinement, Erasure, and `TermsFacet`

`OP-18` extends $\mathcal{C}_{10}$ with the eight settled subcolours (`Audit.hype_hits`, `Audit.lint_diff`, `Audit.sfh_findings`, `Audit.shadow_violations`, `Audit.layout_findings`, `Audit.verdict`, `Code.purged`, `Ledger.source_hashes`) via `PortColour = base Colour | sub SubColour` and an erasure map `erasePort : PortColour -> Colour`. Because `eraseSub` collapses distinct subcolours of the same base colour (e.g., `Audit.hype_hits` and `Audit.verdict` both erase to `Audit` while `PortColour` distinguishes them), refinement checks compare exact `PortColour` (`OI5_REFINES` / `COLOUR_MISMATCH`) and reject base-only strings in `parse_subcolour` (`OI2_PORT`). `eraseTree` commutes with `WellTyped`, `graftAt`, sequential associativity, and parallel associativity—and the canonical consolidation in `OmegaEngine.Moscow.Operads.Subcolours` removes `Classical.choice` from the four `par_assoc` theorems so the entire kernel stays constructive inside `import Init`. The five-axis `LifecycleFacets` schema pairs `DeclarationFacet`, `SchemaBindingFacet`, `ExecutorBindingFacet`, `ValidationFacet`, and **`TermsFacet`** (`Unheld` | `Held` | `Retired`).

### 3.3 `OP-09` & `OP-19`: Polarized Triad, Four-Polarity Core, and `ImmuneScreenPort`

In `OP-09`, interrogative anti-ops ($\mathcal{O}^-$) inspect read-only views at `VERTEX`, `EDGE`, or `TREE` graft sites, preserve subjects (Prime Law 1), never erase prior findings (Prime Law 8), preflight target existence and slot bindings (`GUARD_SLOT_INVALID` with zero detector calls), fail closed on detector errors (`DETECTOR_FAILED` / `DETECTOR_UNAVAILABLE`), and preserve refusals under grafting for operation-local checks (`checkOp` / `screen_tree_ops` / `gate_tree_ops`), while explicitly documenting the whole-tree counterexample where a root-only predicate blocks `f(x)` yet clears `g(f(x))`.

`OP-19` completes the four-polarity core (`Polarity4 = constructive | interrogative | corrective | gate`) with projection to binary `(O^+, O^-)` polarity, detection–repair orthogonality (Prime Law 4), finding non-erasure across repair steps (Prime Law 8), and the narrow inbound `ImmuneScreenPort` (`AllowDiagnostic` / `Quarantine` / `TWO_SIGNAL_COLLAPSE`) decoupling `operads` from internal EIS crates (`OP-DEC-03`).

---

## 4. Exact Rational Contractivity, Treg Supervision, `OpResolver`, and Receipts

- **Capability Confinement (`OP-10`):** Operations belong to four orthogonal `SwarmWing`s (`Techne`, `Panepistimion`, `Ooutwire`, `Thanatos`). `AgentSlice` confinement closes under `graftAt` (`SLICE_VIOLATION` on escape, even through `id_c`).
- **Residual Contractivity & Somatic Decay (`OP-11`, `OP-12`):** Tree residuals add once per node (`treeDeltaPhi (t o_i u) = treeDeltaPhi t + treeDeltaPhi u`), non-positive steps ($\Delta\Phi \le 0$) close under grafting, `ResidualTracker` requires $\ge 3$ consecutive non-expansive runs to report `CONTRACTIVE_OBSERVED` (failing to `NON_CONTRACTIVE` on any $\Delta\Phi > 0$), and somatic decay $w' = w \cdot (d_{\mathrm{num}}/d_{\mathrm{den}})$ ($0 < d_{\mathrm{num}} \le d_{\mathrm{den}}$) is non-increasing in exact rationals (`3/4 * (1/2)^3 = 3/32`).
- **Treg Supervision (`OP-13a`, `OP-13b`):** Mandatory gates (`protected = true`) refuse downgrade (`PROTECTED_GATE`). Learned detectors downgrade from `BLOCKING_GATE` to `DIAGNOSTIC_ONLY` iff $N \ge 3$ and $5U > 2N$ (strict $> 2/5$, so $(2,5)$ stays `BLOCKING_GATE`). `CheckedFalsePositive` intake validation (`OP-13b`) checks `checker_id != target_operation`, exact 64-lowercase-hex SHA-256 digests, `(op, subject_sha256)` deduplication, and immutable per-op `learned_detector` status.
- **Deterministic `OpResolver`, Receipts & Parity (`OP-14`, `OP-15`, `OP-16`, `OP-17`):** `OpResolver` (`OP-15`) resolves `c -> c` via `identity_op(c)`, rejects duplicate `op_id`s, searches bounded (`max_ops`) well-typed planar trees matching ordered subsequences of `inputs`, and breaks ties by `(non_identity_op_count, canonical_sorted_json(tree))`. `DeliberationReceipt` and `TregReceipt` (`OP-14`) enforce `AuthorityEffect: "None"` (`AUTHORITY_VIOLATION` otherwise) and deterministic sorted compact ASCII JSON SHA-256 digests (`OP-16`, `parity_vectors.json`) across zero-float, zero-`sorry`, zero-custom-axiom Python, Rust, and Lean kernels (`OP-17`). `OP-20` and `OP-21` track canon drift checks, 4-wing slice manifests, host dispatch, DDC traces, and `48/48` workflow-family parity.

---

## 5. Woland Swarm Operads & Bounded DDC Repair (`SW-01`–`SW-02`, `WOL-OP-01`–`WOL-OP-05`)

The Woland swarm composes operads under a thin zero-math shell (`WOL-DEC-02`) and mediated LLM transport ([`02_woland_swarm_operads_wiring.md`](../../../../experiments/anomalon/moscow/operads/02_woland_swarm_operads_wiring.md)):

1. **Quotient Factorization & Coordinate-Sum Obstruction (`SW-01`, `SW-02`):** A readout factors through a report iff it is constant on report fibers (`quotient_factorization_iff`); `coordSum (0, 0) = coordSum (1, -1)` with `vectorZero (0, 0) != vectorZero (1, -1)` exhibits an explicit collision blocking naive coordinate decoders (`no_coordinate_sum_decoder`).
2. **Swarm Specialization Narrowing (`WOL-OP-01`):** `SwarmSpecialization` narrowing of `PortName` and `SwarmWing` sets closes under planar `graftAt`.
3. **Bounded `Promoted`-Only Operand Filter & Two-Signal Screen (`WOL-OP-02`):** `SkillOperandV1` permits only `OperandStatus::Promoted` within `<= 3` operands, `<= 400` tokens/op, `<= 1200` total tokens, and `<= 1600` bytes/op (`OBS-05` `select_operands_for_injection_checked`); `TwoSignalDangerGate` requires both signal channels and refuses single-signal lockdown (`TWO_SIGNAL_COLLAPSE`).
4. **Adjacent Idempotent Workflow Quotient (`WOL-OP-03`):** `OperationalWorkflowQuotient` reduces adjacent identical idempotent stages ($A \circ A = A$) while preserving port matching (`PORT_MISMATCH`) and noncommuting order ($A \circ B \neq B \circ A$).
5. **Hereditary Rejection `GateIdeal` & `ExplicitInputAction` (`WOL-OP-04`):** `GateIdeal` closes rejected execution occurrences two-sidedly under `graftAt` while keeping `identityTree` outside non-trivial ideals; `ExplicitInputAction` pairs planar trees with checked finite bijections `0..arity` obeying nested $i + j$ and disjoint $k + \mathrm{arity}(g) - 1$ equivariance without claiming full symmetric quotient equivalence (`OP-22`).
6. **Three-State `BudgetLedger`, `DemandStep` & Bounded DDC Repair (`WOL-OP-05`):** `DemandStep` tracks `s - d + b` and refuses `addXrx` with `AuthorityEffect.none`; `BudgetLedger` separates `PreflightRefused` (`0` spend), `DispatchedInFlight`/`OutcomeUnknown` (held), and `Settled`; bounded C/R/E/I/M/T code repair ([Paper 018](../pfp/018_pfp_operadic_composition_and_bounded_ddc_repair/paper.md)) runs supplier-provided patches through `TypedWolandOperad` (`woland.hella.sanitize.v1`, `woland.begemot.propose.v1`, `woland.koroviev.audit.v1`, `woland.margarita.verify-duality.v1`) and `RunNativeStagedPfpUseCase` (`StageFrame0..11`) without claiming theorem status or general LLM improvement.

---

## 6. Mandatory Negative Controls & Permanent `NONCLAIM`s (`OP-22`–`OP-24`)

Six retained negative controls bound every interpretation of this architecture ([`03_cross_repo_parity_and_decisions.md`](../../../../experiments/anomalon/moscow/operads/03_cross_repo_parity_and_decisions.md)): `WF52` (`0/24` error-free live runs + `NATIVE_BINARY_CHANGED`), `WF53` (`0` offline delivery delta over `direct_with_public_checks`), `GUEST_SHOWCASE_V1RC` (`0` holdout delta), `R2`–`R4` (`-0.001` in-prompt vs `+0.268` host enforcement), `14.30x COPP-v2-COMPACT` (`pilot_008` zero-output `passed=true`; `LEXICAL_COMPRESSION_NOT_VERIFICATION`), and `omega_sandbox IsolationUnavailable` on World B POSIX/Windows.

Three permanent `NONCLAIM`s remain outside all formal and runtime claims:
- **`OP-22` (Symmetric Equivariance):** General $\Sigma_n$ permutation equivariance across arbitrary `o_i` grafts is not claimed by the planar core (`ExplicitInputAction` models explicit input routing bijections only).
- **`OP-23` (External Executor / Empirical LLM Safety):** Structural tree laws and finite fixture checks do not establish behavioral equivalence of external tools or empirical safety/accuracy of real LLMs.
- **`OP-24` (Zero Authority & Root DAG Firewall):** Every operad artifact enforces `AuthorityEffect: "None"` and `authorized_by: None`. Passing checks never promote nodes into root `dag/derivation_dag.json`, `fm/lean/`, or `code/rust/Cargo.toml` without explicit human authorization.

---

## 7. Claim Hygiene Summary

1. **What this paper supports:** Unified specification and 1:1 claim-to-witness mapping for the closed $\mathcal{C}_{10}$ + `OP-18` + `OP-19` planar polarized operad kernel, the three-stratum Rust/Python/Lean architecture, and the Woland swarm operad obligations on declared `Terms`.
2. **What it does not support:** Arbitrary symmetric operad equivariance (`OP-22`), empirical LLM performance or safety gains (`OP-23`), runtime execution of unbuilt target crates/modules prior to M3–M7 replay, or automated promotion authority (`OP-24`).
3. **Narrowest defensible claim:** Under the declared `Terms` (`holds_on`), the consolidated operad architecture separates typed planar composition, subcolour refinement, immune/Treg gating, and mediated Woland swarm execution under `AuthorityEffect: None`, with baseline proofs and parity vectors verified in `experiments/pfp/operads/` and `experiments/woland_swarm/` and full consolidation targets mapped 1:1 in [`paper_claim_ledger.md`](paper_claim_ledger.md).
4. **Next test needed:** Execute sequential verification across M2–M7 (`lake build OmegaEngineMoscowOperads`, `cargo test --offline -p omega_moscow_operads`, `validate_operad_dag.py`, Python/Paper 008 tests, and `anomalon` cross-host parity).
