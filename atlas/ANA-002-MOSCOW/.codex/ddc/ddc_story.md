# The Discrete Deformation Calculus (DDC) — One Consolidated Story

**Artifact ID:** `ddc.story.v0`  
**Owner:** `ddc` (`atlas/ANA-002-MOSCOW/.codex/ddc/`)  
**AuthorityEffect:** `None` (replay evidence, bounded trace specification, and consolidated reference only; no authorization is conferred).  
**Primary Sources:** [`atlas/ANA-008-DDC/code/ddc/alphabet.py`](../../../ANA-008-DDC/code/ddc/alphabet.py), [`levels/`](../../../ANA-008-DDC/paper.md), [`images/`](../../../ANA-008-DDC/images/ddc_01_e_exact_repair.svg), and [`docs/`](../../../ANA-008-DDC/docs/appendices.md).  
**Atlas Coordinates (`eadc.yaml`):** `EA:000.000.000` | `paper_key: finite_obstruction_calculus/021_discrete_deformation_calculus` | `source_id: SRC-FOC-021` | legacy IDs: `oe_010_dda_trace_calculus`, `OE-010`.

---

## Prologue — What DDC Is (and Is Not)

Conventional software status words say only *pass*, *fail*, or *unknown*. The **Discrete Deformation Calculus (DDC)** asks a sharper question about a finite computation on a declared obstruction: *which operational step actually happened?*

> **DDC is a typed calculus of what a computation did to an obstruction.**

DDC does **not** establish that physical reality is discrete, does **not** derive quantum mechanics or continuum physics, and does **not** mint authority. Every step receipt carries `AuthorityEffect: None`. A DDC tape is replay evidence on a declared finite carrier with a declared detector.

---

## Act I — The Stage: The Finite Cochain Window

When a cochain regime is declared, work takes place on a finite 2-stage cochain complex:

$$
C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2, \qquad d_1 \circ d_0 = 0.
$$

- **$C^0$ (vertices):** gauge potentials and local repair parameters.
- **$C^1$ (edges):** edge defects, claim gaps, and residual evaluations.
- **$C^2$ (faces):** cycle, plaquette, and loop closure defects.

For a defect $x \in C^1$ with positive rational weights $w \in \mathbb{Q}_{>0}^E$, two primary diagnostics classify the state:

$$
\Phi_1(x) := \min_{\varphi \in C^0} \sum_{e \in E} w_e \lvert x_e - (d_0 \varphi)_e \rvert, \qquad
\Gamma_2(x) := \lVert d_1 x \rVert_1 = \sum_{f \in F} \lvert (d_1 x)_f \rvert.
$$

1. **`ExactRepair`:** $\Phi_1(x) = 0, \Gamma_2(x) = 0$ ($x \in \operatorname{im} d_0$).
2. **`ClosedResidual` (Stabilized Survivor):** $\Phi_1(x) > 0, \Gamma_2(x) = 0$ (a nontrivial 1-cocycle).
3. **`ActiveClosureFailure` (Open Obstruction):** $\Gamma_2(x) > 0$ (**witness dominance:** positive curl dominates classification).

Over $\mathbb{Q}$, the 1-cochain space splits orthogonally via the **discrete Hodge decomposition** (`OE010-01`, `DDC-TAPE-10`):

$$
C^1 = \operatorname{im} d_0 \oplus \operatorname{im} d_1^\top \oplus \mathcal{H}^1, \qquad \mathcal{H}^1 := \ker d_1 \cap \ker d_0^\top.
$$

Writing $x = x_E + x_C + x_H$, $\Gamma_2(x) > 0 \iff x_C \neq 0$, and $\Phi_1(x) = 0 \iff x_C = 0 \land x_H = 0$. On finite graphs, $\Phi_1$ is computed exactly over $\mathbb{Q}$ via spanning-forest **strong duality** (`DDC-TAPE-11`): a zero-divergence dual flow $y$ ($d_0^\top y = 0$, $|y_e| \le w_e$) maximizes $\langle y, x \rangle = \Phi_1(x)$.

Every state keeps **four axes strictly separate**:

$$
\textbf{DiagnosticClass} \neq \textbf{RoutingTerminal} \neq \textbf{ExtensionStatus} \neq \textbf{AuthorityStatus}.
$$

---

## Act II — The Cast: Eight Letters in Spine Order (`alphabet.py`)

The canonical alphabet ([`ddc_alphabet_v0.json`](ddc_alphabet_v0.json), Rust owner `omega_types::ddc_op::DdcOp`) has exactly eight letters in spine order: **`E, R, C, I, Λ, D, M, T`**. Strict parsing (`from_letter`, `canonical_letter_strict`) performs no trimming or case-folding and refuses `'L'`, `'P'`, `'CP'`, `'e'`, and `''` with `UnknownLetter`. Only `parse_legacy` maps `'L' → 'Λ'`.

### 1. `E` — Exact Repair ([`ddc_01_e_exact_repair.json`](ddc_01_e_exact_repair.json))

![Level 01: Exact Repair](../../../ANA-008-DDC/images/ddc_01_e_exact_repair.svg)

Acts solely on exact 1-cochains ($\Phi_1 = 0, \Gamma_2 = 0$), integrating a potential $\varphi \in C^0$ (unique up to one constant per component, `DDC-E-01`) across a spanning forest and discharging $x \mapsto x - d_0 \varphi = 0$ on an unchanged carrier (`Law 7`). Refuses non-exact pre-states (`ExactRepairFromNonExactClass`), leftover defects (`ExactRepairLeftDefect`), carrier edits (`FixedCarrierOpChangedCarrier`), and blind detectors (`BlindDetector`).

### 2. `R` — Residual Projection ([`ddc_02_r_residual_projection.json`](ddc_02_r_residual_projection.json))

![Level 02: Residual Projection](../../../ANA-008-DDC/images/ddc_02_r_residual_projection.svg)

When a defect cannot be eliminated, `R` projects it into canonical cycle coordinates ($b_1 = |E| - |V| + c$) while strictly preserving $\Phi_1$, $\Gamma_2$, diagnostic class, and carrier. Refuses any move that shifts mass (`ResidualProjectionChangedMass`) or closure (`ResidualProjectionChangedClosure`). Secondary metric $\Xi$ may break ties **only** under strict primary equality of $\Phi_1$ and $\Gamma_2$.

### 3. `C` — Context Exposure ([`ddc_03_c_context_exposure.json`](ddc_03_c_context_exposure.json))

![Level 03: Context Exposure](../../../ANA-008-DDC/images/ddc_03_c_context_exposure.svg)

Partitions the edge set into internal, boundary, and external sets ($E = E_W \sqcup \partial_E W \sqcup E_{\mathrm{ext}}$) read-only on the ambient cochain. Must change the carrier (`CarrierUnchangedUnderRestructure`) and **never** lower $\Phi_1$ or $\Gamma_2$ (`Law 8`, anti-scope-laundering: `ContextExposureLoweredObstruction`). Unlicensed in the v1 agent workflow (`OracleNeeded`).

### 4. `I` — Integration ([`ddc_04_i_integration.json`](ddc_04_i_integration.json))

![Level 04: Integration](../../../ANA-008-DDC/images/ddc_04_i_integration.svg)

Appends an RFC 8785 canonical JSON receipt to the append-only SHA-256 hash chain $h_{t+1} = \mathrm{SHA256}(t : h_t : \alpha : \mathrm{json}(r_t))$ without mutating the cochain state (`InertOpMutatedState`). Requires an explicit receipt witness (`Law 5`, `MissingReceipt`).

### 5. `Λ` — Structural Lift ([`ddc_05_lambda_lift.json`](ddc_05_lambda_lift.json))

![Level 05: Structural Lift](../../../ANA-008-DDC/images/ddc_05_lambda_structural_lift.svg)

Embeds state into an expanded carrier via zero-padding inclusion $\iota : \mathbb{Q}^n \hookrightarrow \mathbb{Q}^{n+k}$ with invariant $\ell^1$ norm ($\|\Lambda(v)\|_1 = \|v\|_1$). Strictly requires a changed carrier, an explicit `lift_licence` (`UnlicensedLift`), **and** a `Law 4` trigger (`ClosedResidual` or inadequate detector; otherwise `LiftWithoutTrigger`). Zero-padding cannot exactify a non-exact residual (`DDC-TAPE-09`). Aliases: `\Lambda`, `Lambda`, `Meta` (legacy `L`). Unlicensed in the v1 agent workflow (`OracleNeeded`).

### 6. `D` — Scale Descent ([`ddc_06_d_descent.json`](ddc_06_d_descent.json))

![Level 06: Scale Descent](../../../ANA-008-DDC/images/ddc_06_d_descent.svg)

Projects fine state onto a coarser carrier ($\pi : \mathbb{Q}^{n+k} \twoheadrightarrow \mathbb{Q}^n$, idempotent: $\pi \circ \pi = \pi$) and books the dropped tail $\Delta_{\mathrm{tail}}(x) = x - \iota(\pi(x))$ with loss scalar $L(x) = \|\Delta_{\mathrm{tail}}(x)\|_1 \ge 0$ (`Law 6`). Dropping coordinates without a booked ledger is rejected (`MissingLossLedger`). Unlicensed in the v1 agent workflow (`OracleNeeded`).

### 7. `M` — Typed Refusal ([`ddc_07_m_refusal.json`](ddc_07_m_refusal.json))

![Level 07: Typed Refusal](../../../ANA-008-DDC/images/ddc_07_m_typed_refusal.svg)

First-class refusal co-equal with deformation. Leaves cochain state unchanged (`Ddc.M_preserves_state`), names a closed `RefusalReason` code (`MissingRefusalReason`), and moves control from `Open` to `Refused`. Intake refusals never enter the trace. Once refused, only `{C, Λ, T}` may follow (`Law 3`, `RefusalAbsorbing`).

### 8. `T` — Terminalization ([`ddc_08_t_terminalize.json`](ddc_08_t_terminalize.json))

![Level 08: Terminalization](../../../ANA-008-DDC/images/ddc_08_t_terminalization.svg)

Immutable absorption sink (`Law 2`, `Ddc.terminal_absorbing`). Seals `Exact` and `ClosedSurvivor` ($\Gamma_2 = 0$) states with an adequate detector; **never** seals an `Open` residual ($\Gamma_2 > 0$, `TerminalizedOpenResidual`). Evaluates the 9-way conjunct `CanContinue_n` (`DDC-T-06`). Unconditionally emits `AuthorityEffect: None` (`Ddc.authority_effect_none`).

---

## Act III — The Plot: Runtime Laws, Tape Automaton, and `C·R·E·D·I·T`

A tape runs from control state $\{\text{Open}, \text{Refused}, \text{Terminalized}\}$ and stops deterministically at the first unlawful step. Its eight runtime laws enforce:

1. **Trace Typing (`OE010-03`):** every step obeys its letter law; lawful tapes compose as morphisms of a category (`Ddc.run_append`, `Ddc.lawful_append`, `Ddc.lawful_nil`).
2. **Terminal Absorption (`OE010-10`):** nothing follows `T`.
3. **Refusal Absorption (`DDC-TAPE-01`):** only `{C, Λ, T}` follow `M`.
4. **Lift Trigger Law:** `Λ` needs both a licence and a trigger.
5. **Integration Requires Receipt:** `I` needs an explicit receipt witness.
6. **Descent Requires Loss Ledger:** `D` needs a booked loss ledger.
7. **Exact Repair Discharges:** `E` starts exact, stays on the same carrier, and zeroes the defect.
8. **Context Exposure Is Not Repair:** `C` changes the carrier and never lowers $\Phi_1$ or $\Gamma_2$.

Two global consequences tie the plot together:
- **No Free Decrease (`OE010-17`):** if a lawful step lowers $\Phi_1$ or $\Gamma_2$, its letter is strictly `D` or `Λ`.
- **Open Obstructions Need Priced Moves (`DDC-TAPE-04`):** from $\Gamma_2 > 0$, any tape without `D` or `Λ` keeps $\Gamma_2 > 0$ and never seals.
- **Paper Refines Historical Engine (`DDC-TAPE-03`):** every paper-lawful step strictly refines the deposited comparison specs (`Ddc.paper_refines_engine`).
- **The `C·R·E·D·I·T` Theorems (`DDC-TAPE-05..08`):** lawful iff all six steps obey their letter laws; must start exact; must carry a loss ledger at `D`; realizable on finite complexes.
- **Maurer–Cartan Deformation (`OE010-05`):** perturbing $d_0 \mapsto d_0 + \mu_0$, $d_1 \mapsto d_1 + \mu_1$ preserves $d_1 \circ d_0 = 0$ iff $d_1 \mu_0 + \mu_1 d_0 + \mu_1 \mu_0 = 0$.

---

## Act IV — Five Minimal Verification Scenes (The Demos)

1. **Boundary Cancellation (Two Triangles):** $C \to R \to E \to T$ yields `CheckPassed` ($\Phi_1 = 0, \Gamma_2 = 0$). Adding curl ($\Gamma_2 = 1$) rejects `E` and forces $C \to R \to M$.
2. **Local Green, Global Red (Filled Triangle):** edge flow $1$ on all three edges gives $\Gamma_2 = 3, \Phi_1 = 3$; lawful path is $C \to R \to M$ (`REFUSED_NON_ZERO_CURL`). Appending `T` is rejected.
3. **Stabilized Survivor (Hollow Square):** unit defect on a 4-cycle ($\Phi_1 = 1, \Gamma_2 = 0$); $C \to R \to T$ seals lawfully as `ResidualTerminal`. A licensed lift $C \to R \to \Lambda \to T$ keeps $\Phi_1 = 1$; unlicensed lifts are rejected.
4. **Detector Collapse (Blind Detector):** constant-zero detector forces $C \to M$ (`REFUSED_DETECTOR_INADEQUATE`); sealing $C \to M \to T$ is rejected until a licensed detector lift restores measurement.
5. **Descent with Loss (Path Coarsening):** 4-edge path $(1, 2, 3/2, 1/4)$ coarsened to 2 edges yields $D \to I \to T$ with booked loss $L(x) = 7/4$; omitting the ledger forces $M \to T$.

---

## Act V — Contracts, Wire Format, and Cross-Domain Boundaries (`docs/`)

- **`discrete_deformation_algebra.contract.yaml` (v1.13.0):** pins the Rust exact algebraic shadow (`bounded_i64_checked`, `authority_effect: fact_only`, `customer_claim_allowed: false`, Lean obligations `L-DDA-1..45`), explicitly forbidding dynamic geometry, un-witnessed `Λ` steps, $\Xi$ overriding $\Phi_1/\Gamma_2$, and authority minting.
- **Wire & outcome contracts:** `ddc_tape_state_wire`, `ddc_tape_step_wire`, `ddc_tape_witness_wire`, `ddc_verify_tape_outcome_v1`, `contracts_dda_packets_v1_0_0`, and `packet_dda_step_v2_0_0` define canonical step/witness serialization.
- **`omega_dda_agent_workflow_packet.md` (v1):** restricts watched agent proposals on fixed finite $\mathbb{F}_2$ carriers to **`E, R, I, M, T`**. Moves `C`, `D`, and `Λ` route to `OracleNeeded` because v1 does not machine-check their preservation/non-destruction/terminalizer witnesses. `PromotionReady` still awaits human `PromotionRecorded`.
- **`paper000c_claim_packet_evidence.md`:** records the shared boundary `PAPER000C-CLAIM-PACKET-AUTHORITY-BOUNDARY` across Rust, Lean, Python, contract, and paper: representation-layer marks carry no authority unless they descend to primitive difference, structure, or typed refusal.

---

## Act VI — Appendices & Open Horizon

From [`docs/appendices.md`](../../../ANA-008-DDC/docs/appendices.md) and [`levels/02`](../../../ANA-008-DDC/paper.md) Part IV (all marked candidate/positioning/open — **not** core theorems):

- **ZX-to-cochain candidate adapter (`DDC-OPEN-03`):** affine colour-relative $d_0$ requires proving/refusing $d_1 \circ d_0 = 0$ and finding an exact $\mathbb{Q}$-shadow of real phases.
- **Observer gauges & dual witnesses (`DDC-OPEN-04`):** coordinate $\ell^1$ vs. rotation-invariant $\ell^2$ on a hollow 6-cycle (ratio $\sqrt{2}$ for $(1,1)$, $1$ for $(1,0)$); Fenchel–Rockafellar dual formalization remains open.
- **Worked trajectories (`OE010-06..08`):** trajectory recording, projection-context congruence (Birkmann et al., arXiv:2204.06248), and Newton–Leibniz as `C·R·E·I·T` over $[0,10]$ ($\mathbb{Q}$ exact left sum $45$, defect $5$, exact $F(10)-F(0)=50$).
- **Spectral sequences, skills & operads (`OE010-11..15`):** self-maintenance `C·R·Λ·I·T`, skill objects as surviving residual classes, meta-skills across carrier families, page-by-page spectral sequences, and coloured operads of skills with loss-ledger accumulation.
- **Trace equivalence & normal forms (`DDC-OPEN-01..02`):** open; no universal normal form or equivalence is assumed.

---

## Act VII — Recorded Nomenclature Drift (`levels/03` vs. `alphabet.py`)

[`levels/03_ddc_simplicial_semantics_and_rust_delegation.md`](../../../ANA-008-DDC/paper.md) uses an **alternate simplicial/homotopy rune reading** that differs from the canonical `DdcOp` enum in `alphabet.py` and `levels/level_01..08`:

| Letter | Canonical `DdcOp` (`alphabet.py`, `level_01..08`) | Alternate Reading (`levels/03`) |
| :---: | :--- | :--- |
| `E` | `ExactRepair` | Extension |
| `R` | `ResidualProjection` | Refinement |
| `C` | `ContextExposure` | Contraction |
| `I` | `Integration` | Inclusion |
| `Λ` | `Lift` | Gauge Shift |
| `D` | `Descent` | Differential |
| `M` | `Refusal` | Multiplication |
| `T` | `Terminalize` | Transport |

These two vocabularies are **kept explicitly distinct** in every letter JSON file (`variant` vs. `alternate_simplicial_reading`) so they are never silently conflated.

---

## Claim & Scope Envelope

- **Supports:** Consolidates `atlas/ANA-008-DDC/code/ddc/alphabet.py`, all 12 files in `levels/`, all 8 SVG diagrams in `images/`, and the core specifications in `docs/` into one linked story plus 8 letter records and an alphabet index (`AuthorityEffect: None`).
- **Does not support:** Independent re-execution of Lean 4, Rust (`omega_wdp/src/ddc`), or Python test suites; promotion of any open appendix proposal into a theorem; or resolution of the `levels/03` vs. `DdcOp` naming drift.
- **Narrowest defensible claim:** Source-grounded consolidation document (`canonical_v0`) whose relative links to `ANA-008-DDC` sources/SVGs and internal `.codex/ddc/` records resolve on disk.
- **Next test needed:** Replay the pinned `paper000c` / `ddc` verification commands (`lake build`, targeted `cargo test`, and `pytest` on `code/tests`) when the target toolchains and workspace manifests are available, and reconcile `levels/03` terminology with `omega_types::ddc_op::DdcOp`.
