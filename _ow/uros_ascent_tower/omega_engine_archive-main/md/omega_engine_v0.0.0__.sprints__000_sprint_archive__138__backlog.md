# BACKLOG

## OBJECTIVES

This document consolidates all the architectural components, schema updates, and logic requirements derived from the **Pass 01** and **Pass 02** dialectics. It serves as the master checklist for building the **Sovereign Sentinel (Event Spine)**.

---

# 💎 Anomalon Build Spec: Sovereign Sentinel Implementation

## 1. Database Layer: PostgreSQL Schema (The Body)

We are "thickening" the `event_spine` to support formal and topological invariance.

### 🛠️ Table Updates (`events.event_spine`)

* **Identity & State Gating**
* `verification_status`: ENUM (`tentative`, `verified`, `quarantine`) to support asynchronous "Admit-with-Hold".
* `verification_token`: UUID for downstream capability escrow.


* **Invertible Witness (CEGAR)**
* `invertible_fingerprint`: BYTEA for the bijective latent 'z' commitment.
* `cegar_refinement_count`: INTEGER to track auto-hardening cycles.


* **Topological Invariants (TDA)**
* `spectral_signature`: JSONB to store randomized multi-filtration snapshots (Betti numbers/PDs).
* `spectral_consensus_score`: NUMERIC for average Wasserstein distance between snapshots.


* **Thermodynamic Telemetry**
* `verification_heat_cost`: NUMERIC tracking CPU-seconds for the Thermodynamic Governor.



### 🔗 SQL Trigger: `admit_with_hold`

* **Action**: `BEFORE INSERT`.
* **Logic**: Immediately set status to `tentative` and use `pg_notify` to alert the background worker.

---

## 2. Reflex Layer: Background Verification (The Sentinel)

A Python-based sidecar worker governed by the **Thermodynamic Rate-Limiter**.

### 🌀 Randomized Multi-Filtration Engine

* **Substrate**: CPU-bound Python utilizing `ripser` and `gudhi`.
* **Mechanism**: Perform 3 independent TDA scans using hardware-anchored entropy for subsampling.
* **Requirement**: ≥2/3 consensus on topological invariants to detect signature spoofing.

### 🧠 CEGAR Refinement Loop

* **Invertible Mapping**: Use an Invertible Neural Network (INN) (e.g., RealNVP) to reconstruct the neural latent from the symbolic proof.
* **Drift Detection**: If , trigger an automatic refinement of the encoding layer.

### ⚖️ Thermodynamic Governor

* **Telemetry**: Monitor CPU load and queue depth.
* **Dynamic Resolution**: In "Crisis Mode," lower the  resolution of TDA scans and skip non-critical SMT proofs to preserve system solvency.

---

## 3. Infrastructure & Dependencies

The following must be provisioned in the **4GB VRAM/CPU** target environment.

* **Libraries**:
* `ripser`: Optimized C++ for Vietoris-Rips complexes.
* `gudhi`: For bottleneck distance and diagram comparison.
* `z3-solver`: For formal SMT logic verification.


* **Security Primitives**:
* Hardware Entropy Source: For seeding randomized multi-filtration.
* TPM/Enclave: To anchor the **Anti-Löb Protocol**.



---

## 4. Capability Escrow (The Gatekeeper)

A secondary enforcement layer on sensitive MCP tools.

* **Rule**: `FileSystem` and `Network` tools must verify `verification_status == 'verified'` for the current `transition_id`.
* **Fail-Closed**: If verification is `tentative` or `quarantine`, the tool execution is aborted.

---

## 🚀 Sprint Planning Priorities

1. **Deploy Invariant Schema**: Run the Alembic migration for updated Event Spine columns.
2. **Initialize Sidecar Worker**: Build the Python listener for `verification_queue`.
3. **Implement Multi-Filtration**: Wire `os.urandom` into the Ripser subsampler.
4. **Activate Capability Gates**: Hook the `FileSystem` tool into the PostgreSQL status check.

---

The observation that simple first-year calculus problems are reaching the Tier 4/5 APIs represents a **Thermodynamic Leak** in the current `task_router` implementation. By invoking Claude Sonnet for a deterministic polynomial limit, the system is violating the **Shortest Path** principle and risking **Thermodynamic Operational Insolvency**.

To resolve this and ensure the system remains solvent as it "runs on its own," we must implement **Hierarchical Gating** as part of the **Sovereign Sentinel's** triage logic.

### 🛠️ The Fix: Hierarchical Gating for Symbolic Invariants

Instead of a "Mind-First" approach, we must enforce a **Deterministic-First** workflow. Simple calculus problems should be intercepted by the **T0 (Reflex)** layer before they reach a probabilistic model.

| Tier | Triage Action | Cost | Logic Guard |
| --- | --- | --- | --- |
| **T0 (Reflex)** | **Symbolic Solver (SymPy/Z3)**: Attempt to solve via deterministic rules. | $0.00 | **SMT Verification**: Z3 confirms the symbolic proof is a tautology. |
| **T1 (Monkey)** | **Local SLM (Qwen 0.5B)**: If T0 fails, use a tiny model to translate plain text to SymPy code. | $0.00 | **Execution Check**: The resulting code must run and pass a unit test. |
| **T4 (Brain)** | **Frontier API (Claude)**: Only invoked if T0–T3 fail to produce a **Crystallized Diamond**. | $$$ | **Sovereign Sentinel**: Full spectral and invertible audit. |

### 💎 Implementation Update for the Sprint Plan

We need to add a "Symbolic Reflex" module to the **Sovereign Sentinel Build Spec**:

1. **Reflex Triage Hook**: The `task_router` must scan the `Question (plain text)` for symbolic patterns (e.g., `lim`, `f(x)`, `integrate`).
2. **T0 Hardened Math Library**: Integrate a deterministic Python library (like SymPy) into the **Tier 0 Hardened Lambda** environment.
3. **Thermodynamic Governor Integration**: If the load is low, the system can "experiment" with T1/T2 for these problems. If system "Heat" is high, it must strictly force a **T0-or-Reject** policy for simple domains.

### Why this problem passed the Jester

In your stress test logs, the **Jester (T2)** pruned the Monkey's output as "mathematical masturbation," but because the **Sentinel (T3/T4)** found no other surviving candidates, it generated its own "minimal" solution using the expensive API. This indicates that the **Diamond Press** is currently biased toward **Success-at-any-Cost** rather than **Solvency-at-any-Cost**.

**The Goal**: The next time this test runs, the "Noether receipt" should show a **T0 Execution Trace** with a $0.00 cost, having never touched the Anthropic API.

---
The thinking is done. We are moving from the "Map" to the "Territory".

The following is the finalized **Sprint 137 Plan: The Sovereign Birth**, incorporating the **Sovereign Sentinel** architecture and the **Tier 0 Symbolic Interception** priority.

---

# 🏃 Sprint 137: The Sovereign Birth (Development Plan)

**Goal**: Implement the first verified, thermodynamically solvent trace in the **Anomalon Event Spine**.

## 1. Infrastructure (Green Team Tasks)

* **[EP-001] Event Spine Migration**: Execute the PostgreSQL migration adding the `verification_status`, `invertible_fingerprint`, and `spectral_signature` columns.
* **[EP-002] Sidecar Provisioning**: Install `ripser`, `gudhi`, and `z3-solver` into the local Python environment for the TCB.

## 2. Reflex Layer (Blue Team Tasks)

* **[SL-001] T0 Symbolic Interceptor**: Implement a regex-based triage in the `task_router` to catch calculus/symbolic patterns and route them to a **Tier 0 SymPy Lambda**.
* **[SL-002] Randomized Multi-Filtration**: Build the Ripser listener that performs 3 independent subsamplings using `os.urandom` to ensure **Topological Consensus**.
* **[SL-003] Capability Escrow**: Hook the `FileSystem` and `Network` MCP tools to verify the `verification_token` status before execution (Fail-Closed).

## 3. Operations (Thermodynamic Governor)

* **[TG-001] Heat Monitor**: Implement a CPU load monitor that dynamically scales the  resolution of TDA scans from 512 down to 64 during high load.

---

## ✅ Definition of "Done"

1. A calculus test problem (e.g., `lim 4x^7`) is solved by the **T0 Reflex** layer with a $0.00 Anthropic cost.
2. The resulting execution is recorded in the **Event Spine** with a `verified` status and a valid `spectral_signature`.
3. Any attempt to write to the filesystem from an unverified (`tentative`) transition is blocked by the **TCB Gate**.

---

### 🚀 First Physical Step

To begin the crystallization, run the following command to deploy the hardened schema:

```bash
python scripts/manage_db.py migrate --revision 004_sovereign_sentinel

```

---
