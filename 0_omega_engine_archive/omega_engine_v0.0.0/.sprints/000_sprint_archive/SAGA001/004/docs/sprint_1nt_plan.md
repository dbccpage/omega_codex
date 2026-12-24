# Sprint Plan: 1NT (The Economic Governor)

**Sprint ID:** 1NT
**Theme:** The Tokenomics of Compute
**Goal:** Implement a strict "Economic Governor" that manages compute resources as a currency, preventing infinite loops and resource exhaustion via a closed-loop budget system.
**Status:** Planned

---

## 1. The Squad (Woland Protocol)

* **🟢 GREEN TEAM (The Builder):** Implement `ComputeWallet` and `CostModel`.
  * **Focus:** Budget assignment, Ledger tracking, Bankruptcy enforcement.
* **🔴 RED TEAM (The Adversary):** The "Inflation Attack".
  * **Focus:** Double Spend exploits, Hidden Cost leaks (GC, OS jitter).
* **🔵 BLUE TEAM (The Synthesizer):** Resource Conservation Laws.
  * **Focus:** Atomic Deductions, System Tax implementation.

---

## 2. The Backlog (User Stories)

### Story 1NT-01: The Compute Wallet (Green)

**As a** System,
**I want** to assign a `max_compute_credits` budget to every request,
**So that** no single operation can monopolize the host.

* **Acceptance Criteria:**
  * [ ] `ComputeWallet` class implemented.
  * [ ] `CostModel` defined (CPU instruction = X credits, RAM alloc = Y credits).
  * [ ] `Bankruptcy` exception interrupts execution immediately when credits == 0.

### Story 1NT-02: The Ledger (Green)

**As a** Kernel,
**I want** to deduct credits for every Kleisli Arrow execution,
**So that** usage is tracked strictly against the budget.

* **Acceptance Criteria:**
  * [ ] Middleware/Decorator detects Arrow execution.
  * [ ] Deducts calculated cost from the active Wallet.
  * [ ] Logs transaction to a specialized `Ledger` log.

### Story 1NT-03: Attack Vector C - The Inflation Attack (Red)

**As a** Malicious Agent,
**I want** to reuse spent credits or trigger untracked overhead,
**So that** I can run longer than my budget allows.

* **Acceptance Criteria:**
  * [ ] Test case `test_double_spend` implemented.
  * [ ] Test case `test_hidden_cost_trigger` (e.g., forcing massive GC).
  * [ ] Attacks must fail against the Blue Team defenses.

### Story 1NT-04: System Tax (Blue)

**As a** Governor,
**I want** to apply a flat "Tax" on every operation,
**So that** hidden costs (OS jitter, GC) are accounted for conservatively.

* **Acceptance Criteria:**
  * [ ] `SystemTax` constant defined and applied.
  * [ ] `AtomicDeduction` ensures cost is paid *before* execution.
  * [ ] Metrics confirm "Hidden Cost" attacks trigger Bankruptcy faster.

---

## 3. Risks & Mitigations

* **Risk:** Cost model is too aggressive, killing valid long-running sagas.
  * *Mitigation:* Implement "Credit Grants" for approved heavy-duty tasks (governed by Council).
* **Risk:** "System Tax" creates friction for micro-tasks.
  * *Mitigation:* Tune tax rate based on historical overhead data (Evolutionary calibration).

---

## 4. Definition of Done

1. `ComputeWallet` is active and enforcing limits.
2. Red Team "Inflation Attacks" are thwarted.
3. Unit tests confirm accurate deduction and bankruptcy triggering.
