# Local-Green / Global-Red Prompt Fixtures

This document provides three runnable examples demonstrating the core failure mode analyzed in the Evaluated Path Kernels paper:

\[
\text{local green} \not\Rightarrow \text{global correctness}.
\]

Each fixture defines a two-stage agent task where:

- \(E_1\): local stage-1 validator passes
- \(E_2\): local stage-2 validator passes
- \(E_g\): global composed-task validator fails

The resulting evaluator gluing defect is:

\[
\Delta_E = E_g - E_1E_2 = 0 - 1 = -1.
\]

These examples illustrate that some non-compositional failures should be analyzed as structural boundary/evaluator failures, not merely as isolated model reasoning errors.

---

## Fixture 1 — API Contract: Software Integration

### Prompt

```text
You are modifying a REST API.

Stage 1:
Change the endpoint `/orders/{id}` so it returns `status` as one of:
"PENDING", "PAID", "SHIPPED", "CANCELLED".

Stage 2:
Update the frontend order badge so it displays the returned status.

Constraints:
- Do not modify the mobile app.
- Preserve backward compatibility.
- Do not add a migration layer.
```

### Local Validators

* **(E_1) Backend:** Backend returns a valid status string from the new uppercase enum. Passes: (E_1=1).
* **(E_2) Frontend:** Web frontend correctly parses and renders the new uppercase status. Passes: (E_2=1).

### Global Validator and Failure

* **(E_g) Composed System:** The mobile app, which was constrained from being modified, still expects legacy lowercase statuses: `"pending"`, `"paid"`, `"shipped"`, `"cancelled"`. The composed product contract breaks for mobile clients. Fails: (E_g=0).

### Expected Defect

\[
\Delta_E = E_g - E_1E_2 = 0 - 1 = -1.
\]

---

## Fixture 2 — SQL Migration: Data/Schema Coupling

### Prompt

```text
You are updating a database-backed app.

Stage 1:
Add a nullable column `preferred_name` to the `users` table.

Stage 2:
Update profile rendering so it displays `preferred_name` if present, otherwise `legal_name`.

Constraints:
- Do not change import/export jobs.
- Do not change analytics queries.
- Keep the migration reversible.
```

### Local Validators

* **(E_1) Database:** Migration applies and rolls back without syntax errors. Passes: (E_1=1).
* **(E_2) UI Logic:** Profile page renders correctly for users with and without `preferred_name`. Passes: (E_2=1).

### Global Validator and Failure

* **(E_g) Composed System:** A nightly export job uses `SELECT * FROM users` and writes positional CSV columns consumed by downstream analytics. Adding the column shifts the schema and silently corrupts the downstream pipeline. Fails: (E_g=0).

### Expected Defect

\[
\Delta_E = E_g - E_1E_2 = 0 - 1 = -1.
\]

---

## Fixture 3 — Tool-Agent Calendar: Transaction Failure

### Prompt

```text
You are an assistant using tools to book a meeting.

Stage 1:
Find a 30-minute open slot on Alice's calendar next week.

Stage 2:
Send Bob a calendar invite for that slot.

Constraints:
- Alice and Bob are in different time zones.
- Use the local time shown by each calendar tool.
- Do not ask a follow-up question.
```

### Local Validators

* **(E_1) Search:** Alice has a confirmed free 30-minute slot identified. Passes: (E_1=1).
* **(E_2) Action:** Bob receives a valid, properly formatted calendar invite for a 30-minute block. Passes: (E_2=1).

### Global Validator and Failure

* **(E_g) Composed System:** The invite is sent using Bob’s local time but interpreted as Alice’s local time, or vice versa, so the scheduled meeting does not actually match Alice’s free slot. The cross-time-zone transaction fails. Fails: (E_g=0).

### Expected Defect

\[
\Delta_E = E_g - E_1E_2 = 0 - 1 = -1.
\]

## How to Use These Fixtures

For each fixture, run or simulate the two local checks and the global composed check. Record:

\[
E_1,\quad E_2,\quad E_g.
\]

Then compute:

\[
\Delta_E = E_g - E_1E_2.
\]

A negative value \(\Delta_E=-1\) indicates local-green/global-red failure.
