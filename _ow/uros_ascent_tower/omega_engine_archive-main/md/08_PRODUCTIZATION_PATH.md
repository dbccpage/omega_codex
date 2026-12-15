# Omega First-Principles Review: Productization Path

## Verdict

The best immediate product is not "self-improving AI" or "physics solver." It is an obstruction-audit tool for papers, business plans, technical proposals, and claim packets.

Strong wedge:

> Paste text -> structured claim/obstruction audit -> scoped terminal statuses -> repair plan -> rerun.

This is credible because the repo already has EPK diagnostics, sweep terminalization, prompt packet hashing, business-plan analyzer code, and strong authority fences.

## 1. What Can Be Built Immediately?

1. Paper Sweeper
2. Business Plan Sweeper
3. Paste Text -> Obstruction Audit
4. Claim Status Table generator
5. Educational examples showing exact repair, survivor, open obstruction, refusal

Best starting code:

- `omega_business_plan_analyzer` (`lib.rs:1-15`)
- `omega_prompt_packets` (`core.rs:1-8`, `52-80`)
- `omega_sweep_kernel` (`terminalize.rs:78-236`)
- `omega_epk` (`ledger.rs:38-88`)

## 2. What Should Be Manual First?

- Claim extraction.
- Evidence citation review.
- Terminal status selection for ambiguous claims.
- Repair recommendation approval.
- Website copy.

Reason: the repo lacks a universal claim parser and self-improving loop.

## 3. What Can Be Automated Later?

- Claim sentence extraction.
- Citation span detection.
- Known obstruction class matching.
- Report formatting.
- Deterministic terminalizer runs.
- Ledger retrieval.
- Regression fixtures.

## 4. What Claims Can Safely Be Made On The Website?

Defensible:

- "Finds unsupported claims, missing evidence, and unresolved obligations."
- "Separates diagnostics from authority."
- "Produces scoped obstruction ledgers."
- "Helps revise papers, plans, and technical claims."
- "Uses finite, replayable checks where available."

## 5. What Claims Should Not Be Made?

Do not say:

- "Solves physics."
- "Derives quantum mechanics."
- "Solves AI reliability."
- "Autonomously proves your theory."
- "Self-improves into a general problem solver."
- "Q-continuum engine."
- "Certificate means truth."

## 6. What Sample Reports Should Be Produced?

1. One paper audit with 20 claims and terminal statuses.
2. One business-plan audit with missing owners/evidence/deadlines.
3. One code proposal audit with proof obligations.
4. One Q-box frontier audit showing `do_not_publish_as_claim`.
5. One adversarial fake-certificate audit showing refusal.

## 7. What Is The Smallest Useful Demo?

Input:

- a one-page business plan or research abstract.

Output:

- claim table;
- evidence table;
- obstruction ledger;
- top repairs;
- "safe public claims" box;
- "do not claim" box;
- manifest with hash, command, and authority ceiling.

## 8. What Would Make This Credible To Employers?

- Clear UI around claims/evidence/status.
- Deterministic reports.
- Tests.
- Before/after examples.
- Strong nonclaim discipline.
- Links to actual Rust and Lean artifacts.

## 9. What Would Make This Credible To Researchers?

- Exact citations.
- Claim ledger with statuses.
- Reproducible commands.
- `#print axioms` for theorem claims.
- Distinction between theorem, conjecture, implementation, analogy, and product claim.
- Negative examples and falsifiers.

## 10. What Would Make This Credible To Customers?

- Fast useful report on their document.
- Plain language defects.
- Concrete repair checklist.
- No grandiose claims.
- Exportable Markdown/JSON/PDF.
- Privacy-safe hashing and no raw text retained unless opted in.

## Minimal Product Architecture

```text
Text input
-> prompt packet id
-> claim extraction
-> evidence span extraction
-> obstruction classifier
-> terminal status assignment
-> repair suggestions
-> report manifest
-> rerun after edits
```

## Landing Page Copy That Avoids Grandiosity

Headline:

> Obstruction audits for papers, plans, and technical claims.

Subcopy:

> Paste a draft. Get a structured ledger of unsupported claims, missing witnesses, unresolved obligations, and concrete repairs. The report separates diagnostics from proof and marks what is supported, underdefined, speculative, or refused.

CTA:

> Run an audit

Safe feature labels:

- Claim inventory
- Evidence map
- Obstruction ledger
- Scope fences
- Repair plan
- Replay manifest

Do-not-use labels:

- Truth engine
- Physics solver
- AGI verifier
- Q-continuum authority

## Product Terminal Status

`TERMINAL_CONDITIONAL`: product wedge is viable now if claims are narrowed to obstruction auditing and report generation.
