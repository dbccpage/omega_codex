# 23. Relational Contracts and Governance: Syllabus & Index

**AuthorityEffect:** None.  
**Domain Location:** [`omega_engine_education/documentation/013_oegov/`](.)  
**Governing Rule:** [`.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md`](https://github.com/dbccpage/anomalon/blob/911abc92053ac42f639c68cc75e489e8070a87d1/.agents/rules/math/rl_relational_contract_and_exact_math_discipline.md)  

---

## 1. System Topology & Architectural Scope

Relational contracts and governance mechanisms enforce rigorous mathematical boundaries across SQLite stores, state machines, and normal form evaluations.

```
          [ Relational Contract Specification ]
                            │
     ┌──────────────────────┼──────────────────────┐
     ▼                      ▼                      ▼
[ Strict Booleans ]   [ Exact Rationals ]   [ Null-Totality ]
- assert type is bool  - GCD stepwise fold    - NOT NULL fences
- ValueObject __eq__   - Canonical "p/q"      - IS DISTINCT FROM
- Array hash/eq        - Exact 0 vanishing    - Zero unhandled NULL
                            │
                            ▼
              [ Extended Normal Form (XNF) ]
              - Pillar I:   Anomaly Exclusion
              - Pillar II:  Lossless Reconstruction
              - Pillar III: Dependency Preservation
              - Pillar IV:  Syntactic Decision Procedure
```

---

## 2. Progressive Curriculum Overview

| Module | Topic | Core Specification | Mathematical Invariants |
|---|---|---|---|
| **RC-01** | Boolean Type Invariance | Strict type guards on boolean flags | `assert type(val) is bool`, reject 0/1 coercion |
| **RC-02** | Exact Rational Transition | State transitions in $\mathbb{Q}$ | Coprime fractions `"p/q"`, zero float leakage |
| **RC-03** | Null-Totality Fences | SQL schemas & column constraints | 3-valued logic fence, `IS DISTINCT FROM` |
| **RC-04** | Extended Normal Form (XNF) | Four-pillar contract architecture | Lossless quotient projection, anomaly exclusion |

---

## 3. Curriculum Documents & Conceptual Lessons

- [`curriculum/1150_relational_contracts_and_governance/README.md`](curriculum/1150_relational_contracts_and_governance/README.md): Master curriculum syllabus.
- [`curriculum/1150_relational_contracts_and_governance/concepts/lesson_01_strict_boolean_type_guards.md`](curriculum/1150_relational_contracts_and_governance/concepts/lesson_01_strict_boolean_type_guards.md): Enforcing identity-level boolean assertions.
- [`curriculum/1150_relational_contracts_and_governance/concepts/lesson_02_exact_rational_transition_arithmetic.md`](curriculum/1150_relational_contracts_and_governance/concepts/lesson_02_exact_rational_transition_arithmetic.md): Exact rational state transitions in discrete Hamiltonian and state networks.
- [`curriculum/1150_relational_contracts_and_governance/concepts/lesson_03_null_totality_sql_fences.md`](curriculum/1150_relational_contracts_and_governance/concepts/lesson_03_null_totality_sql_fences.md): Preventing SQL three-valued logic errors and masking bugs.
- [`curriculum/1150_relational_contracts_and_governance/concepts/lesson_04_extended_normal_form_four_pillars.md`](curriculum/1150_relational_contracts_and_governance/concepts/lesson_04_extended_normal_form_four_pillars.md): The Four Pillars quadrilateral requirement for normal forms.

---

## 4. Clean Architecture Crosswalk

- **Domain Model:** Defined in relational schemas under `omega_engine_governance/anomalon_councils/.canon/`.
- **Infrastructure:** SQLite WAL with append-only verification journals and `IS DISTINCT FROM` queries.
- **Verification:** Unit test suites in `omega_engine_education/tests/normal_forms/test_relational_confluence_and_4nf_mvd.py`.

---

## 5. Claim Hygiene Summary

1. **What it supports:** Supports the formal four-pillar contract model, exact rational arithmetic, and null-totality database fences.
2. **What it does not support:** Does not claim continuous real analysis or infinite state normalization.
3. **Narrowest defensible claim:** Strict boolean checks, exact rational transitions in $\mathbb{Q}$, and null-totality SQL fences eliminate common float drift and three-valued logic anomalies in discrete state systems.
4. **Next test needed:** Authoring lessons 01–04 in `curriculum/`.
