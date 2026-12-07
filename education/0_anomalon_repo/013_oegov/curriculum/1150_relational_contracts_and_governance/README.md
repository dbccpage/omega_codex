# Curriculum: Relational Contracts and Governance

**AuthorityEffect:** None.  
**Track:** `115_relational_contracts_and_governance`  

---

## 1. Syllabus Overview

The curriculum covers four foundational concepts enforcing mathematical precision, type safety, and database integrity:

```
[ Lesson 01: Strict Boolean Type Guards ]
      │
      ▼
[ Lesson 02: Exact Rational Transition Arithmetic ]
      │
      ▼
[ Lesson 03: Null-Totality SQL Fences ]
      │
      ▼
[ Lesson 04: Extended Normal Form (XNF) Four Pillars ]
```

---

## 2. Lessons Directory

| Lesson | Title | Core Invariant | Target Concepts |
|---|---|---|---|
| **01** | [Strict Boolean Type Guards](concepts/lesson_01_strict_boolean_type_guards.md) | `type(val) is bool` | Rejection of 0/1 coercion, ValueObject equality |
| **02** | [Exact Rational Transition Arithmetic](concepts/lesson_02_exact_rational_transition_arithmetic.md) | State in $\mathbb{Q}$ | Stepwise GCD fold, vanishing gates (`residual == 0`) |
| **03** | [Null-Totality SQL Fences](concepts/lesson_03_null_totality_sql_fences.md) | 3-valued logic fence | `NOT NULL` schemas, `IS DISTINCT FROM` comparisons |
| **04** | [Extended Normal Form Four Pillars](concepts/lesson_04_extended_normal_form_four_pillars.md) | Four-pillar contract | Anomaly exclusion, lossless reconstruction, local checkability |

---

## 3. Claim Hygiene Summary

All lessons maintain `AuthorityEffect: None` and ground claims in declared schema and algebraic assumptions.
