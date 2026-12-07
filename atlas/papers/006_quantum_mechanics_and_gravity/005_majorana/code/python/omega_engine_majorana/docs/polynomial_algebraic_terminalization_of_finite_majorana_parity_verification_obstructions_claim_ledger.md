---
title: polynomial_algebraic_terminalization_of_finite_majorana_parity_verification_obstructions_claim_ledger
file_name: polynomial_algebraic_terminalization_of_finite_majorana_parity_verification_obstructions_claim_ledger.md
file_location: omega_engine_majorana/docs/
status: PUBLISHED_PREPRINT
logic_system: General Theory of Layered Authority (GTLA) & GF(2) Cochain Calculus
substrate: Markdown
version: v2.0.0
authority_effect: None
---

# Claim Ledger — Polynomial Algebraic Terminalization of Finite Majorana-Parity Verification Obstructions

**Companion Paper:** [`polynomial_algebraic_terminalization_of_finite_majorana_parity_verification_obstructions.md`](file:///c:/Users/a343o/source/repos/anomalon/omega_engine_majorana/docs/polynomial_algebraic_terminalization_of_finite_majorana_parity_verification_obstructions.md)  
**Date:** 2026-07-29  
**Version:** v2.0.0  
**AuthorityEffect:** `None`  

---

## 1. Primary Claim Matrix

| Claim ID | Monograph Section | Claim Statement | Claim Classification | Proof / Witness Artifact | Status |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **CLM-MJ-001** | Section 6, Theorem 1 | Omega terminalizes finite parity verification in $O(n^3)$ polynomial time | `PROSE_PROOF` | Theorem 1 Proof & Gaussian elimination | **VERIFIED** |
| **CLM-MJ-002** | Section 5, Eq. (5.2) | Terminal trichotomy partitions $C^1$ into disjoint Exact, ClosedResidual, and OpenObstruction sets | `THEOREM_DEFINITION` | Disjoint outcome case analysis | **VERIFIED** |
| **CLM-MJ-003** | Section 9, Benchmark | `omega_engine_majorana` Python engine passes 30 unit tests in 0.126s | `CODE_DEMO_PYTHON` | `omega_engine_majorana/tests` test suite | **VERIFIED** |
| **CLM-MJ-004** | Section 8, Example | 3D cochain complex over $\mathbb F_2$ exhibits exact, closed residual, and open obstruction states | `WORKED_EXAMPLE` | Section 8 matrix calculation trace | **VERIFIED** |
| **CLM-MJ-005** | Section 6.1 | Lean 4 proof obligations formulated for nilpotency, trichotomy, and poly-time bounds | `LEAN4_PROOF` | `omega_engine/lean4/research_programs/majorana_parity/` | **OBLIGATION_OPEN** |
| **CLM-MJ-006** | Section 1, Eq. (1.1) | Non-claims boundary strictly separates device physics from finite algebraic verification | `THEOREM_DEFINITION` | Section 1.2 Non-claims boundary box | **VERIFIED** |

---

## 2. 7-Class Claim Classification Summary

- **`LEAN4_PROOF`:** 1 open obligation (`CLM-MJ-005`).
- **`PROSE_PROOF`:** 1 verified proof (`CLM-MJ-001`).
- **`CODE_DEMO_PYTHON`:** 1 verified implementation (`CLM-MJ-003`).
- **`WORKED_EXAMPLE`:** 1 worked numerical trace (`CLM-MJ-004`).
- **`THEOREM_DEFINITION`:** 2 definitions (`CLM-MJ-002`, `CLM-MJ-006`).
