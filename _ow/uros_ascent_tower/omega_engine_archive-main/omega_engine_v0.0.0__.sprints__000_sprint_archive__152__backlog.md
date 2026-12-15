# Sprint 152 — Backlog

**Source:** SAGA-005 Phase 3 (Diamond Hardening)  
**SAGA:** [SAGA_005.md](../SAGAS/SAGA_005.md)

---

## Phase 3: Hardened Testing (Sprint 152)

**Deliverables:**

- HardenedTensorMock test double (replaces unittest.mock for Tier 0-5)
- Homotopy Perturbation Tests for all SovereignEngine implementations
- 80% branch coverage on all files (Cartographer's Latch enforced in CI)
- Chaos Invariant report: per-engine perturbation stability scores

**Key Metric:** All 3 test latches pass in CI.

---

## Dependencies

| Dependency | From | Status |
|-----------|------|--------|
| Phase 2 (Sprint 151) | RULE 002 + RULE 003 compliance, CI running sovereign_inversion | Required |
| Jester / Monkey / Cartographer latches | Sprint 150 | COMPLETE |

---

## Success Criteria (Sprint 152 exit)

1. HardenedTensorMock available and used for Tier 0-5 tests.
2. Homotopy Perturbation Tests implemented for all SovereignEngine implementations.
3. 80% branch coverage enforced in CI (Cartographer's Latch).
4. Chaos Invariant report produced with per-engine perturbation stability scores.
5. All three test latches (Jester, Monkey, Cartographer) pass in CI.
