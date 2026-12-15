# Sprint 153 Plan — Diamond Hardening Crystallization (SAGA-005 Phase 4)

**Date:** 2026-02-13
**SAGA:** SAGA-005 (Diamond Hardening), Phase 4
**Source:** SAGA_005_WITNESS_v1.0.md (Triple-Lens Analysis)

## Sprint Objective

Complete SAGA-005 Phase 4 deliverables: automated regression detection, self-repair loop, CI enforcement, state mesh dashboard, and kernel-wide Goo -> Mature hardening.

## Stories

### P0: Harden witness.py — Goo -> Mature (5 pts)

- Add WitnessError hierarchy (WitnessError, ChainIntegrityError, DuplicatePendingError)
- Add WitnessNode.__post_init__ validation
- Add MerkleDAG.verify_node_hashes() deep integrity check
- Add MerkleDAG.total_fuel property
- Expand test suite from 14 to 58 tests
- Include test_homotopy_perturbation_witness (5 chaos invariants)

### P1: Implement AutonomousRegressionDetector (5 pts)

- Three detection channels: hash divergence, omega downgrade, zombie accumulation
- EngineHealthSnapshot and RegressionEvent types
- Compose channels via Heyting meet

### P2: Implement LiftLoopDetector (3 pts)

- Fixed-point detection via SHA3 outcome hashes
- MAX_IDENTICAL_ATTEMPTS threshold
- Escalation paths: quarantine, manual_review, retry

### P3: Wire FullKernelScanner into CI (5 pts)

- Add sovereign and sovereign-full modes to local_ci.py
- Dynamic import via importlib.util (Python 3.14 compatible)
- Changed-files scan (blocking) + full scan (informational)

### P4: Implement StateMesh dashboard (5 pts)

- FileHealthState with composite_score (min of all latch scores)
- MeshReport with End (weakest link) and Coend (best achievable)
- compute_mesh() with bottleneck identification
- 28 tests including homotopy perturbation

### P5: Harden remaining Goo files (3 pts)

- Upgrade 17 core kernel files from status: Goo to status: Mature
- Tier 0-4 coverage (kleisli_router through codegen)

### P6: TransitionZone for false positive prevention (5 pts)

- TransitionZone dataclass (Heyting Algebra Omega -> INDETERMINATE)
- TransitionRegistry with O(1) lookup and TTL auto-expiry
- 26 tests including homotopy perturbation

### P7: Unified Inversion Latch (5 pts)

- End composition over 4-latch category (Jester, Monkey, Cartographer, Header)
- TransitionZone integration (suspended scores forced to 1.0)
- 21 tests including homotopy perturbation

## Acceptance Criteria

All stories must pass Jester (zero mock), Monkey (homotopy perturbation test), and Cartographer (source:test parity) latches.

**Note:** Reconstructed from git evidence during retrospective.
