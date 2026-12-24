# Sprint 139 Plan

**Goal:** Implement the Binary-Rigid Invariant Engine foundation: strict canonicalization, atomic commit with parent fsync, Profunctor gate primitive, and Witness objects so the Diamond Press is bit-perfect and composable.

**Type:** Feature (Categorical Diamond Press – Tier 0)
**Capacity:** 18 points
**Branch:** sprint-139 (create from main before execution)

---

## Context

- **Source:** `.anomalon/sprints/139/backlog.md` (Binary-Rigid Invariant Engine, Categorical Diamond Press).
- **Current state:** Event Spine uses string/serialization hashing; Diamond Press uses zlib-based density; no profunctor composition or Witness discipline.
- **Target state:** MsgPack + SHA-3 identity; StrictFloatCanonicalizer; AtomicCommitter with parent-dir fsync; ProfunctorGate with dimap; Witness[T] so only verified artifacts can be committed.

---

## Architecture Decisions

| Decision | Choice | Rationale |
|----------|--------|-----------|
| Identity hashing | MsgPack + SHA-3 (Keccak) | Bit-perfect, no type-shadowing; backlog specifies. |
| Float canonicalization | StrictFloatCanonicalizer (NaN → canonical bytes, -0.0 → +0.0) | Cross-platform deterministic hashes. |
| Commit durability | fsync parent directory after rename | Backlog; ext4/XFS semantics. |
| Validation composition | ProfunctorGate with dimap(lmap, rmap) | Backlog; lawful composition for gates. |
| Commit gate | Only Witness[T] accepted by AtomicCommitter | Refusal semantics; empty proof → VerificationError. |

---

## Stories

### [STORY-139-001] StrictFloatCanonicalizer for BinaryCartographer

**As a** platform engineer  
**I want** a StrictFloatCanonicalizer that normalizes NaN and signed zero before MsgPack serialization  
**So that** BinaryCartographer produces identical hashes across platforms and float representations.

#### Acceptance Criteria

- [ ] Module (e.g. `backend/engine_lib/strict_float_canonicalizer.py` or anomalon_kernel) with class `StrictFloatCanonicalizer` and method `pack(state_data: dict) -> bytes`.
- [ ] All NaN values normalized to a single canonical bit pattern; -0.0 normalized to +0.0.
- [ ] Recursive handling of dict/list/tuple; other types passed through.
- [ ] MsgPack used with `use_bin_type=True`, `sort_keys=True` for deterministic output.
- [ ] No raw SQL; no print(); structlog if logging needed.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_strict_float_canonicalizer.py`
- [ ] Coverage target: 90%+ for canonicalizer module
- [ ] **Assertion quality criteria:**
  - [ ] Two dicts that differ only by NaN variant or -0.0 vs +0.0 produce identical hash after canonicalize + hash.
  - [ ] Nested structures and mixed types covered; no tautological assertions.

#### Technical Notes

- Backlog specifies CANONICAL_NAN_BYTES (e.g. 0x7ff8000000000000) and recursion over dict/list.
- Dependencies: msgpack; hashlib (sha3_256) for tests.

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-139-002] AtomicCommitter with parent-dir fsync

**As a** platform engineer  
**I want** AtomicCommitter to fsync the parent directory after os.rename  
**So that** directory entry persistence is guaranteed on journaled filesystems (ext4/XFS).

#### Acceptance Criteria

- [ ] AtomicCommitter writes to a temp file in target dir, fsyncs file, renames to final path, then fsyncs **parent directory** (e.g. `os.sync()` or open parent and fsync).
- [ ] Fallback for immutability: chattr +i when available, else chmod 0444.
- [ ] No print(); use injected logger or structlog.
- [ ] Config/paths from env or injected settings; no hardcoded credentials.

#### Test Requirements

- [ ] Test type: unit (mock fsync/rename) + optional integration on temp dir
- [ ] Test file: `tests/test_atomic_committer.py`
- [ ] **Assertion quality criteria:**
  - [ ] Sequence of calls (write, fsync file, rename, fsync parent) verified via mocks or spy.
  - [ ] Cleanup on failure (temp file removed or left for inspection per design).

#### Technical Notes

- Backlog: [AC-001], [AC-001.1]. Parent fsync is the critical addition.

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-139-003] ProfunctorGate primitive with dimap

**As a** platform engineer  
**I want** a ProfunctorGate primitive that supports dimap(lmap, rmap) and composes with other gates  
**So that** validation gates (e.g. AST density) can be pre/post-processed and composed lawfully.

#### Acceptance Criteria

- [ ] Class `ProfunctorGate` (or equivalent) with `run(artifact)`, `dimap(lmap, rmap)`, and optionally `lmap`/`rmap` only.
- [ ] dimap(id, id) is identity; dimap(l2∘l1, r2∘r1) equals chained dimap (law tests or doc).
- [ ] Typed where possible (TypeVar for artifact and score); no bare Any in public API.
- [ ] Location: backend or anomalon_kernel under a validation/gate namespace.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_profunctor_gate.py`
- [ ] **Assertion quality criteria:**
  - [ ] Law: dimap(id, id)(g).run(x) == g.run(x) for sample gate and artifact.
  - [ ] Law: dimap(l2∘l1, r2∘r1)(g).run(c) equals dimap(l1,r1)(g).dimap(l2,r2).run(c) for sample data.
  - [ ] No tautological assertions.

#### Technical Notes

- Backlog: [PF-001]. Foundation for wrapping ASTDensityGate and others.

#### Estimate

- Points: 5
- Complexity: High

---

### [STORY-139-004] Witness object and AtomicCommitter refusal

**As a** platform engineer  
**I want** a Witness[T] type that carries value + proofs and is the only type AtomicCommitter accepts  
**So that** unverified artifacts cannot be committed (refusal semantics).

#### Acceptance Criteria

- [ ] Immutable Witness type (e.g. dataclass frozen or Pydantic): `value: T`, `proofs: Dict[str, str]` (name → hash/score).
- [ ] Method to add_proof (returns new Witness); verify() true iff proofs non-empty (or extended checks).
- [ ] AtomicCommitter.commit accepts only Witness (or documented union); raises VerificationError if proofs empty or invalid.
- [ ] Integration: one call path from gate pipeline to committer uses Witness; tests demonstrate refusal when proofs empty.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_witness.py` and/or extend `tests/test_atomic_committer.py`
- [ ] **Assertion quality criteria:**
  - [ ] Commit with empty Witness (or no proofs) raises VerificationError.
  - [ ] Commit with non-empty Witness succeeds in test harness.
  - [ ] add_proof returns new instance; immutability preserved.

#### Technical Notes

- Backlog: [WT-001]. Refinement type: only verified artifacts get committed.

#### Estimate

- Points: 3
- Complexity: Medium

---

### [STORY-139-005] Wire BinaryCartographer to StrictFloatCanonicalizer

**As a** platform engineer  
**I want** BinaryCartographer to use StrictFloatCanonicalizer before MsgPack hashing  
**So that** Event Spine / Diamond Press identity is bit-perfect and cross-platform.

#### Acceptance Criteria

- [ ] BinaryCartographer (or single entry point) accepts state dict, runs StrictFloatCanonicalizer.pack (or equivalent), then SHA-3 on the bytes.
- [ ] No duplicate canonicalization logic; single code path for “identity hash of state”.
- [ ] Existing call sites updated or adapter provided; no regression in existing tests.
- [ ] Document in code or docstring that identity is over canonical bytes.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_binary_cartographer.py` or existing engine test
- [ ] **Assertion quality criteria:**
  - [ ] Same logical state with different float representations yields same hash.
  - [ ] Minimum one test with NaN and one with -0.0.

#### Technical Notes

- Depends on STORY-139-001. May introduce BinaryCartographer if not present, or extend current hashing in event_spine/kernel.

#### Estimate

- Points: 2
- Complexity: Low

---

### [STORY-139-006] InvariantSemiring Score type (optional / stretch)

**As a** platform engineer  
**I want** an InvariantSemiring Score type with ⊕ (max) and ⊗ (min) so gate scores combine lawfully  
**So that** multi-gate composition has a defined algebra (backlog semiring).

#### Acceptance Criteria

- [ ] Score type (value in [0.0, 1.0]); zero() and one(); __add__ as max (⊕), __mul__ as min (⊗).
- [ ] Immutable; bounds enforced.
- [ ] Unit tests for idempotence of ⊕ and monotonicity of ⊗ (or doc reference to backlog laws).
- [ ] Optional: integrate with ProfunctorGate rmap so gates return Score.

#### Test Requirements

- [ ] Test type: unit
- [ ] Test file: `tests/test_invariant_semiring.py`
- [ ] **Assertion quality criteria:**
  - [ ] Score(0.5) + Score(0.8) == Score(0.8); Score(0.5) * Score(0.8) == Score(0.5).
  - [ ] Bounds: value clamped to [0, 1].

#### Estimate

- Points: 2
- Complexity: Low

---

## Dependencies

| Story | Depends on |
|-------|------------|
| STORY-139-005 | STORY-139-001 |
| STORY-139-004 | STORY-139-002 (committer accepts Witness) |
| STORY-139-006 | None (can run in parallel) |

---

## Scope alignment

- **In scope:** Tier 0 Binary-Rigid base (canonicalizer, committer, Profunctor, Witness, BinaryCartographer wire-up, optional Score).
- **Out of scope for 139:** Hoare-Merkle DAG ([HM-001]), Kleisli control flow ([KL-001]), Weighted AST Density gate implementation ([AG-002] as full gate), Policy DSL runtime, temporal monitors. These remain backlog for Sprint 140+.

---

## Notes

- Backlog recommends adding [PF-001] and [WT-001] to 139; both are included.
- Orphaned sprints 136, 137, 138 should be resolved (execute, cancel, or defer) per project policy.
