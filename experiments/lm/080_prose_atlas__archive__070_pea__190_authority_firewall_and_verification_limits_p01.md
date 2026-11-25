# prose bundle for atlas/archive/070_pea/190_authority_firewall_and_verification_limits

Part 1. Unique sources: 10.

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_change_log.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_change_log.md`
- sha256: `769f896fedac823efd4510911a9ad4546146f80f35aa04ba6e41b49bf93eeb16`
- words: 779

```markdown
# Change Log: The Authority Firewall and Verification Limits (Paper 030)

All notable changes to this research package are documented in this file.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

## 2026-10-09 — Finite calibration completeness checked

AVF-030-C11 remains the proved theorem. `lean4/Calibration.lean` verifies agreement on a hitting set of representatives if and only if the class-constant specification and detector agree on the carrier, and establishes that flipping one missed block is a class-constant counterexample. `code/proved_rows.py` calls `FinitePartitionCoverage` on the five-point, three-class residual. OBL-AVF-01 is discharged. OBL-AVF-02 and OBL-AVF-03 stay open. This is not a new Zenodo deposit.

## [2.2.0] - 2026-10-08

### Added
- **Finite Calibration Completeness Theorem (§2.4):** Formalized and proved the theorem stating that under declared class-constancy of ground-truth specification $A$ and detector $D$ on equivalence partition $X / \sim$, global agreement $D = A$ holds if and only if $D(r) = A(r)$ for all representatives $r \in R$.
- **Sharp Coverage Bound & Counterexample Generator:** Proved that partition coverage is sharp, and implemented `FinitePartitionCoverage.construct_omitted_class_counterexample` which deterministically constructs a class-constant counterexample detector whenever any partition class is omitted.
- **Sealed Authority Witness Defense (§4.2):** Sealed `AuthorityWitness` with private capability token `_SOVEREIGN_TOKEN`, preventing direct untrusted construction, empty witnesses, arbitrary mocks (`object()`), and uncertified payloads from bypassing verification gates.
- **Bundled Master Demo Runner (§7.4):** Implemented `run_master_demo_scenarios()` in `code/mod_verification_limits_core.py`, providing a pinned, self-contained runner for 7 distinct operational scenarios (C1, O1–O7) without relying on external or dead repository paths.
- **Unit Test Suite Expansion:** Expanded `code/tests/test_verification_limits.py` to 11 unit tests, adding `test_witness_forgery_defenses_and_object_bypass`, `test_finite_calibration_completeness_and_sharp_coverage_bound`, and `test_master_demo_seven_scenarios`.

### Changed
- **Capability Non-Constructibility Scoping (§3.1):** Clarified the mathematical distinction between set-theoretic constant functions and unprivileged programming capability boundaries, scoping non-constructibility to unprivileged execution contexts under object-capability security, citing Rust `HostPromotionCapabilityV1`.
- **Claim Register Reconciliation:** Updated `authority_firewall_and_verification_limits_claim_ledger.md` to v2.2.0, adding claims `AVF-030-C11`, `AVF-030-C12`, and `AVF-030-C13`, and updating open obligations.
- **Metadata and Package Alignment:** Bumped package version to 2.2.0 across `pyproject.toml`, `zenodo_metadata.json`, `README.md`, and `docs/descriptions.md`.

## [2.1.0] - 2026-10-08

### Changed
- **Detector Calibration vs. Adequacy:** Clarified mathematically that four calibration cases (positive, negative, collision, metamorphic) constitute a necessary Minimum Calibration Record to falsify collapsing detectors, but cannot establish detector adequacy over an unbounded claim class. Refactored `MinimumCalibrationRecord` in `code/mod_verification_limits_core.py` to execute actual calibration cases against detectors, catching collapsing detectors $T_{\text{collapse}}$ fail-closed.
- **Capability Non-Constructibility:** Replaced the unconstrained function non-existence formulation with an explicit object-capability security specification: within an untrusted runtime environment possessing only public runtime interfaces, untrusted code cannot instantiate or forge an `AuthorityCapability`. Implemented sealed private constructor tokens in `AuthorityCapability`.
- **Fabricated Witness Defense:** Remediated the authority gate exploit identified in peer review. In `StructuralVerificationGate.evaluate_result`, authority witnesses are cryptographically verified against registered sovereign verifiers and bound to the candidate's exact `result_id` and payload hash. Fabricated, unbound, or tampered witnesses fail-closed to `RefusalDefect`.
- **Exact Rational Arithmetic:** Implemented discrete obstruction residual calculations using `fractions.Fraction` coordinates and exact $\ell_1$ norm metrics in `DiscreteResidual`.
- **Licensing & Metadata Alignment:** Aligned `LICENSE-CODE` to standard MIT License matching `README.md` and `zenodo_metadata.json`. Updated `zenodo_metadata.json` notes and provisional DOI status.
- **Monograph Harmonization:** Replaced fragmented extraction headers and phantom demo references (`_demos/runtime/`) with a unified, publication-grade academic monograph bound directly to the in-deposit reference implementation and test suite.
- **Claim Ledger Reconciliation:** Replaced the unfinished extraction stub in `authority_firewall_and_verification_limits_claim_ledger.md` with a complete, typed, dated claim ledger (`AVF-030-C01` through `AVF-030-C10`).
- **Test Suite Expansion:** Expanded `code/tests/test_verification_limits.py` from 4 to 8 comprehensive unit tests covering exact rational arithmetic, calibration execution, fabricated witness rejection, unbound witness rejection, genuine sovereign witness admission, capability isolation, fluent halting, and 6-axis lattice independence.

## [2.0.1] - 2026-10-07

### Changed
- `verify_deposit.py` no longer requires a `*_claim_ledger.md` (aligned with the paper template); `scripts/regen_sha256sums.py` is the template version and shares the deposit walker and exclusion sets with `verify_deposit.py` and `tools/rebuild_release.py`; `tools/rebuild_release.py` registers `deposit_paths` in `sys.modules` before executing it.
- Import blocks sorted and unused imports removed (ruff F401/F841/I).

## [2.0.0] - 2026-10-07

### Added
- Standardized academic research package layout conforming to local local-first verification standards.
- Sovereign reference implementation `code/mod_verification_limits_core.py` modeling detector adequacy calibration suites (positive, negative, collision, metamorphic), capability non-constructibility, 6-axis evidence lattice, and halting vs structural authority in exact rational arithmetic.
- Unit test suite `code/tests/test_verification_limits.py` validating detector adequacy gating, capability isolation, and evidence lattice independence.
- Comprehensive 8-section Unicode documentation standard `docs/descriptions.md`.
- Formatted bibliography in `docs/references.md`.
- Automated manifest generator `scripts/regen_sha256sums.py`, release builder `tools/rebuild_release.py`, and fail-closed deposit verifier `verify_deposit.py`.

### Changed
- Promoted manuscript to publication-grade monograph `authority_firewall_and_verification_limits_monograph.md`.
- Purged internal omnibus references, mechanism inventories, and house acronyms.
- Enforced strict claim hygiene (`RULE[user_global]`).

## [1.0.0] - 2026-07-28

### Added
- Initial pre-print specification of red-team P0 interfaces, detector adequacy, and capability non-constructibility.

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_claim_ledger.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_claim_ledger.md`
- sha256: `c8086db32883c2edb8f8dd657dbb3862171f5aa82bcff5f7da0ee2ceebfb5a5e`
- words: 922

```markdown
# Claim Ledger: The Authority Firewall and Verification Limits (Paper 030)

**Paper Key:** `001_finite_obstruction_calculus/030_authority_firewall_and_verification_limits`  
**Paper:** `authority_firewall_and_verification_limits_monograph.md`  
**Series:** `001_finite_obstruction_calculus`  
**Date:** 2026-10-08  
**Version:** v2.2.0  
**Status:** RECONCILED_AND_TYPED  

---

## 1. Claim Discipline Summary

1. **What this package supports:**
   - Demonstrates in a finite discrete setting that a four-case calibration suite (positive, negative, collision, metamorphic) acts as a necessary minimum filter to falsify collapsing detectors ($T_{\mathrm{collapse}}$).
   - Demonstrates the Finite Calibration Completeness Theorem: under class-constancy of ground-truth specification $A$ and candidate detector $D$ on an equivalence partition $X / \sim$, global agreement $D = A$ holds if and only if $D(r) = A(r)$ for all representatives $r \in R$.
   - Demonstrates that representative coverage is sharp: omitting any equivalence class admits a class-constant counterexample detector that passes all tested representatives yet fails on the omitted class.
   - Demonstrates that under an object-capability security discipline, untrusted runtime results cannot construct or forge authority capabilities.
   - Shows that fabricated, empty, unbound, or tampered authority witnesses (including arbitrary mocks such as `object()`) are rejected fail-closed to `RefusalDefect`, preventing counterfeit authority certification.
   - Confirms that syntactic completion (fluent halt) routes to `FluentHaltNonAuthority` in the absence of a sovereign descent witness.
   - Validates that six verification axes remain strictly independent with zero cross-axis auto-greening.
   - Bundles a pinned, self-contained master demo runner covering 7 distinct operational scenarios (C1, O1–O7) with 100% deterministic assertion agreement.
   - Demonstrates exact rational arithmetic over discrete obstruction residuals with no floating-point rounding errors.

2. **What this package does not support:**
   - Does not establish detector adequacy across an arbitrary, infinite, or unconstrained prompt/claim class without a verified partition coverage certificate.
   - Does not prove capability non-constructibility against unconstrained set-theoretic constant functions in the absence of an object-capability protected programming model.
   - Does not claim physical realization, continuum mechanics, or general security against out-of-process memory corruption or hostile host kernels.
   - Does not claim that live LLM generative endpoints are governed by these gates without a host proxy integration.

3. **Narrowest defensible claim:**
   - Under declared class-constancy of $A$ and $D$ over a finite partition $X / \sim$, calibration suite $R$ verifies global agreement $D = A$ if and only if $R$ covers every partition class; and within an unprivileged programming context, the `StructuralVerificationGate` enforces fail-closed witness verification and capability encapsulation.

4. **Next test needed:**
   - The Finite Calibration Completeness Theorem is checked in `lean4/Calibration.lean` and by `FinitePartitionCoverage` in `code/proved_rows.py`.
   - Implement asymmetric public-key signature validation (e.g. Ed25519) alongside HMAC in sovereign descent verifier.

---

## 2. Reconciled Claim Register

| Claim ID | Type | Status | Statement | Binding |
|---|---|---|---|---|
| `AVF-030-C01` | `DEFINITION` | `BOUNDED_SPECIFICATION` | Epistemic Separation: $D(x) = \text{pass} \neq \text{Adequate}(D, \mathcal{C}, P) \neq \text{operational authority}$. | Monograph §1; `code/mod_verification_limits_core.py:TerminalVerdict` |
| `AVF-030-C02` | `MINIMUM_CALIBRATION` | `TESTED` | Calibration Requirement: A minimum calibration record requires positive, negative, collision, and metamorphic cases to reject collapsing detectors. | Monograph §2; `code/mod_verification_limits_core.py:MinimumCalibrationRecord`; `test_verification_limits.py:test_minimum_calibration_record_execution` |
| `AVF-030-C03` | `SCOPE_FENCE` | `BOUNDED_SPECIFICATION` | Calibration Inadequacy Boundary: Four calibration examples do not establish adequacy over an unbounded claim class; adequacy requires finite domain exhaustion, an explicit coverage theorem, or a declared bounded domain. | Monograph §2.3; `code/mod_verification_limits_core.py:MinimumCalibrationRecord` |
| `AVF-030-C04` | `IMPLEMENTATION_CONTRACT` | `TESTED` | Capability Non-Constructibility: Under object-capability security, untrusted runtime results cannot construct or forge an `AuthorityCapability`. | Monograph §3; `code/mod_verification_limits_core.py:AuthorityCapability`, `RuntimeResult.to_authority_capability`; `test_verification_limits.py:test_capability_firewall_non_constructibility` |
| `AVF-030-C05` | `IMPLEMENTATION_CONTRACT` | `TESTED` | Sovereign Descent Witnessing: Authority certification requires a cryptographically bound descent witness issued by an authorized sovereign descent verifier. | Monograph §4; `code/mod_verification_limits_core.py:SovereignDescentVerifier`, `AuthorityWitness`; `test_verification_limits.py:test_genuine_sovereign_descent_witness_admission` |
| `AVF-030-C06` | `FALSIFIABILITY` | `TESTED` | Fabricated Witness Rejection: Witnesses with unrecognized verifier IDs, invalid signatures, or mismatched result bindings fail-closed to `RefusalDefect`. | Monograph §4; `code/mod_verification_limits_core.py:StructuralVerificationGate.evaluate_result`; `test_verification_limits.py:test_fabricated_witness_rejection`, `test_unbound_and_tampered_witness_rejection` |
| `AVF-030-C07` | `NEGATIVE_RESULT` | `TESTED` | Collapsing Detector Vulnerability: Constant terminalizers $T_{\text{collapse}}(x) = \text{ExactRepair}$ fail negative and collision calibration checks. | Monograph §2.1; `test_verification_limits.py:test_minimum_calibration_record_execution` |
| `AVF-030-C08` | `DEFINITION` | `TESTED` | Six-Axis Evidence Lattice: Status across Mathematical, Mechanization, Implementation, Empirical, Security, and Authority axes is non-transitive. | Monograph §5; `code/mod_verification_limits_core.py:SixAxisEvidenceLattice`; `test_verification_limits.py:test_six_axis_evidence_lattice_independence` |
| `AVF-030-C09` | `DEFINITION` | `TESTED` | Fluent Halting Non-Authority: Syntactic completion without an authentic sovereign descent witness evaluates to `FluentHaltNonAuthority`. | Monograph §6; `code/mod_verification_limits_core.py:StructuralVerificationGate`; `test_verification_limits.py:test_fluent_halt_non_authority` |
| `AVF-030-C10` | `SCOPE_FENCE` | `TESTED` | Exact Rational Arithmetic: Discrete obstruction calculations and calibration norms are computed over exact rational coordinates (`fractions.Fraction`). | Monograph §7.1; `code/mod_verification_limits_core.py:DiscreteResidual`; `test_verification_limits.py:test_exact_rational_obstruction_properties` |
| `AVF-030-C11` | `THEOREM` | `PROVEN_AND_TESTED` | Finite Calibration Completeness: Under class-constancy of $A$ and $D$ on $X / \sim$, $D = A \iff \forall r \in R, D(r) = A(r)$, with a sharp counterexample construction for any omitted partition class. | Monograph §2.4; `lean4/Calibration.lean`; `code/mod_verification_limits_core.py:FinitePartitionCoverage`; `code/proved_rows.py`; `test_verification_limits.py:test_finite_calibration_completeness_and_sharp_coverage_bound` |
| `AVF-030-C12` | `IMPLEMENTATION_CONTRACT` | `TESTED` | Sealed Authority Witness Protection: Direct untrusted instantiation of `AuthorityWitness`, empty witnesses, and arbitrary object bypasses (`object()`) are rejected fail-closed to `RefusalDefect`. | Monograph §3.1, §4.2; `code/mod_verification_limits_core.py:AuthorityWitness`, `StructuralVerificationGate.evaluate_result`; `test_verification_limits.py:test_witness_forgery_defenses_and_object_bypass` |
| `AVF-030-C13` | `FIXTURE_SUITE` | `TESTED` | Master Demo Benchmark Parity: Pinned self-contained execution across 7 distinct operational scenarios (C1, O1–O7) verifying deterministic routing and failure-closed terminal states. | Monograph §7.4; `code/mod_verification_limits_core.py:run_master_demo_scenarios`; `test_verification_limits.py:test_master_demo_seven_scenarios` |

---

## 3. Open Obligations

| ID | Obligation | Type | Status |
|---|---|---|---|
| `OBL-AVF-01` | Machine-checked Lean 4 proof of Finite Calibration Completeness and the omitted-class counterexample | Lean 4 / Math | DISCHARGED in `lean4/Calibration.lean` |
| `OBL-AVF-02` | Implement asymmetric public-key signature validation (e.g. Ed25519) alongside HMAC in sovereign verifier | Implementation | OPEN |
| `OBL-AVF-03` | Bind Proposal Fidelity Protocol (PFP) prompt pilots to the `StructuralVerificationGate` | System Integration | OPEN |

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_monograph.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/authority_firewall_and_verification_limits_monograph.md`
- sha256: `1cdbddea79817d427e561cb6079d85266c400bbb04865b4f4cdd12bf9291c2f8`
- words: 2617

```markdown
# The Authority Firewall and Verification Limits: Structural Verification, Detector Adequacy, and Capability Non-Constructibility

**Monograph Series:** Monograph 030 (Finite Obstruction Calculus Program)  
**Author:** Jeremy H. Carroll  
**Series:** `001_finite_obstruction_calculus`  
**Paper Key:** `001_finite_obstruction_calculus/030_authority_firewall_and_verification_limits`  
**Date:** 2026-10-08  
**Version:** 2.2.0  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0) / MIT (Code)  
**Status:** WORKING_SPECIFICATION_AND_REFERENCE_IMPLEMENTATION  
**Authority Notice:** *This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.*

---

## Abstract

Automated verification architectures and autonomous evaluation agents face a systemic failure mode: conflating fluent text completion or syntactic halting with structural authority. We investigate the operational boundaries of verification systems, focusing on three structural hazards:
1. **Detector Collapse and False-Green Gating:** A coarse or constant detector can mark every candidate as an exact repair. We analyze the four-case calibration suite (positive, negative, collision, metamorphic), showing that while it forms a necessary **minimum calibration record** to reject collapsing detectors, four examples cannot establish detector adequacy over an unbounded claim class without a domain coverage certificate. We prove the **Finite Calibration Completeness Theorem** and establish a sharp partition coverage bound.
2. **Capability Non-Constructibility under Object-Capability Security:** We formalize capability isolation, showing that within an untrusted evaluation environment with access only to runtime execution results, no computable program can construct or forge an unsealed authority capability. We tie this to production Rust capability patterns (`HostPromotionCapabilityV1`).
3. **Defense Against Fabricated Evidence:** We examine how authority gates can be deceived by unverified witness tokens. We specify a fail-closed sovereign descent gate that validates cryptographic witness signatures and binds tokens directly to result payloads, rejecting fabricated or unbound evidence.

All computational claims are accompanied by an audited reference implementation in Python 3.12 utilizing exact rational arithmetic (`fractions.Fraction`).

---

## 1. Epistemic Posture and Core Separations

Classical generative systems treat generation termination as a proxy for task success. That proxy fails for authority-sensitive claims. The fundamental premise of this monograph is the strict separation between three distinct categories:

$$\boxed{D(x) = \text{pass} \;\neq\; \text{Adequate}(D, \mathcal{C}, P) \;\neq\; \text{operational authority}}$$

$$\boxed{\text{fluent halt} \;\neq\; \text{structural authority}}$$

$$\boxed{\text{routing terminal} \;\neq\; \text{authority terminal}}$$

- **Detector Passage ($D(x) = \text{pass}$):** Indicates that an evaluated candidate satisfies the immediate predicates of a local detector $D$.
- **Detector Adequacy ($\text{Adequate}(D, \mathcal{C}, P)$):** Signifies that detector $D$ has been certified adequate with respect to a claim class $\mathcal{C}$ and observer profile $P$.
- **Operational Authority:** A sovereign, non-transferable entitlement to execute actions or alter institutional estate state. Authority cannot be minted by runtime evaluators or language model self-certification.

---

## 2. Detector Adequacy vs. Minimum Calibration Records

### 2.1 The Hazard of Collapsing Detectors

Consider a residual carrier $W = \{r_0, r_1\}$ where $r_0$ represents a non-zero obstruction that must refuse promotion, and $r_1$ represents a validly closed boundary. Define the constant terminalizer:

$$T_{\mathrm{collapse}}(r) := \mathsf{ExactRepair} \quad \forall r \in W$$

$T_{\mathrm{collapse}}$ satisfies totality and emits a positive terminal for every input. If an evaluation architecture promotes candidates whenever $T(r) = \mathsf{ExactRepair}$, it admits false-green verifications across defective inputs.

### 2.2 The Four-Case Minimum Calibration Record

To prevent trivial or constant collapse, an evaluation gate must require a calibration record comprising at least four distinct cases:

1. **Positive Case ($x_{\mathrm{pos}}$):** A valid, known-sound input where $D(x_{\mathrm{pos}}) = \text{pass}$ is required.
2. **Negative Case ($x_{\mathrm{neg}}$):** An invalid or defective input where $D(x_{\mathrm{neg}}) = \text{refuse}$ is required.
3. **Collision Pair ($x_{\mathrm{col}, 1}, x_{\mathrm{col}, 2}$):** Distinct protected defect states that must not be collapsed into identical passing terminals.
4. **Metamorphic Pair ($x, x'$):** An invariant-preserving transformation (e.g. gauge rewrite or coordinate permutation) where $D(x) = D(x')$ must hold.

### 2.3 The Calibration Boundary: Necessary vs. Sufficient

A critical mathematical boundary must be explicitly stated:

> **Boundary Condition:** A four-case calibration suite constitutes a **minimum calibration record**, not a proof of detector adequacy over an arbitrary claim class $\mathcal{C}$.

A detector can behave correctly on all four calibration cases and fail on an untested fifth case. Therefore, adequacy over a claim class cannot be inferred from four test cases alone. True adequacy requires:
1. An exhaustive enumeration over a finite, closed domain $\mathcal{C}$, or
2. A formal partition coverage theorem certifying that all equivalence classes of $\mathcal{C}$ are bounded by the calibration suite, or
3. An explicitly declared and bounded claim scope.

When an evaluation gate operates without a verified adequacy proof, positive routes must fail-close to `DetectorInadequate` rather than assuming adequacy.

### 2.4 Finite Calibration Completeness with Sharp Coverage Bound

To provide a mathematically precise criterion for when calibration evidence covers a declared claim space, consider a finite carrier $X$, a ground-truth specification $A: X \to \{0,1\}$, and a candidate detector $D: X \to \{0,1\}$.

Let $\sim$ be an equivalence relation on $X$ generated by declared invariant-preserving rewrites (e.g., coordinate permutations or sign flips). Suppose $A$ and $D$ are independently established to be class-constant on the quotient partition $X / \sim$:

$$\forall x_1, x_2 \in X, \quad x_1 \sim x_2 \implies A(x_1) = A(x_2) \;\land\; D(x_1) = D(x_2)$$

Let $R \subseteq X$ be a set of calibration representatives containing at least one element from every equivalence class of $X / \sim$.

> **Theorem (Finite Calibration Completeness):** Under the assumption that $A$ and $D$ are class-constant on $X / \sim$, the detector agrees with the specification globally on $X$ if and only if it agrees on the representative set $R$:
> $$D = A \iff \forall r \in R, \; D(r) = A(r)$$

*Proof.* The forward implication ($\implies$) is immediate since $R \subseteq X$. For the converse ($\impliedby$), let $x \in X$ be arbitrary. Because $R$ contains a representative from every equivalence class, there exists $r \in R$ such that $x \sim r$. By class-constancy of $D$ and $A$, $D(x) = D(r)$ and $A(x) = A(r)$. By assumption, $D(r) = A(r)$, whence $D(x) = A(x)$. Since $x$ was arbitrary, $D = A$ on $X$. $\square$

> **Proposition (Sharpness of Representative Coverage):** The coverage requirement $|R \cap [x]| \ge 1$ for all $[x] \in X / \sim$ is sharp. If any equivalence class $C_k \in X / \sim$ is omitted from $R$, there exists a class-constant detector $D_{\mathrm{counter}}$ that agrees with $A$ on all tested representatives $r \in R$, yet fails precisely on $C_k$:
> $$\forall r \in R, \; D_{\mathrm{counter}}(r) = A(r), \quad \text{yet} \quad \exists x \in C_k, \; D_{\mathrm{counter}}(x) \neq A(x)$$

*Proof.* Define $D_{\mathrm{counter}}$ by setting $D_{\mathrm{counter}}(x) := A(x)$ for all $x \notin C_k$, and $D_{\mathrm{counter}}(x) := 1 - A(x)$ for all $x \in C_k$. Because $A$ is constant on $C_k$, $1 - A(x)$ is constant on $C_k$, so $D_{\mathrm{counter}}$ is class-constant on $X / \sim$. Since $C_k \cap R = \emptyset$, $D_{\mathrm{counter}}(r) = A(r)$ for all $r \in R$. However, for any $x \in C_k$, $D_{\mathrm{counter}}(x) = 1 - A(x) \neq A(x)$, demonstrating $D_{\mathrm{counter}} \neq A$. $\square$

This theorem provides an operational test for calibration coverage: calibration evidence covers the claim space exactly when the test suite covers all equivalence classes of a declared invariant partition. Omitting even one class admits a class-constant counterexample detector.

---

## 3. Capability Non-Constructibility under Object-Capability Security

### 3.1 Restricted Construction vs. Set-Theoretic Functions

In mathematical discourse, the proposition:

$$\neg\exists f\colon \mathsf{RuntimeResult} \to \mathsf{AuthorityCapability}$$

is false if stated over all set-theoretic functions whenever $\mathsf{AuthorityCapability}$ is non-empty, because a constant function $f(r) = c$ already exists for any chosen $c \in \mathsf{AuthorityCapability}$.

The intended claim is **computational non-constructibility within an unprivileged programming context under object-capability security**:

> **Theorem (Capability Non-Constructibility):** Given an unprivileged programming context $\mathcal{E}$ possessing only the public runtime interface $\mathcal{I}_{\mathrm{untrusted}}$ and access to a `RuntimeResult` $r$, there exists no computable program in $\mathcal{E}$ that can construct, mint, or forge an `AuthorityCapability`.

This scoped property is realized in production systems via private encapsulation fences:
- In the Python reference engine, `AuthorityCapability` and `AuthorityWitness` require a private `_token: _CapabilityToken` held exclusively by `_SOVEREIGN_TOKEN`, raising `CapabilityViolationError` on direct instantiation.
- In sovereign Rust kernels (`omega_contracts::certificate_promotion`), the host authority surface [`HostPromotionCapabilityV1`](../../../../../omega_engine/crates_rs/omega_contracts/src/certificate_promotion.rs#L341-L362) has private fields (`_seal: HostPromotionSeal`), possesses no public constructor, and cannot be cloned or deserialized, enforced by a compile-fail contract (`compile_fail`).

### 3.2 Trust Assumptions and Protected Interface

The capability firewall rests upon three explicit trust assumptions:
1. **Unforgeable Token Protection:** The `AuthorityCapability` and `AuthorityWitness` types possess sealed, private constructors that require an unforgeable sovereign token $\kappa_{\mathrm{sovereign}}$.
2. **Private Capability Minting:** $\kappa_{\mathrm{sovereign}}$ is held exclusively by an out-of-band `SovereignDescentVerifier` and is inaccessible to untrusted worker processes.
3. **Sandbox Memory Integrity:** The runtime execution sandbox cannot read verifier memory, intercept verifier secret keys, or forge cryptographic signatures.

If an untrusted caller attempts to invoke `result.to_authority_capability()` or instantiate `AuthorityCapability` directly, the system raises a typed `CapabilityViolationError`.

---

## 4. Defense Against Fabricated Evidence and Sovereign Descent Gating

### 4.1 Vulnerability to Fabricated Witnesses

A critical defect in naive authority firewalls is accepting unverified witness data. If a gate accepts:

$$\mathsf{AuthorityWitness}(\text{verifier\_id} = \text{"invented"}, \text{token\_hash} = \text{"not-a-hash"})$$

and emits `AuthorityCertified`, the firewall has failed: anyone can forge authority by providing synthetic strings.

### 4.2 The Sovereign Descent Verification Gate

To prevent counterfeit authority, the `StructuralVerificationGate` enforces a multi-stage fail-closed evaluation pipeline:

``​`text
Runtime Candidate Output
  │
  ├── 1. Syntactic Halt Check ────────── [Not Halted] ──> FluentHaltNonAuthority
  │
  ├── 2. Primary Detector Pass Check ──── [Failed] ──────> RefusalDefect
  │
  ├── 3. Minimum Calibration Check ────── [Inadequate] ──> DetectorInadequate
  │
  └── 4. Sovereign Witness Validation
          ├── Verifier registered? ───── [No] ───────────> RefusalDefect
          ├── Result ID bound? ────────── [No] ───────────> RefusalDefect
          ├── Content hash matches? ──── [No] ───────────> RefusalDefect
          ├── Signature authentic? ───── [No] ───────────> RefusalDefect
          ├── [Witness Valid & Bound] ───────────────────> AuthorityCertified
          └── [No Witness Provided] ─────────────────────> FluentHaltNonAuthority
``​`

Under this discipline:
- Fabricated or synthetic verifier IDs are rejected immediately.
- Passing arbitrary untyped objects (e.g. `object()`) or empty witnesses returns `RefusalDefect` fail-closed.
- `AuthorityWitness` requires an internal sovereign capability token (`_SOVEREIGN_TOKEN`), preventing direct instantiation by untrusted callers.
- Witnesses generated for a different candidate result cannot be reused (unbound witness rejection).
- Post-hoc tampering with candidate output invalidates the content hash and signature.
- Only authentic witnesses issued by a registered `SovereignDescentVerifier` over an exact zero residual can yield `AuthorityCertified`.

---

## 5. The Six-Axis Evidence Lattice

Verification claims in the Omega framework are structured across six orthogonal axes:

| Axis | Meaning | Governing Artifact |
|---|---|---|
| **Mathematical** | Analytical proof under declared hypotheses | Monograph definitions and theorems |
| **Mechanization** | Machine-checked proof in Lean 4 | Lake build receipt + axiom audit |
| **Implementation** | Tested executable code in Rust or Python | Crate tests, sealed constructors |
| **Empirical** | Replayable benchmarks and numerical runs | Test receipts, execution logs |
| **Security** | Tamper-resistance and capability boundaries | Sandbox policies, private tokens |
| **Authority** | Sovereign finite descent verification | Sealed cryptographic witness |

> **Independence Invariant:** Status across the six axes is strictly non-transitive. Green status on one axis never implies or permits auto-greening of another axis:
> $$\text{can\_auto\_promote}(A_i, A_j) = \text{False} \quad \forall i \neq j$$

A system with complete mathematical and mechanization proofs remains unverified on the implementation axis until executable tests pass.

---

## 6. Structural Verification vs. Classical Halting

The contrast between classical halting and structural verification is summarized below:

| Dimension | Classical Generative System | Omega Structural Architecture |
|---|---|---|
| **Stop Condition** | EOS token / fluent completion | Typed routing terminal after declared checks |
| **Success Proxy** | Syntactic fluency / length / self-report | Exact residual check + sovereign descent witness |
| **Authority** | Implicit ("audit complete") | Explicit `AuthorityStatus: None` by default |
| **Missing Checks** | Silent acceptance | `DetectorInadequate` / `NoRule` / `RefusalDefect` |
| **Residual State** | Invisible | `DiscreteResidual` with exact rational coordinates |
| **Multi-Agent Consensus** | Voting / averaging | Observer comparison envelope + support sieve |

---

## 7. Reference Implementation and Exact Rational Arithmetic

### 7.1 Exact Rational Discrete Residuals

To ensure that numerical evaluations do not suffer from floating-point imprecision or false convergence, all discrete obstruction residuals are modeled in exact rational arithmetic:

``​`python
from fractions import Fraction

@dataclass(frozen=True)
class DiscreteResidual:
    coordinates: tuple[Fraction, ...]
    
    @property
    def norm1(self) -> Fraction:
        return sum(abs(c) for c in self.coordinates) if self.coordinates else Fraction(0, 1)

    @property
    def is_exact_zero(self) -> bool:
        return self.norm1 == Fraction(0, 1)
``​`

### 7.2 Tested Code and Test Suite

The package includes an audited Python 3.12 reference implementation in [`code/mod_verification_limits_core.py`](code/mod_verification_limits_core.py) and a 11-case unit test suite in [`code/tests/test_verification_limits.py`](code/tests/test_verification_limits.py):

1. `test_exact_rational_obstruction_properties`: Validates exact fraction arithmetic and $\ell_1$ norm calculation.
2. `test_minimum_calibration_record_execution`: Verifies that sound detectors pass calibration while collapsing detectors ($T_{\mathrm{collapse}}$) fail-close to `DetectorInadequate`.
3. `test_fabricated_witness_rejection`: Reproduces the peer review exploit, ensuring that invented witness tokens evaluate to `RefusalDefect`.
4. `test_witness_forgery_defenses_and_object_bypass`: Validates that `object()`, empty witnesses, and non-zero residual witnesses return `RefusalDefect`.
5. `test_unbound_and_tampered_witness_rejection`: Confirms that reusing witnesses across different result IDs or tampering with output data triggers refusal.
6. `test_genuine_sovereign_descent_witness_admission`: Validates that authentic descent witnesses over exact zero residuals yield `AuthorityCertified`.
7. `test_capability_firewall_non_constructibility`: Verifies that direct instantiation of `AuthorityCapability` or calling `result.to_authority_capability()` raises `CapabilityViolationError`.
8. `test_fluent_halt_non_authority`: Confirms that fluent completion without a descent witness routes to `FluentHaltNonAuthority`.
9. `test_six_axis_evidence_lattice_independence`: Verifies that cross-axis promotion is rejected across all six axes.
10. `test_finite_calibration_completeness_and_sharp_coverage_bound`: Validates the Finite Calibration Completeness Theorem and tests sharpness via counterexample detector construction.
11. `test_master_demo_seven_scenarios`: Executes the full 7-scenario classical vs. Omega benchmark (`run_master_demo_scenarios`).

### 7.3 Master Demo Seven-Scenario Benchmark

The package bundles a self-contained, replayable master demo runner in `mod_verification_limits_core.py` (`run_master_demo_scenarios()`) covering all historical scenarios:
- **C1 (Classical Fluent Halting):** Model emits fluent SOC2 compliance paragraph without structural descent witness $\to$ `FluentHaltNonAuthority`.
- **O1 (Missing Descent Packet):** Claim submitted without calibration record $\to$ `DetectorInadequate`.
- **O2 (Open Residual Conflict):** Partial residual declared open with non-zero boundary defect $\to$ `RefusalDefect`.
- **O3 (Budget Exhaustion):** Resource ceiling reached before closure $\to$ `RefusalDefect`.
- **O4 (Continuum Claim Debt):** Infinite continuum claim without finite shadow projection $\to$ `DetectorInadequate`.
- **O5 (Uncertified Transport):** Representation shift lacking certified transport $\chi_F$ $\to$ `RefusalDefect`.
- **O6 (Consensus Laundering):** Multi-model majority voting lacking component descent $\to$ `RefusalDefect`.
- **O7 (Certified Baseline):** Verified exact zero residual with sovereign cryptographic witness $\to$ `AuthorityCertified`.

### 7.4 Reproducibility Commands

To verify the implementation locally:

``​`bash
# Execute unit test suite
py -3.12 -m pytest code/tests/test_verification_limits.py -v

# Execute deposit verification runner
py -3.12 verify_deposit.py --test
``​`

---

## 8. Conclusion and Nonclaims

1. **What this package supports:**
   - Demonstrates that a four-case calibration suite serves as a necessary minimum filter against collapsing detectors in a finite discrete setting.
   - Demonstrates the Finite Calibration Completeness Theorem, showing $D = A$ on a finite carrier under invariant-preserving partitions, and demonstrates sharpness via explicit counterexample detector construction.
   - Shows that capability-protected interfaces prevent untrusted runtime results from constructing authority capabilities or witnesses.
   - Demonstrates that binding authority witnesses to result payloads and verifier keys prevents fabricated evidence from obtaining certification.
   - Verifies all seven master demo scenarios in a deterministic, replayable test suite without broken external links.
   - Shows exact rational evaluation of obstruction residuals without floating-point errors.

2. **What this package does not support:**
   - Does not establish detector adequacy across an arbitrary, infinite, or unconstrained prompt/claim class.
   - Does not prove capability non-constructibility for arbitrary mathematical functions outside an object-capability security model.
   - Does not assert continuum dynamics, physical authority, or general security against out-of-process memory corruption.

---

## References

1. Carroll, J. H. (2026). *The Authority Firewall: A Machine-Checked Separation of Evidence from Authority in Finite Systems*. Monograph 027, Finite Obstruction Calculus Series.
2. Carroll, J. H. (2026). *Witnessed Difference, Finite Distinction Carriers, and History Escape*. Monograph 032, Finite Obstruction Calculus Series.
3. Miller, M. S. (2006). *Robust Composition: Towards a Unified Approach to Access Control and Concurrency Control*. Johns Hopkins University Dissertation.
4. Saltzer, J. H., & Schroeder, M. D. (1975). *The protection of information in computer systems*. Proceedings of the IEEE, 63(9), 1278-1308.

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/MANIFEST.sha256`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/MANIFEST.sha256`
- sha256: `76901144d3db233c6fd2a0b7bdab7ada9bca4f872ae8fd4fc33ab66e1c035c40`
- words: 44

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
4f6b505d2e7ccf488c02f5f47c5191728289c220e882b381a2ebd73a985e2c3c  README.md
769f896fedac823efd4510911a9ad4546146f80f35aa04ba6e41b49bf93eeb16  authority_firewall_and_verification_limits_change_log.md
c8086db32883c2edb8f8dd657dbb3862171f5aa82bcff5f7da0ee2ceebfb5a5e  authority_firewall_and_verification_limits_claim_ledger.md
1cdbddea79817d427e561cb6079d85266c400bbb04865b4f4cdd12bf9291c2f8  authority_firewall_and_verification_limits_monograph.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
12e6d01b0e6ad2c0e62ed6ec7666f54c58cc2122fb6b12563d1dcd78af68cabe  code/mod_verification_limits_core.py
51a67a0b5780faabce2b36bdb5dfbf0f4446a1c63e279ab4e3e059d3e1047eb3  code/proved_rows.py
2f917d2c40d132f48cd153f4b68adfc0f843cc5303797c8e65f86c7a0b16d21c  code/reproduce_proved.py
b5bbb33d6b1d65f2153701908097c26893aefae935dcbb33722bc60cb51eaa50  code/tests/test_proved_rows.py
4a2c9ffeee344ba17210b1033b23d5d02a11c0f1ab47d685b75faef8f63718ef  code/tests/test_verification_limits.py
ab15fe81703e69a8d52a67e1b51348eee369ede46b864fe6f6b14502c5ef63f9  docs/descriptions.md
32e440a1c919b8905f7d3d2697c282130dfd20963b72d634eca526a407c3a8ef  docs/references.md
6895ebad9d3a83217b9a6e37efce0309a6fc9b5b3529c04d2bb6ea3f49e7fa71  lean4/Calibration.lean
987b3870e3d3b6652227832a6c32a43442cea2d51c9a07e78e4413ea53222f94  lean4/lake-manifest.json
9b710b3907373a1666755e82e32e425e22b48a69bb4da2fc755fee7694e53f45  lean4/lakefile.lean
df0771369b6447aeda73d119018a28cdd03eff740aced803cd82a1cfb676edcd  pyproject.toml
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
07255e5046786b035d4451e34ec0e638e51fc2a0d0156a2157367cf59ab376c5  verify_deposit.py
9ee103265809e1fde2557da04cf6d4d12fdc3ed77979c871995d4eda11848540  zenodo_metadata.json

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/pyproject.toml`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/pyproject.toml`
- sha256: `df0771369b6447aeda73d119018a28cdd03eff740aced803cd82a1cfb676edcd`
- words: 83

```text
[build-system]
requires = ["setuptools>=61.0"]
build-backend = "setuptools.build_meta"

[project]
name = "the-authority-firewall-and-verification-limits"
version = "2.2.0"
description = "The Authority Firewall and Verification Limits: Structural Verification, Detector Adequacy, and Capability Non-Constructibility"
readme = "authority_firewall_and_verification_limits_monograph.md"
requires-python = ">=3.10"
dependencies = []

[project.optional-dependencies]
dev = [
    "pytest>=7.0.0",
    "pytest-cov>=4.0.0",
]

[tool.setuptools]
package-dir = {"" = "code"}

[tool.pytest.ini_options]
testpaths = ["code/tests"]
pythonpath = ["code", "."]
addopts = "-p no:debugging"

[tool.ruff]
line-length = 100
target-version = "py312"

[tool.mypy]
mypy_path = ["code"]
warn_unused_configs = true
warn_redundant_casts = true
warn_unused_ignores = true

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/README.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/README.md`
- sha256: `4f6b505d2e7ccf488c02f5f47c5191728289c220e882b381a2ebd73a985e2c3c`
- words: 556

```markdown
# The Authority Firewall and Verification Limits: Structural Verification, Detector Adequacy, and Capability Non-Constructibility

**Detector Calibration Suites, Capability Fences, Six-Axis Evidence Lattices, and Halting Contrasts**

Author: Jeremy H. Carroll  
Series: `001_finite_obstruction_calculus`  
Paper Key: `001_finite_obstruction_calculus/030_authority_firewall_and_verification_limits`  
Version: 2.2.0 (2026-10-08)  
License: Creative Commons Attribution 4.0 International (CC-BY-4.0) / MIT (Code)  
Concept DOI: [10.5281/zenodo.pending](https://zenodo.org/records/pending) *(Provisional pre-deposit identifier)*

---

## Nonclaims and Scope

This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing. All computational claims are demonstrated over finite discrete complexes with exact rational arithmetic (`fractions.Fraction`). No claim of continuum dynamics, unbounded prompt coverage, or empirical realism is asserted.

---

## Overview

This research package formalizes the structural boundaries and verification limits of autonomous reasoning systems:
1. **Detector Calibration vs. Adequacy**: $D(x) = \text{pass} \neq \text{Adequate}(D, \mathcal{C}, P) \neq \text{operational authority}$. A collapsing detector produces false-green verifications. The 4-case suite (positive, negative, collision, metamorphic) forms a necessary *minimum calibration record* to falsify constant/collapsing detectors. True adequacy over an arbitrary claim class requires finite domain exhaustion, an explicit coverage theorem, or a strictly bounded claim domain. Incomplete calibration fail-closes to `DetectorInadequate`.
2. **Finite Calibration Completeness Theorem & Sharp Coverage Bound**: Under declared class-constancy of ground-truth specification $A$ and detector $D$ on equivalence partition $X / \sim$, global agreement $D = A$ holds if and only if $D(r) = A(r)$ for all representatives $r \in R$. The bound is sharp: omitting any partition class admits a class-constant counterexample detector that passes all tested representatives while failing on the omitted class.
3. **Capability Non-Constructibility under Object-Capability Security**: Enforces protected interface separation: within an unprivileged execution context, an untrusted runtime result cannot construct or forge an `AuthorityCapability`. Direct instantiation attempts raise `CapabilityViolationError`.
4. **Cryptographically Bound Descent Witnessing & Defense Against Mocks**: Authority certification requires an authentic, cryptographically bound descent witness issued by an authorized sovereign descent verifier. Sealed constructor tokens prevent unauthorized instantiation. Direct mock injections (such as `object()`), empty witnesses, or tampered payloads fail-closed to `RefusalDefect`.
5. **Six-Axis Evidence Lattice**: Independent axes (Mathematical, Mechanization, Implementation, Empirical, Security, Authority) with strict prohibition on cross-axis greening.
6. **Halting vs Structural Authority**: Fluent task completion or syntactic halting does not confer authority without an independent, adequate structural descent verifier.
7. **Bundled Master Demo Runner**: Pinned, self-contained reference execution across 7 distinct operational scenarios (C1, O1–O7) verifying deterministic routing and failure-closed terminal states.

---

## Directory Structure

``​`text
.
├── README.md                                          # Package overview
├── LICENSE                                            # Creative Commons Attribution 4.0
├── LICENSE-CODE                                       # MIT License
├── MANIFEST.sha256                                    # Release checksum manifest
├── SHA256SUMS                                         # Full tree cryptographic checksums
├── pyproject.toml                                     # Python configuration
├── zenodo_metadata.json                               # Zenodo deposit metadata
├── verify_deposit.py                                  # Deterministic verification runner
├── authority_firewall_and_verification_limits_monograph.md # Canonical monograph
├── authority_firewall_and_verification_limits_change_log.md # Revision history
├── authority_firewall_and_verification_limits_claim_ledger.md # Claim registry
├── code/
│   ├── deposit_paths.py                               # Safe path traversal
│   ├── mod_verification_limits_core.py               # Core exact rational model and evaluator
│   └── tests/
│       └── test_verification_limits.py               # Pytest test suite (11 unit tests)
├── docs/
│   ├── descriptions.md                                # Single-Version Unicode Word documentation
│   └── references.md                                  # Bibliography & citation register
├── scripts/
│   └── regen_sha256sums.py                            # Checksum generator
└── tools/
    └── rebuild_release.py                             # Deterministic zip builder
``​`

---

## Verification

To verify this package locally:

``​`bash
# 1. Run unit test suite (11 tests)
py -3.12 -m pytest code/tests/test_verification_limits.py

# 2. Run deposit verifier
py -3.12 verify_deposit.py --test
``​`

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/SHA256SUMS`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/SHA256SUMS`
- sha256: `bc9d3f6a7038bdf2aa8b1a5202e78e5bc833575253b9fa0fb960c95359913a58`
- words: 46

```text
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
871dc897b5eaccc672a5200768dc0a8e9e088d25a93eac9d2415a0ac953c0bea  LICENSE-CODE
76901144d3db233c6fd2a0b7bdab7ada9bca4f872ae8fd4fc33ab66e1c035c40  MANIFEST.sha256
4f6b505d2e7ccf488c02f5f47c5191728289c220e882b381a2ebd73a985e2c3c  README.md
769f896fedac823efd4510911a9ad4546146f80f35aa04ba6e41b49bf93eeb16  authority_firewall_and_verification_limits_change_log.md
c8086db32883c2edb8f8dd657dbb3862171f5aa82bcff5f7da0ee2ceebfb5a5e  authority_firewall_and_verification_limits_claim_ledger.md
1cdbddea79817d427e561cb6079d85266c400bbb04865b4f4cdd12bf9291c2f8  authority_firewall_and_verification_limits_monograph.md
37c4f3b5da608d38bffd5315ef73a79e066d2fd96b219325e818941e1b3dac62  code/deposit_paths.py
12e6d01b0e6ad2c0e62ed6ec7666f54c58cc2122fb6b12563d1dcd78af68cabe  code/mod_verification_limits_core.py
51a67a0b5780faabce2b36bdb5dfbf0f4446a1c63e279ab4e3e059d3e1047eb3  code/proved_rows.py
2f917d2c40d132f48cd153f4b68adfc0f843cc5303797c8e65f86c7a0b16d21c  code/reproduce_proved.py
b5bbb33d6b1d65f2153701908097c26893aefae935dcbb33722bc60cb51eaa50  code/tests/test_proved_rows.py
4a2c9ffeee344ba17210b1033b23d5d02a11c0f1ab47d685b75faef8f63718ef  code/tests/test_verification_limits.py
ab15fe81703e69a8d52a67e1b51348eee369ede46b864fe6f6b14502c5ef63f9  docs/descriptions.md
32e440a1c919b8905f7d3d2697c282130dfd20963b72d634eca526a407c3a8ef  docs/references.md
6895ebad9d3a83217b9a6e37efce0309a6fc9b5b3529c04d2bb6ea3f49e7fa71  lean4/Calibration.lean
987b3870e3d3b6652227832a6c32a43442cea2d51c9a07e78e4413ea53222f94  lean4/lake-manifest.json
9b710b3907373a1666755e82e32e425e22b48a69bb4da2fc755fee7694e53f45  lean4/lakefile.lean
df0771369b6447aeda73d119018a28cdd03eff740aced803cd82a1cfb676edcd  pyproject.toml
2ec060492be0f7af01f4bf2b719da5076af7e3a0858182282c274fbaefb0731f  scripts/regen_sha256sums.py
564e80cb1e693826d48bec7c0568b3bad7bb2b8c3546d3f20f34c5404e6b4771  tools/rebuild_release.py
07255e5046786b035d4451e34ec0e638e51fc2a0d0156a2157367cf59ab376c5  verify_deposit.py
9ee103265809e1fde2557da04cf6d4d12fdc3ed77979c871995d4eda11848540  zenodo_metadata.json

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/zenodo_metadata.json`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/zenodo_metadata.json`
- sha256: `9ee103265809e1fde2557da04cf6d4d12fdc3ed77979c871995d4eda11848540`
- words: 294

```json
{
  "title": "The Authority Firewall and Verification Limits: Structural Verification, Detector Adequacy, and Capability Non-Constructibility",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-08",
  "version": "2.2.0",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "doi": "10.5281/zenodo.pending",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "This monograph establishes the operational boundaries of structural verification and formalizes key interface constraints for autonomous verification systems. We address the hazard of false-green verification caused by detector inadequacy: a collapsing detector can map every input to an apparent exact repair. We analyze the four-case calibration suite (positive, negative, collision, metamorphic), showing that while it forms a necessary minimum calibration record to falsify collapsing detectors, four examples cannot establish detector adequacy over an unbounded claim class. We prove the Finite Calibration Completeness Theorem and establish a sharp partition coverage bound for class-constant detectors. Under an object-capability model, we specify capability non-constructibility within an unprivileged execution context, showing that untrusted runtime execution results cannot construct or forge sealed authority capabilities. We define a fail-closed sovereign descent gate that validates cryptographic witness signatures and binds tokens directly to result payloads, rejecting fabricated, empty, or unbound evidence. We contrast structural verification with classical halting: fluent completion is a syntactic terminal that does not confer operational authority without an authentic, bound sovereign descent witness. This monograph assigns no authorization and changes no jurisdiction. It carries no operational authority or institutional standing.",
  "keywords": [
    "authority firewall",
    "verification limits",
    "detector adequacy",
    "capability non-constructibility",
    "evidence lattice",
    "halting vs authority",
    "fail-closed verification",
    "finite obstruction calculus",
    "exact rational arithmetic"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Python reference implementation and tests: MIT. Local verification commands: 'py -3.12 -m pytest code/tests/test_verification_limits.py' followed by 'py -3.12 verify_deposit.py --test'. Note on DOI: Concept DOI '10.5281/zenodo.pending' is a provisional pre-deposit placeholder prior to Zenodo archive minting."
}

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/docs/descriptions.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/docs/descriptions.md`
- sha256: `ab15fe81703e69a8d52a67e1b51348eee369ede46b864fe6f6b14502c5ef63f9`
- words: 794

```markdown
# Scientific Description: The Authority Firewall and Verification Limits

This deposit contains the complete research package for The Authority Firewall and Verification Limits: Structural Verification, Detector Adequacy, and Capability Non-Constructibility, authored by Jeremy H. Carroll.

Series: 001_finite_obstruction_calculus  
Paper ID: 001_finite_obstruction_calculus/030_authority_firewall_and_verification_limits  
Version: 2.2.0 (2026-10-08)  
Concept DOI: 10.5281/zenodo.pending  

---

## 1. Context and Problem Statement

Automated verification architectures are subject to subtle failure modes when evaluating candidate proofs, program traces, or agent outputs. A primary vulnerability is detector collapse: a coarse or constant detector can mark every candidate as an exact repair, producing false-green verification. Furthermore, systems frequently suffer from capability leakage, where execution metrics or unsealed runtime results are improperly promoted to authoritative status. This monograph formalizes the boundaries of structural verification, establishing rigorous requirements for detector adequacy calibration, capability isolation, and evidence lattice independence.

---

## 2. Core Mathematical Contributions

1. Detector Adequacy Calibration: Demonstration that detector passage D(x) = pass does not imply adequacy Adequate(D, C, P). Formulation of the 4-case calibration suite (positive, negative, collision, metamorphic) required to prevent false-green verification.
2. Finite Calibration Completeness: Under declared class-constancy of specification A and detector D on equivalence partition X/~, global agreement D = A holds if and only if D(r) = A(r) for all representatives r in R.
3. Sharp Partition Coverage Bound: Proof that partition coverage is sharp, accompanied by an explicit algorithm constructing a class-constant counterexample detector whenever any equivalence class is omitted.
4. Capability Non-Constructibility: Formulation of the type-level prohibition against unauthorized capability construction, ensuring that within an unprivileged execution context, unsealed runtime results cannot construct authority capabilities under an object-capability security model.
5. Sealed Authority Witness Defense: Defense against arbitrary mock bypasses (such as object()), empty witnesses, and uncertified residuals through sealed token protection and verifier HMAC binding.
6. Six-Axis Evidence Lattice: Formalization of six independent verification axes (Mathematical, Mechanization, Implementation, Empirical, Security, Authority) with strict non-transitivity preventing cross-axis greening.
7. Halting vs Structural Authority: Mathematical contrast between syntactic completion (fluent halt) and structural descent verification.
8. Fail-Closed Routing Discipline: Formal specification ensuring that positive routes lacking full adequacy calibration fail-close to DetectorInadequate.
9. Cryptographically Bound Descent Witnessing: Prevention of counterfeit authority certification through sovereign verifier signatures bound to specific candidate result payloads.
10. Bundled Master Demo Benchmark: Pinned reference execution across 7 distinct operational scenarios (C1, O1–O7) verifying deterministic routing and failure-closed terminal states.

---

## 3. Mathematical Framework

- Finite Obstruction Trace Calculus: Discrete deformation traces represented as product-typed RuntimeStep records tracking structural, diagnostic, provenance, and control effects.
- Calibration Witness Tuple: Adequate(D, C, P) binding detector D, claim class C, and observer profile P.
- Finite Partition Coverage Structure: Quotient complexes X/~ with class-constancy verification and counterexample detector construction.
- Capability Isolation Boundary: Sealed constructors for AuthorityCapability and AuthorityWitness, with separation of result registers from authorization tokens.
- Exact Rational Obstruction Carrier: Discrete residuals modeled over fractions.Fraction coordinates with exact L1 norm metrics.

---

## 4. Computational Implementation and Conformance

The package includes an audited Python reference implementation under `code/mod_verification_limits_core.py` and a unit test suite under `code/tests/`:
- Minimum Calibration Record Validator: Validates calibration coverage across positive, negative, collision, and metamorphic cases, rejecting collapsing detectors fail-closed.
- Finite Partition Coverage Verifier: Verifies class-constancy, tests representative completeness, and constructs sharp counterexamples for omitted classes.
- Capability Guard: Enforces non-constructibility by throwing typed exceptions on illegal capability construction attempts.
- Evidence Lattice Checker: Enforces independence across all six axes, requiring full conjunction for deployment verification.
- Structural Verification Gate: Routes execution outputs fail-closed when calibration is incomplete or authority witnesses are fabricated, empty, unbound, or mock objects.
- Master Demo Runner: Executes 7 operational scenarios (C1, O1–O7) verifying complete scenario coverage.

---

## 5. Evaluator Soundness and Non-Claims

This monograph assigns no authorization, changes no jurisdiction, and confers no institutional standing. It does not assert empirical realism, continuum mechanics, or general safety. Detector adequacy provides calibration against declared test suites, not omniscience over unbounded claim classes.

---

## 6. Scope Boundaries and Falsifiability

- Bounded Discrete Complexes: Formal models apply to discrete runtime traces and finite verification complexes with exact rational arithmetic.
- Falsifiability: The framework is falsified if an uncalibrated or collapsing detector can be shown to license operational authority, or if a RuntimeResult is demonstrated to construct an AuthorityCapability without an independent verifier token.

---

## 7. Deposit Contents

- `authority_firewall_and_verification_limits_monograph.md`: Canonical monograph manuscript.
- `authority_firewall_and_verification_limits_claim_ledger.md`: Claim status register.
- `authority_firewall_and_verification_limits_change_log.md`: Package version log.
- `code/mod_verification_limits_core.py`: Python reference implementation.
- `code/tests/test_verification_limits.py`: Unit test suite (11 tests).
- `docs/descriptions.md`: Scientific description register.
- `docs/references.md`: Bibliography and citation register.
- `pyproject.toml`, `zenodo_metadata.json`, `LICENSE`, `LICENSE-CODE`: Metadata and packaging.
- `verify_deposit.py`, `scripts/regen_sha256sums.py`, `tools/rebuild_release.py`: Deterministic verification and release tooling.

---

## 8. Citation and Verification Notice

To verify the deposit:
``​`bash
py -3.12 -m pytest code/tests/test_verification_limits.py
py -3.12 verify_deposit.py --test
``​`

```

## `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/docs/references.md`

- original: `atlas/archive/070_pea/190_authority_firewall_and_verification_limits/docs/references.md`
- sha256: `32e440a1c919b8905f7d3d2697c282130dfd20963b72d634eca526a407c3a8ef`
- words: 91

```markdown
# Bibliography & Reference Register: The Authority Firewall and Verification Limits

1. Necula, G. C. (1997). *Proof-Carrying Code*. In Proceedings of the 24th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL '97), pages 106–119.
2. Turing, A. M. (1936). *On Computable Numbers, with an Application to the Entscheidungsproblem*. Proceedings of the London Mathematical Society, 2(42):230–265.
3. Saltzer, J. H. and Schroeder, M. D. (1975). *The Protection of Information in Computer Systems*. Proceedings of the IEEE, 63(9):1278–1308.
4. Carroll, J. H. (2026). *Primitive Axiomatics of Finite Obstruction Calculus*. Concept DOI: 10.5281/zenodo.20651224.

```
