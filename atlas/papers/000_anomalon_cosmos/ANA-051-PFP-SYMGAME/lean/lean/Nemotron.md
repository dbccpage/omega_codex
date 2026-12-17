# Condensed Foundational Ideas

<details>
<summary><strong>Overview & Evidence Discipline</strong></summary>

The document is an architectural audit and specification for **OEPFP v1.1RC** (Proposal Fidelity Protocol). Its central discipline is separating distinct identities that are often conflated:

- source text, AST, tree, graph, mathematical problem, witness, action tape, gate configuration, receipt
- `SOURCE_INSPECTED` / `RECORDED` / `EXECUTED_LOCAL` / `DECLARED` / `PROPOSED` / `MISSING` / `OPEN` / `REFUTED`

Each label establishes only what it names. For example, `SOURCE_INSPECTED` does **not** establish execution, correctness, or reachability. Historical results do not count as current replay evidence.

**Lean example:** A receipt shaped like `{"status": "PASS"}` is not a mathematical witness; a `SHA-256` digest is a content check, not a signature.

</details>

<details>
<summary><strong>Antibodies AB-001 – AB-019</strong></summary>

Nineteen registered historical failure patterns. The canonical finding repeated across all nineteen:

> **Activated AB-ID guard equivalence: not established. Universal prevention: not established.**

Key ideas:

- **AB-001:** Do not infer $\forall H$ nonextension from bounded polynomial constraints or one excluded slice.
- **AB-004:** Acceleration bounds must retain mixed terms. Counterexample: for $H = Z \otimes I$, $K = S \otimes I$, $\|\rho''(0)\|_1 = 10 > 4(1^2 + 1^2) = 8$; the cross term $8gG$ is strictly positive.
- **AB-013:** Strict rational descent ($\Phi_{t+1} \leq \Phi_t - \delta$) is insufficient for finite arrival; the dyadic sequence $2^{-t}$ decreases forever while staying positive.
- **AB-019:** For weighted $\ell_1$, the dual box is $|y_i| \leq w_i$, not $|y_i| \leq 1$; zero objective gap alone does not establish feasibility.

**Lean example:** AB-004's register counterexample remains a cited prose claim in this audit; the exact $H/K$/state fixture was not located, so no numeric replay of the $10 > 8$ violation was performed.

</details>

<details>
<summary><strong>Finite Cochain Protocol (v8 / v9)</strong></summary>

A bounded study of finite cactus cochain complexes with exact rational certificates.

- **Population:** 80 connected finite cactus complexes (v8), split 60 determined / 20 underdetermined (v9: 30 determined / 10 underdetermined).
- **Arms:** A (plain agent with host `CHECK`/`FINAL`), B (derive/check/repair/challenge), Bminus (refusal and challenge disabled).
- **Gates:** G1 grammar/binding, G2 chain equation/dimensions, G3 exact primal/dual certificates, G4 two certified completions or coboundary-neutral gauges, G5 finite-carrier scope.

**v8 result:** `NO_WIN_ON_PREREGISTERED_RULE`. All arms scored 0/60 correct determined answers and 0/20 certified refusals. Malformed (G1-invalid) replies dominated.

**v9 changes:** adaptive thinking (`max_tokens: 8000`), value-free residual feedback (e.g. `G3_WITNESS:cert0:dual_witness:D0_TRANSPOSE_W_NONZERO:3` — no rationals leaked), fresh task draw, integer nanosecond timing.

**Decision rule:** B wins if it gains at least $4/30$ over A on determined targets without more false accepts; alternatively, an exact tie plus at least $3/10$ more correct refusals with $\leq 2/30$ more over-refusals.

**Lean example:** v8's regression suite passed 195 Python tests, but these are native positive controls and fixture accounting — not evidence that any model arm solved the held-out arena.

</details>

<details>
<summary><strong>OEPFP v1.1RC Architecture</strong></summary>

### Colored symmetric operad
A profile declares colours $\mathcal C$ and operations
$$\mathcal O(c_1,\ldots,c_n;c),\qquad n \geq 0.$$
Every generator names ordered input colours, output colour, mathematical owner, effect class, input bindings, work budget, relations, and verifier obligations. Units $1_c \in \mathcal O(c;c)$, partial composition $f \circ_i g$, and symmetric action $\sigma^*$ must satisfy unit, nested associativity, interchange, and $(\sigma\tau)^* = \tau^* \sigma^*$.

**Lean example:** Permuting ordered matrix multiplication changes argument assignment; it does not make multiplication commutative.

### DPO rewriting
A linear rule $L \xleftarrow{l} K \xrightarrow{r} R$ with monic legs. Application requires a pushout-complement (left square) and pushout (right square), plus gluing conditions (no dangling references, identification condition).

**Confluence does not follow from DPO existence.** An isolated node `a` with two rules replacing it by irreducible `b` or `c` has no common reduct — a finite counterexample to inferring confluence from pushout existence alone.

### Restricted phase profile (confluence conditional on hypotheses)
Anchors $A$, phase parts $P \to A$, phase attribute $\{0,1,2,3\}$, one phase part per anchor, no external references. Each rule $r_i$ moves phase $i \to i+1$ on its anchor. The rank function
$$\mu = \sum_{a \in A} (3 - \operatorname{phase}(a))$$
decreases by exactly one per step, so at most $3|A|$ successful steps occur. Rewrites on different anchors commute up to graph isomorphism; at one anchor only the current-phase rule is enabled with a deterministic checked result. Thus local peaks join and termination gives confluence **for this restricted profile only**.

### Epistemic bundles
Finite base $B$, cover $U_i$, local spaces $H_i$, transition maps $g_{ij}$. On triple overlaps:
$$g_{ii} = I, \qquad g_{ij} = g_{ji}^{-1}, \qquad g_{ij} g_{jk} = g_{ik}.$$
Density transport: $\rho_i = g_{ij} \rho_j g_{ij}^\dagger$. A nontrivial Čech $H^1$ class obstructs a global frame but does not remove the zero section.

### Cochain exact-witness LP
For rational matrix $D = d^{p-1}$ and vector $\omega$:
$$\min_\alpha \|\omega - D\alpha\|_1 = \max_{D^\top y = 0,\; \|y\|_\infty \leq 1} \langle y, \omega\rangle.$$
A certificate checks primal binding, exact residual, dual annihilation $D^\top y = 0$, dual capacity, and objective equality. This is **not** the integer-lattice or GF(2) problem: with $D = [2]$, $\omega = [1]$, the real dual is 0 but the integer primal minimum is 1.

### Receipts
Two kinds: `unsigned_benchmark` (metadata only, `signature_status: not_supplied`) and `signed_metadata` (Ed25519, but `supplied_not_cryptographically_verified` until the trust policy checks it). `authority_effect: None` is a declared field, not evidence of authority.

</details>

<details>
<summary><strong>Rust Interface Boundary & Lean Reflection</strong></summary>

The Rust trait surface is **proposed only** — compile-checked as a reference interface, no implementation claimed.

Key traits:
- `OperadEngine` — `elaborate`, `normalize`, `graft`, `reindex`, `verify_law`
- `DpoEngine` — `apply`, `verify` (produces `CheckedRewrite: VerifiedBinding`)
- `QuantumEngine` — `verify_density`, `partial_trace`, `entropy` (returns `Symbolic` / `CertifiedInterval` / `NumericalDiagnostic` / `Infinite`)
- `ExactWitnessVerifier` — `verify` returning `MathematicalOutcome<V: VerifiedBinding>`
- `ReceiptAuthentication` — `verify_existing_signature` under a trust policy

`VerifiedBinding` is opaque: `input_bindings()`, `verifier_profile()`, `evidence()`. Constructing a reference struct is not an authenticated proof.

### Lean 4 reflection
A checker must return a decidable Boolean/result, and a kernel theorem must connect acceptance to the actual predicate on decoded inputs. No `sorry`, `admit`, or hidden axiom behind a success receipt. Replay binds source encodings, toolchain versions, checker definitions, imported axioms, Lean declaration name/type, and the checked artifact.

**Lean example:** `Kernel.valid_certificate_holds` unfolding a Boolean conjunction of flags is weaker than feeding the rational incidence matrix/vector into a kernel decision procedure.

</details>

<details>
<summary><strong>Migration Roadmap & Acceptance Record</strong></summary>

| Stage | Deliverable |
|-------|-------------|
| M0 | Census, source manifest, identity crosswalk, contract examples |
| M1 | Witness binding (problem-bound native verifiers) |
| M2 | Typed execution (operad terms, permutations, budgets) |
| M3 | DPO realization (matches, gluing, boundary/semantic witnesses) |
| M4 | Exact geometry (density/channel checks, symbolic/enclosed entropy) |
| M5 | Reflection & authentication (Lean checkers, trusted-key policy) |
| M6 | Retirement (callers moved, duplicate kernels removed) |

No stage is complete because a filename says "native." Exit criteria are executable and scoped.

**Acceptance record (15 criteria):** Several are `DELIVERED` (census, contracts, Rust trait surface) but most remain `PROPOSED`, `DEFINED`, or `EXPLICIT` — meaning the specification exists, not that the engine is migrated, confluent, or semantically calibrated. The claim of "an already migrated, globally confluent, semantically calibrated and fully inoculated engine is **not established**."

</details>

<details>
<summary><strong>Woland Test Estate (forensic extraction)</strong></summary>

- **308** `test_*.py` files, all tracked, all parse with Python AST.
- **2,771** statically named test functions, **10,131** `assert` statements, **1080** expected-exception contexts.
- **Tests executed for this audit: 0.** Counts are static, not expanded case counts.
- Root `pytest.ini` statically selects only **85** of 308 modules.

Formal requirements R1–R5 are crosswalked to source anchors, but the evidence does **not** establish current execution results, complete collection, or a one-to-one antibody semantic mapping.

**Lean example:** `test_lean4_dual_witness_cross_verification.py` compares a Python result with a Lean program whose `Kernel.valid_certificate_holds` unfolds three hardcoded booleans — it does not mechanically verify rational dual vector equations in Lean.

</details>

<details>
<summary><strong>PREREG-DA-001 (Detector Adequacy)</strong></summary>

A pre-registered proposal (needs approval for paid stage).

- **Stage A (free):** Detector adequacy battery on 4,500 traces across 15 families.
  - `D0` (tree carrier): 2,700/3,000 mutants green → **fails**.
  - `D1` (citation graph): 900/3,000 mutants green → **fails**.
  - `D2` (disjoint triangles, strict extractor): 0/3,000 mutants green, upper bound 0.1% → **certificate issued** (A1–A5 met).
- **Stage B (paid):** `claude-haiku-5-5`, 800 systems, two calls each. Result: **DROPPED**. ΔAUC = 0.00114, 95% bootstrap interval $[0.0,\; 0.00354]$, below the 0.05 kill threshold. Most failures were truncated or non-JSON output (492/800 wrong answers failed the answer schema), leaving too few well-formed wrong answers (7) to infer anything about D4's reasoning detection.

**Lean example:** The LGGR adapter returned `detector_adequacy_certified = true` while flagging `NegativeGluingDefect_LocalGreenGlobalRed` on 300 traces — its flag did not follow the defects it reported.

</details>

<details>
<summary><strong>Finite Quantum Discrete Deformation Calculus</strong></summary>

Bounded exact algebra on finite carriers; does **not** establish that an encoding captures claim truth, deception, or semantic consensus.

- **Hodge decomposition:**
  $$C^k = \operatorname{im}(d_{k-1}) \oplus \operatorname{im}(\delta_{k+1}) \oplus (\ker d_k \cap \ker \delta_k), \qquad \Delta_k = d_{k-1}\delta_k + \delta_{k+1}d_k.$$
- **Density operator:** $\rho = \rho^\dagger$, $\rho \succeq 0$, $\operatorname{Tr}\rho = 1$. Shape validation or a caller-supplied "PSD" flag is insufficient.
- **Entropy:** $S(\rho) = -\sum_j \lambda_j \log \lambda_j$. Rational matrices can have algebraic eigenvalues and nonrational logarithmic entropy; return exact `LogForm` or certified rational enclosures.
- **Lindblad generator:**
  $$\mathcal L(\rho) = -i[H,\rho] + \sum_k \left(L_k \rho L_k^\dagger - \tfrac12 \{L_k^\dagger L_k, \rho\}\right).$$
  An Euler update $\rho + h\mathcal L(\rho)$ is not a positive channel (e.g. $\rho = \operatorname{diag}(1,0)$, $H = \sigma_x$ gives determinant $-h^2$).
- **Repair projector:** $R(\rho) = P\rho P + \operatorname{Tr}(Q\rho)\tau$ is CPTP and idempotent; at $\eta=1$ the discrete step resets exactly.

</details>

<details>
<summary><strong>Python → Rust Migration</strong></summary>

The native executable `omega_symbol_game --mcp` serves MCP directly; Python is unnecessary for this transport. Migration stages: exact kernels → unified transport → prompt/turn semantics → code-change lifecycle → replay/events → provider custody → evidence/research → web/API.

**Lean example:** The migration map is approximately 15 MB with a 16 MiB reader allowance. A passing gate (`python -m omega_engine_pfp.infrastructure.migration_fitness`) verifies coverage and reviewed bytes but **does not establish mathematical or wire parity**.

</details>

---

## One-sentence summary

The document specifies a typed, bounded verification architecture (OEPFP v1.1RC) with explicit evidence labels, separate identities for sources/witnesses/receipts, conditional confluence and cohomology obligations, and a migration roadmap — while repeatedly stating that guard equivalence, universal prevention, and full engine migration remain **not established**.