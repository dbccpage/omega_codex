# EPISTEMIC_REASONING.md — Renormalization over Epistemic Fibre Bundles

**Project:** omega_epistemic (independent experimental reasoning engine)
**Investigator:** GLM
**AuthorityEffect:** None
**Date:** 2026-12-14

This is the research report of a working engine, not a manifesto. Every
number below comes from an executed, seeded, offline run; every verdict comes
from exact discrete arithmetic; every diagnostic is fenced away from
acceptance. `Lift. Forget. Refuse.` is enforced structurally: coarse-grain
with protected queries (lift obligations when refused), dephasing as
forgetting, refusal boundaries at every promotion of a float into a decision.

---

## 1. Status of the historical estate

The repository `dbccpage/omega_codex` was probed read-only via the GitHub
API at ref `77f3dac606309a160c6b7ebfc23b5c397504e52e`. What was actually
recovered in this pass (per-file reads, recorded in `SOURCE_MAP.tsv`):

* `omega_engines/src/quantum/{mod,density,quantum_channel,density_diagnostics,
  prompt_density}.rs`, `src/{lib,everett}.rs`,
  `src/prompt_intake_engine.rs.parked` — read in full.
* `atlas/papers/000_anomalon_cosmos/{ESTATE_INVENTORY.md, CLAIM_LEDGER.md}` —
  read in full (the unified claim spine AC-00..AC-06).
* `ANA-667-ALEPH-IR/paper.md` and `fm/lean/Aleph/README.md` — read in full.
* `ANA-998-WOLAND-RETINUE/paper.md` and `ANA-999-MOSCOW/paper.md` — read;
  both are draft scaffolding v0.0.0.1 with explicitly no claims.
* Directory-level review of `omega_solvers`, `omega_search`,
  `code/rust/math` (incl. the `holonomy` crate at file level).

What the recovery established, concretely:

1. **The authority discipline is real and load-bearing.** Every module
   carries `AuthorityEffect: None` fences; f64 Phi1/Gamma2 masses are search
   scores, not authority; the historical `QuantumChannel::validate`
   *unconditionally* returns `FloatChannelRefused { defect }` — an f64 Kraus
   defect never admits a channel exactly.
2. **The historical prompt density is a structural hash, not semantics.**
   `prompt_density.rs` says so itself: "hashes ordered text features, not
   learned semantic embeddings... rank <= 16... projection collisions and
   single-state/global-sign blindness are intentional limitations." The
   mission's warning was already internalized by the estate; we adopt it as
   a design boundary: prompt densities are fingerprints; semantics enters
   only through declared structured data.
3. **The prompt-intake engine was parked on a dependency cycle**
   (`omega_prompt_packets` import), and its valuable part — hash-and-drop
   raw text with canary tests — is a packetization boundary, not a semantics
   engine.
4. **The Aleph-IR paper contains the renormalization principle already
   proven** (its "surviving rule" and coarsest-stable-equivalence theorem):
   keep exactly the distinctions a permitted continuation can expose to a
   protected observation. Our renormalization module is the channel-theoretic
   twin of that theorem.
5. **Moscow/Woland have no design papers** — the engine sources *are* the
   design. The claim ledger (AC rows) is the reliable map of what is
   actually established.

Not recovered line-by-line (recorded as obligations OE-OBL-01 in
`CLAIM_LEDGER.tsv`): the large historical quantum modules
(`complex_quantum_density_engine`, `reasoning_density`,
`semantic_geometry_engine`, `eqcm_deliberation_engine`,
`process_matrix_engine`, `dda_orbit_state_solver`, `residual_density_bridge`,
harmonic/graph/packed densities, `gomc_diagnostics`). Their mathematics is
cross-referenced through the estate claim ledger; a next pass should read
them at source depth before any reuse claim.

---

## 2. What was built

`omega_epistemic`: a zero-dependency Rust crate (builds offline), 18 modules,
95 passing tests (87 unit + 8 integration), 9 examples, a benchmark runner,
machine-checked Lean results, and receipted engine runs. Map from the
mission's sections to modules:

| Mission section | Module(s) |
|---|---|
| 3 recovered quantum machinery | `density`, `channel`, `linalg`, `authority` |
| 4-5 central hypothesis, epistemic bundles | `bundle`, `argument` |
| 6 epistemic holonomy | `bundle` (4-class holonomy taxonomy) |
| 7 renormalization | `coarse` and `sign` |
| 8 quantum mechanics of prompts | `prompt` |
| 9 density of an argument | `argument` |
| 10 quantum disagreement / LGGR | `obstruction` (SAT, F2, sheaf, KCBS) |
| 11 quantum search over histories | `search` |
| 12 next-question problem | `question` |
| 13 Aleph IR integration | design + vocabulary alignment (section 8 below) |
| 14 Woland integration | design (section 9 below) |
| 15 boundaries | `authority` (structural fences) |
| 16-18 experiment, deliverables | `engine`, `provider`, `fixtures`, `lean`, `receipts` |

---

## 3. Mathematical foundations (with the exact statements used)

**Notation.** `Density` = Hermitian PSD trace-1; `Channel` = Kraus CP TP map
`E(rho) = sum_k K_k rho K_k^dagger`; `R*(q) = sum_k K_k^dagger q K_k` is the
Heisenberg adjoint.

**(a) Preservation theorem (renormalization).** For a coarse-graining
`R: D(H_fine) -> D(H_coarse)` and observables `Q` (fine), `q` (coarse):

`Tr(rho Q) = Tr(R(rho) q) for all states rho`  iff  `R*(q) - Q = 0`.

The *defect* `M = R*(q) - Q` is Hermitian, and

`sup over states |Tr(rho M)| = max(|lambda_max(M)|, |lambda_min(M)|)`

by Rayleigh-Ritz (the supremum of a linear functional over the state space
is an extreme eigenvalue). So the **uniform residual** over *all* admissible
states — not merely agreement on examples — is one eigenvalue computation.
For the classical/diagonal case the existence of an exact `q` is decided by
a small linear solve (`sum_y w[x][y] q_hat[y] = q[x]` with backward weights
`w[x][y] = sum_k |K_k[y,x]|^2`), and failure yields a **relevance witness**:
two basis states with identical backward rows but different protected
values — the distinction that must be restored. This is the channel-theoretic
form of Aleph-IR's surviving rule.

**(b) Holonomy classification.** A closed reformulation path gamma composes
to `E_gamma`. We classify without over-claiming curvature:

* all unitary and `U_gamma = e^{i theta} I`: **GlobalPhaseInvisible** — the
  density is exactly invariant; nothing epistemic happened;
* all unitary, visible residual: **Rotational** — spectrum preserved,
  recoverable by inverting the loop;
* any channel step with spectrum change: **IrreversibleLoss** — no unitary
  realignment restores the state (accumulated forgetting);
* residuals on retraces whose return map is not the declared inverse are
  **attributed to the identification**, not to transport.

Spectrum equality is decidable because unitaries preserve spectra exactly
and channels (dephasing) change them in exactly computable ways on dyadic
fixtures.

**(c) l^1 -> l^2 (the Hilbert lift question).** For candidates `f_i` with
weights `p_i`: mixture `sum p_i |f_i><f_i|` vs coherent lift
`|sum sqrt(p_i) f_i>< . |`. The predictions differ **exactly** by the
off-diagonal terms: for candidate-diagonal questions they agree (the lift is
redundant); for coupling questions they differ (dyadic experiment: 1/2 vs 1).
Phases are never invented: `diag(1, i)` transport changes the coupling
prediction 1 -> 1/2 and leaves diagonal predictions unchanged. Dephasing in
the *candidate* basis is the forgetting operation that erases the lift's
advantage.

**(d) Obstruction calculus.** Exact engines only: brute-force SAT (n <= 20)
with greedy minimal cores; affine F2 systems with dual certificates (the
sum of the listed equations has empty variable support and rhs 1 — a
cohomological 0=1 witness, verifiable in one line); finite sheaf gluing by
exhaustive global assignment search; the KCBS pentagon with
`cos^2(alpha) = 1/sqrt(5)` exactly, classical bound 2 (exhaustive over 32
assignments), quantum value `sqrt(5)` = 2.2360679774997896.

**(e) Numerical kernels.** Hermitian eigenvalues via real embedding
`S = [[Re, -Im],[Im, Re]]` (spec S = spec H duplicated) + cyclic Jacobi —
no eigenvectors needed anywhere; Uhlmann fidelity via Denman-Beavers square
roots (diagnostic only, tol 1e-7). Dyadic fixtures make `0.0` residuals
*bitwise meaningful*.

---

## 4. Experiments and results (all numbers from executed runs)

### 4.1 Engine: the Triangle problem (logic)

Run: `cargo run -- --problem triangle` (receipts `engine_triangle.md/.jsonl`,
digest-stamped, deterministic; 2 provider calls).

* **Obstruction discovered exactly:** pairwise satisfiable; jointly
  unsatisfiable; SAT core = all three constraints; F2 certificate [0,1,2]
  XORs to 0 = 1 (verified); sheaf: no global section with local sections
  present.
* **Renormalization refused:** forgetting x2 breaks XOR(x1,x2) and
  XOR(x2,x3) with relevance witnesses ((0,0,0) vs (0,1,0)); XOR(x1,x3) is
  preserved with *bitwise-zero* defect. The renormalized prompt must carry
  all three variables.
* **The next question is forced, not guessed:** committing any single
  variable leaves the system inconsistent (expected live branches 0 for all
  commit-questions); the "which constraint should be relaxed?" question
  raises live branches from 0 (dead end) to 2 per answer. Answer entropy
  cannot discriminate (1 bit for every binary question). The engine selects
  the complexity-increasing question — the mission's "the best question is
  sometimes one that increases the represented complexity."
* **Resolution:** `relax-c23` -> two live assignments; `x1 = 1` -> unique
  verified assignment (1,0,0); the counterfactual branch is retained as an
  unresolved alternative. The abstraction flow terminates at the point-mass
  fixed point (step distances exactly [0.0, 0.0]).
* Seven exact verdicts; every diagnostic fenced.

### 4.2 Engine: the Triage problem (software engineering)

Run: `cargo run -- --problem triage` (receipts for both policies).

| policy | scripted calls to isolation | expected calls (exact rollout) |
|---|---|---|
| answer-entropy (naive) | 4 | inf (in isolation; re-asks max-entropy) |
| posterior-info-gain | 2 | 1.5 |
| exact-elimination (obstruction-directed) | 2 | 1.5 |

* The naive policy burns one call each on `test.binning` (2 bits of answer
  entropy, **zero** elimination power) and `test.soft-evidence` before the
  decisive tests; the directed policy isolates `worker-race` in 2 calls.
* **Recovered insight:** with dyadic-representable likelihoods, posterior
  information gain and exact elimination *align* (both prefer the
  decisive test); divergence requires soft non-dyadic likelihoods, which are
  excluded from the exact machinery by design. Entropy of the *answer* is a
  misleading heuristic; entropy reduction is not epistemic improvement.
* Eliminations cite only source-bound zeros; soft likelihoods are recorded
  as diagnostics and never close a hypothesis.

### 4.3 Prompt order (with classical models tested first)

* Scripted order-sensitive joints: l^1 distance 1/2 > 0.01 floor — the
  order-insensitive (set-only) classical model is refuted for that script;
  an order-blind script is explained. **No contextuality claim is made**;
  order-dependent classical causal models remain an explicit obligation.
* Channel-level: dim-3 partial-overlap questions have `Delta_AB = 0.134` on
  |e1><e1|; under depolarizing noise p = 0.3 the signature survives at
  0.066 — it is structure, not stochastic variation. Amplitude damping vs
  X-dephasing: 0.375 in both orders.
* **Negative results (both exact):** (i) qubit MUB dephasing questions
  commute at channel level — `Delta_AB = 0` for *every* state (both
  compositions equal depolarization); visible order structure needs
  dim >= 3 partial overlap or non-unital operations; (ii) Z-basis dephasing
  commutes with amplitude damping.
* Holonomy: rotational loop residual exactly 1 (dyadic); global phase
  invisible (exactly 0 — not reported as curvature); forgetting loop
  irreversible (spectrum (1,0) -> (1/2,1/2)); identification twist
  attributed to the fibre identification.

### 4.4 Search over reasoning histories

`receipts/bench.md` (200 instances, 64 candidates, budget 8, release build):

| family | beam | retention | spectral |
|---|---|---|---|
| stressed (unique counterexample, low utility) | 0/200 | **200/200** | 10/200 |
| random (utility everywhere random) | 20/200 | 200/200 | 199/200 |

Retention evaluates one candidate per protected-signature class
(renormalization-consistent pruning: identical protected answers give
identical protected-query values, so one representative suffices; every
skip is a receipted prune). Beam discards the unique counterexample by
immediate utility. **Honest framing:** this is better classical search
enriched by the density representation of distinctness (orthogonal
signatures = trace distance 1). No quantum speedup is claimed from a
classical simulation; the quantum representation's contribution is the
*language of protected distinctions*, which beam lacks.

### 4.5 Density diagnostics do not predict obstruction (negative result)

On our fixtures: the coherent lift of the triangle has purity 1.0 *and* the
system is unsatisfiable; the diagonal mixture has purity 0.72 *and* the
pairwise-relaxed systems are satisfiable. Purity/entropy carry no signal
about global consistency. This is the empirical content of the authority
fence: density diagnostics are not acceptance signals — the exact solvers
are.

### 4.6 Lean

`lean/OmegaEpistemic.lean`, checked with Lean 4.15.0 (exit 0;
`receipts/lean_check.txt`):

* `triangle_parity_obstruction` (axioms: [propext])
* `c5_independent_set_bound` (axioms: [propext])
* `order_of_operations_matters` (no axioms)

No `sorry`, no custom axioms, no meaningless wrappers — each theorem is the
finite core of an engine mechanism with a Rust owner.

---

## 5. What quantum mathematics actually supplied here

Answered against classical probability, ordinary logic and graph search:

1. **A exactness discipline for coarse-graining.** The Heisenberg defect
   gives a *complete* decision procedure for "can this distinction be
   forgotten?" (classical case) and a uniform worst-case residual
   (Rayleigh-Ritz) when it cannot. Classical summarization has no analogue
   of "preserved for all admissible states" as a one-eigenvalue check.
2. **A taxonomy of forgetting.** Dephasing-as-forgetting, spectrum-change
   as irreversible loss, phase-as-invisible: the holonomy classes separate
   "changing the presentation" (rotational), "changing nothing"
   (global phase), "losing distinctions" (irreversible) and "assuming an
   identification" (twist) — distinctions that pure propositional
   representations do not carry.
3. **Interference as *justified* structure.** The lift's off-diagonal terms
   exist exactly when candidates share structure, and phases only through
   declared transport. The l^1 -> l^2 question got a concrete answer:
   redundant for diagonal questions, genuinely more expressive for coupling
   questions, erasable by dephasing.
4. **Incompatibility as structure, not noise.** KCBS witnesses a family of
   locally admissible judgments with no classical joint assignment;
   the coherent state carries the incompatibility as structure.

What it did **not** supply: any speedup (classical simulation), any
acceptance signal (diagnostics stay fenced), and any semantics from hashing
(the historical lesson, kept).

---

## 6. Aleph IR integration (design, no canonical changes)

The engine aligns its obstruction vocabulary with the Aleph-IR refiner
schema v1 (ANA-667): our relevance witnesses are `JointGluingFailure`/
`Collision`-shaped outputs; our refusal ladder maps to `EscalationAction`
(PartitionSplit ~ our variable-commit questions, CocycleWeaken ~ our
constraint-relaxation, FiberEnrich ~ our lift obligations, HardRefusal ~
our refusals). The adapter direction is: Aleph IR supplies typed
expressions, admitted operations, protected distinctions and unresolved
obligations; the engine returns proposed abstractions (which distinctions
survived renormalization), separating contexts, candidate operations and
repair suggestions with `ObstructionWitness`-shaped receipts. Aleph's
canonical definitions are untouched; no adapter is implemented (OE-OBL-04).

## 7. Woland integration (design)

The 10-step mission pipeline maps onto existing machinery: extract claims
(declared structured data per investigator), preserve assumptions
(independent ledgers), detect incompatibilities (the F2/SAT/ sheaf engines
over the union of commitments), locate complementary structure (overlap
matrices / coherent lifts), retain alternatives (retention search),
generate the next discriminating question (the live-branch selector),
route and update (provider boundary), replayable receipts (the ledger).
A consensus score is not evidence of truth; the swarm's own coarse-graining
question ("which discussions are redundant") is exactly a
preservation-decision on the discussion graph.

## 8. Negative results (explicit)

1. Qubit MUB dephasing order effects are invisible at channel level (exact).
2. Z-dephasing commutes with amplitude damping (exact).
3. Purity/entropy carry no obstruction signal on our fixtures.
4. The "quantum" search advantage is classical better pruning; stated as such.
5. Answer entropy is a bad acquisition heuristic; even posterior information
   gain only *aligns* with exact elimination under dyadic likelihoods.
6. Nothing in this engine establishes contextuality of any LLM; the
   order-sensitivity experiments run on scripted replay providers, and
   classical order-dependent causal models remain unfalsified.

## 9. Unresolved mathematical questions

* When does a *non-classical* coarse-grainer admit exact preservation for a
  non-diagonal protected observable? (The Heisenberg criterion is necessary
  and sufficient in principle; the constructive solve is only implemented
  for the classical/diagonal case.)
* Is there an epistemic analogue of *relevant* versus *irrelevant*
  operators (not just observables) — i.e. a marginal-preserving dynamics,
  not just a static marginal?
* ABK-style linear-feasibility joint-distribution search for order effects
  beyond 2x2 answer spaces.
* The historical 1024-dimensional semantic geometry: recovery deferred by
  design (sparse/low-rank path taken first, per the mission's section 16).
* A certified-exact channel arithmetic (the historical
  `ExactKrausChannel` owner) — our exact verdicts come from discrete
  solvers instead; unifying the two exactness paths is open.

---

## 10. Final table

| Mathematical mechanism | Existing owner | New development | Reasoning capability | Evidence | Remaining obstruction |
|---|---|---|---|---|---|
| Kraus channels, f64 refusal boundary | `omega_engines/src/quantum/quantum_channel.rs` (historical) | bitwise-exact admission + composed/adjoint channels | translations between presentations with an exactness boundary | channel tests (refusal, exact TP) | certified exact channel arithmetic for irrational Kraus |
| Density validation, Uhlmann fidelity, entropy/purity | historical `density.rs`, `density_diagnostics.rs` | DB-sqrt fidelity; evidence/prior split; zero-evidence refusal | state-level representation without fabricated priors | density tests (7) | Bures geometry unimplemented |
| Ordered-hash prompt density (structural fingerprint) | historical `prompt_density.rs` | adopted as fingerprint-only boundary | capture binding, dedup; semantics excluded by design | SOURCE_MAP row; no semantic claim | semantic intake requires IR/structured providers (OE-OBL-03/04) |
| Heisenberg defect + uniform residual | none recovered (new) | `coarse::observable_defect`, `uniform_residual` | exact "is this distinction forgettable" decision, worst-case residual | bitwise-zero defect test; 1/sqrt2 test | constructive solve only for classical/diagonal case |
| Relevance witness + lift obligation | Aleph-IR surviving rule (ANA-667) | `coarse::solve_preservation_diagonal` witness pairs | renormalization that knows what it must restore | triangle engine receipts | general (non-diagonal) observables |
| Fixed points of abstraction | historical LGGR/solvers (AC-04-02 fixpoint) | `coarse::iterate_fixed_point` with step receipts | "effective theory" of a resolved question | engine fixed-point verdict (exact zeros) | no non-commutative flow dynamics yet |
| Holonomy classification (4 classes) | `code/rust/math/holonomy` (historical, reviewed) | bundle taxonomy incl. invisible-phase and attribution | separating rotation / phase / forgetting / identification | 4 exact bundle tests | curved presentations beyond flat loops |
| Coherent lift + derived phases | historical ℓ1→ℓ2 investigations (referenced) | `argument.rs` with dyadic exact experiments | interference as justified shared structure | lift tests (1/2 vs 1; phase 1→1/2) | calibrated phases from real transport data |
| Order divergence Δ_AB + classical-first testing | none recovered (new) | `prompt.rs` + set-model check + noise separation | prompt order as a measurable, classically-testable signature | 0.134 / 0.066 / 0.375; exact zeros | no live LLM runs (OE-OBL-03) |
| Exact SAT cores | `omega_solvers/solver_sat_*` (historical) | brute-force + greedy core | incompatible commitments located exactly | triangle core [0..5] | scale beyond 20 vars |
| F2 affine cohomology certificate | `omega_solvers/solver_cohomology_*`, ANA-002 (historical) | dual-cocycle certificate with one-line verification | local-green/global-red witnessed exactly | certificate [0,1,2] verified | non-affine support sets need sheaf/ABK machinery |
| Finite sheaf gluing | `solver_cohomology_sheaf`, AC-03-01 (historical) | exhaustive global-section search | local compatibility without global compatibility | triangle sheaf test | probabilistic (non-possibilistic) models |
| KCBS contextuality witness | `code/rust/math/mub` (historical, listed) | explicit pentagon with exact classical bound | disagreement as structure, not noise | quantum 2.2360679 vs classical 2 (1e-9) | no KS sets beyond the pentagon |
| Retention search with receipts | historical everett.rs/multipath (principle) | signature-domination pruning + receipts | preserving unique alternatives until evidence eliminates | bench: 200/200 vs 0/200 (stressed) | no adversarial utility model |
| Next-question acquisition | none recovered (new) | 3 policies + exact expected-calls rollout | asking the question that separates explanations | 1.5 vs 4 calls; forced complexity-increasing question | 2-step lookahead beyond greedy |
| Replay provider + ledger | historical replay discipline (AC-04-11) | offline provider, JSONL receipts, digests | fully testable engine without model calls | determinism tests; 95 green tests | live adapter with credential boundary |
| Gauge invariance of cycle parity, and block-spin erasure | historical `cohomological.rs` and `orbit_reduction.rs` (reconstructed, not pasted) | `sign`: exact GF(2); refusal past 6 vertices or 12 edges | a gauge keeps a frustrated cycle; a block-spin step can erase it | sign tests; `run_sign_cycle` | one triangle leaves the fermion sign problem open (OE-OBL-07) |
| Lean compact principles | Aleph/AnomalonCosmos Lean estate (method) | 3 theorems, machine-checked | parity obstruction, C5 bound, non-commutativity | receipts/lean_check.txt (exit 0, propext only) | channel-theoretic theorems need Mathlib-scale effort |

## 11. Principal discoveries (concise account)

1. **The renormalization question has an exact decision procedure.** The
   Heisenberg defect turns "may I forget this distinction?" into a linear
   solve (classical case) with a witness on failure, and a worst-case
   residual given by a single eigenvalue (Rayleigh-Ritz). The Aleph-IR
   "surviving rule" and the channel calculus are the same mathematics seen
   from two sides.
2. **The best question can be forced, not scored.** In the triangle, every
   variable-commitment leaves the system inconsistent; only
   constraint-relaxation questions produce live branches. The engine
   derives the next question from the obstruction structure, and the chosen
   question *increases* represented complexity — exactly the mission's
   conjecture, now a receipted run.
3. **Order effects have an exact classical null model.** Two mutually
   unbiased qubit questions commute at channel level (an exact negative
   result); visible order structure requires partial overlap or
   non-unitality. This gives the first honest boundary for "the order of
   questions changes the mathematics available": it is measurable
   (Delta_AB), noise-robust, and classically testable before any
   contextuality language is allowed.
4. **The l^1 -> l^2 lift is conditionally valuable and controllable.** The
   Hilbert lift of a classical mixture adds exactly the interference of
   shared structure; it is redundant for diagonal questions, decisive for
   coupling questions, and erased by dephasing. Phases must come from
   declared transport — and then they matter (1 -> 1/2).
5. **Diagnostics predict nothing; witnesses decide everything.** Purity and
   entropy carry no obstruction signal; the F2 certificate, the SAT core
   and the relevance witness are one-line verifiable and sufficient to run
   the whole loop. The historical authority discipline survives contact
   with a working engine.

## 12. Gauge parity and block-spin erasure

The signed-graph question sits on the same preservation seam as the
Heisenberg defect. A vertex gauge

`s'_uv = s_uv XOR g_u XOR g_v`

leaves the parity of every closed walk unchanged. On the frustrated
triangle that parity is 1 for all 8 gauges. A block-spin map forgets
edges inside a block. It emits a coarse sign only when each pair of
blocks carries a single crossing sign. Mixed crossing signs erase the
protected cycles and choose no replacement sign. Merging two vertices
of the triangle deletes the odd cycle: the coarse walk has two hops,
and the fine parity is 1, so the protected query has no coarse image.

The same triangle has 2 orbits of edge signings under the vertex gauge
group of order 8. The count is the number of canonical signings, and it
is accepted only when Burnside's count agrees. A graph with more than 6
vertices or more than 12 edges is refused. A missing edge is an error.

`src/sign.rs` reconstructs the gauge and cycle-flux behaviour in the
historical `cohomological.rs`, together with the orbit count the reviews
asked to verify. The historical `orbit_reduction.rs` copy was removed with
`code/rust/historical`. It stays unwired. The finite category laws and a
refusing Kan calculation live in `src/omega_engine_v0`. Presheaves and the
unread compiler stay outside this crate (OE-OBL-07).
A checked triangle leaves the fermion sign problem open.
