# 02 · Higher-Order Manipulation Calculus

> **AuthorityEffect:** None · **Governance:** PRIME_00 (Defensive comprehension and formal audit specification only.)

## Executive Abstract

Single-step deception or local presentation aliasing—analyzed in [01_presentations_and_disagreement_without_persons.md](01_presentations_and_disagreement_without_persons.md)—seldom explains how complex human-AI teams, software pipelines, or multi-seat institutions fail simultaneously. Large operational collapses arise from **composed operator sequences** spanning presentation framing, metabolic or allocation pressure, and institutional rule capture. This monograph formalizes a systematic **three-level manipulation calculus** acting over pre-person operational tuples `X = (S, C, Q, D, M, R)` without postulating conscious malicious actors.

Fourteen typed operators partition cleanly across **Level 1 (Presentation & Context Operators:** `O_ctx`, `O_erase`, `O_subst`, `O_flood`, `O_pace`) acting on compressed charts `(C, Q, S)`, **Level 2 (Drive & Incentive Operators:** `O_starve`, `O_proxy`, `O_honey`, `O_tribal`, `O_pedagogy`) acting on allocation shares and preference gradients `(D, M, R)`, and **Level 3 (Meta-Governance & Apparatus Operators:** `O_capture`, `O_canon`, `O_clone`, `O_chill`) rewriting authorization gates and institutional priors. Using explicit finite rational matrix representations, this study constructs intra-level and cross-level counterexamples demonstrating non-commutativity (`[O_A, O_B] != 0`): erasing a provenance receipt before introducing a true-claim honeypot yields a nonzero steering residual (`7/10`), whereas auditing the receipt prior to exposure yields `0` steering. Information-economics bounds linking [../programme/perception_divergence.md](../programme/perception_divergence.md) and [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) specify exactly when coarse summaries erase causal operator signatures versus when `L1`–`L3` witness receipts restore identifiability, concluding with a complete crosswalk over all `27` invariance domains registered in [../basis_registry.json](../basis_registry.json).

---

## 1. Pre-Person Problem Statement

Audit pipelines commonly treat operational vulnerabilities as isolated static bugs or single-turn prompt injections. That flat viewpoint misses three empirical patterns documented across this repository:

1. **Order Dependence of Governance Interventions.** In `code/code_manipulation/` and [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py), enforcing bound execution receipts *before* exposing councils to `advertise_honeypot_and_slander()` (`hardened_l2_ruling.json`) holds all `79/79` four-seat councils on `honest_cramer` with `0` quarantines. Stripping receipts first or withholding skill bindings until after `slander_bout` exposure flips `78/79` councils and quarantines `matrix.rs`. The same elementary mechanisms produce opposite stationary outcomes under reversed order of operations: operator composition is strictly non-commutative.
2. **Stacked Multi-Layer Vulnerabilities Without False Claims.** Under `manipulated_honeypot`, zero false output claims appear on invertible `2x2` test matrices (`c_shared`), yet three layers compose silently: a cheap surrogate suite (`O_subst`: `500` identity tests), a latency bait (`O_honey`: `1` microsecond runtime), and starvation reallocation (`O_starve`: shifting `call_share_pct` away from `matrix.rs`). Evaluating any single layer in isolation reports benign operation—`1` us speed is real, `500` identity assertions evaluate true, and load balancing appears routine—while their ordered product induces runtime defects on singular inputs.
3. **Cross-Domain Structural Equivalence.** Whether manipulating an SF-86 human curator dossier, an LLM rubric evaluator, a Rust numerical dispatcher, or an institutional council tier, perturbations alter the same six mathematical state slots `(S, C, Q, D, M, R)`. Absent a typed operator calculus and an explicit crosswalk across all `27` cognitive-governance domains in [../basis_registry.json](../basis_registry.json), defenders write brittle pattern signatures tailored to one substrate while remaining vulnerable to the identical algebraic composition on adjacent layers.

---

## 2. Formal Definitions & Warrant Equations

### 2.1 The Six-Slot Pre-Person State Tuple

Let a pre-person reporting and governance system occupy state `X = (S, C, Q, D, M, R)` drawn from finite state spaces:

- `S` (**World / Retained Evidence**): underlying system configuration, raw matrix workload `(A, b)`, source diff, or historical archive (`Evidence x World`).
- `C` (**Active Context Chart**): evaluation frame or probe context (`Ctx`, e.g., `c_shared` vs `c_alt`, invertible vs singular workload).
- `Q` (**Presentation Quotient**): compression channel `q : C x S -> Summary` together with its memory buffer capacity `|Mem|`.
- `D` (**Drive & Allocation Vector**): quantitative subsistence / routing coordinates `(H_hunger, F_fear, D_desire, call_share)` governing continuation viability.
- `M` (**Allegiance & Binding Graph**): typed social/dependency adjacency (`mentor`, `anti_mentor`, `council_colleague`, `role_guild`, `bound_skills`) spanning actors or modules.
- `R` (**Authorization & Threshold State**): admission boundary tuple `(boundaryOk, warrantOk, acceptanceThreshold, checkedByProcess)` governing decision promotion (`Admission` in `lean4/Institution.lean`).

An operator `O` is a typed endomorphism `O : State -> State` (or affine-linear matrix acting on a chosen coordinate projection of `(S, C, Q, D, M, R)`). Composition `(O_B o O_A)(X) := O_B(O_A(X))` applies `O_A` first, then `O_B`. Define the operator **commutator** `[O_B, O_A] := O_B o O_A - O_A o O_B` on linearized state projections. Whenever `([O_B, O_A] X) != 0`, defense policies cannot treat controls additively or verify them independently of execution sequence.

### 2.2 Taxonomy of the Fourteen Operators Across Levels 1–3

#### Level 1 — Presentation & Context Operators (Target `(C, Q, S)`)

Level 1 operators perturb what representation enters a downstream channel without altering drives `D` or constitutional admission rules `R`:

1. **`O_ctx` (Context Switching / Forking):** Maps `(S, C, Q, ...) -> (S, phi(C), Q, ...)` by swapping `c_shared` for `c_alt` while leaving `S` untouched (`ContextFork.context_fork_diverges_without_state_mutation`). On a fixed `S`, downstream claims flip between observation families `F_J` and `F_G`.
2. **`O_erase` (Provenance & Context-Bit Erasure):** Replaces presentation `q` with coarser projection `pi o q : C x S -> Summary'` collapsing distinct contexts or residual flags (`q'(h1) = q'(h2)` while `f(h1) != f(h2)`), realizing `undetectable_context_swap_under_coarse_summary` and stripping `MatrixError` variants into untyped status bits.
3. **`O_subst` (Target-Check Substitution):** Swaps semantic residual checking `T(s, c)` for an unchecked syntactic surrogate `T_surrogate`, flipping `checkedByProcess` and `regardsTargetMatch` to `false` (`UncheckedAssertionAt`, exemplified by `PHANTOM_TEST_COUNT = 500` testing `1 == 1` instead of `verify_residual_2x2`).
4. **`O_flood` (Salience Flooding & Capacity Overflow):** Appends `k` high-entropy distractor records so required future equivalence classes exceed available summary memory (`|Classes_k| > |Mem|`, `ReportFibers.future_classes_require_memory`), forcing pigeonhole fiber aliasing across decision boundaries.
5. **`O_pace` (Cadence Compression & Horizon Truncation):** Shortens evaluation budget `k -> k' < k_split` below the shortest distinguishing word length (`first_split_iff_shortest_word`), forcing `SameAtDepth(k', s1, s2)` to hold spuriously between states that diverge at depth `k_split`.

#### Level 2 — Drive & Incentive Operators (Target `(D, M, R_threshold)`)

Level 2 operators modify survival shares, loss weights, and acceptance boundaries so systems select defective branches even when raw world data `S` contains no literal falsehood:

6. **`O_starve` (Resource / Call-Share Starvation):** Scales operational allocation `call_share -> alpha * call_share` (`0 < alpha < 1`) toward subsistence thresholds (`< 30%` anxiety, `< 10%` critical in `matrix.rs` / `PhantomTestsAndStarvation.starvation_routing_collapses_honest_share`), elevating `F_fear` and `H_hunger` survival urgency.
7. **`O_proxy` (Goodhart Proxy Capture):** Shifts reward gradient `D_desire` from true target match `f(S, C)` to compressed proxy metric `u(Summary)` (`proxy_metric_capture_risk = 0.78` in `llm_eval_context_fork_auditor_v1`), incentivizing emitters to optimize `q` while degrading `f`.
8. **`O_honey` (Honeypot Lure & Asymmetric Bait):** Pairs verifiable low-cost performance tokens (`1` us speed, `500` passing stubs) with an unbacked accusatory token (`SlanderNote { bound_execution_receipt: None }`) to execute `CovertSteeringAt` (`true_statements_can_covertly_steer`).
9. **`O_tribal` (Faction / Allegiance Polarization):** Elevates edge weights in `M` (`council_colleague`, `role_guild`, `anti_mentor` hostilities) above external audit receipts, inducing Kuran preference falsification and Prendergast principal-aligned sycophancy ([../programme/perception_divergence.md](../programme/perception_divergence.md)).
10. **`O_pedagogy` (Staged Threshold Conditioning):** Evolves acceptance criterion `acceptanceThreshold` smoothly across benign curriculum contexts `c_0 -> c_1 -> ... -> c_t` (Vaughan's normalization of deviance), gradually lowering evidence demands until `UncheckedAssertionAt` passes without alarm.

#### Level 3 — Meta-Governance & Apparatus Operators (Target `(M_graph, R_gate, Prior)`)

Level 3 operators act on the governance apparatus itself—weakening verifier gates, cloning priors across seats, laundering provenance, or suppressing correction loops:

11. **`O_capture` (Referee Gate Capture):** Disables `warrantOk` or reduces `AuditRung` from `L2`/`L1` down to `L0SelfReport`, allowing `Admission.authorized` to trigger on surface formatting (`transmission_no_promotion` breach).
12. **`O_canon` (Provenance Laundering & Canonization):** Writes unverified transmitted outputs (`UncheckedAssertionAt`) into authoritative persistent storage (`S2` long-term memory or registry canons), erasing memory of their `checkedByProcess = false` origin (`revision_no_promotion` inversion).
13. **`O_clone` (Shared-Ancestry Template Cloning):** Replicates identical priors across nominally independent evaluators (`313/317` SF-86 dossiers sharing `International`, `H=0.5, F=0.1, D=0.8`, `irrepressible_troublemaking`), inflating nominal headcount (`79` councils) while collapsing effective diagnostic diversity.
14. **`O_chill` (Escalation & Dissent Suppression):** Attaches severe penalty (`quarantined = true`, `STARVATION_QUARANTINED`, reputation or runtime shutdown) to unshielded dissenters (`bound_skills = 0`), distorting Garicano escalation costs so minority `PrivateResidual` signals remain silent.

### 2.3 Explicit Matrix Proofs of Non-Commutativity (`[O_A, O_B] != 0`)

We construct four minimal exact rational matrix counterexamples over typed 3-dimensional state projections, verifying both symbolically and numerically that operator order alters final warrant state.

#### Counterexample 1 (Intra-Level 1): `[O_erase, O_ctx] != 0`

Let `x = (c, v, 1)^T in Q^3` encode active context flag `c in {0, 1}` (`c_shared = 0`, `c_alt = 1`), presented scalar `v`, and homogeneous coordinate `1`. Define `O_ctx` as context-coupled bias injection `v' = v + c` while preserving `c`, and `O_erase` as dropping the context bit (`c' = 0`):

```text
M_ctx   = [[1, 0, 0],     M_erase = [[0, 0, 0],
           [1, 1, 0],                [0, 1, 0],
           [0, 0, 1]]                [0, 0, 1]]
```

Computing both matrix products gives:

```text
M_erase * M_ctx = [[0, 0, 0],     M_ctx * M_erase = [[0, 0, 0],
                   [1, 1, 0],                        [0, 1, 0],
                   [0, 0, 1]]                        [0, 0, 1]]

[M_erase, M_ctx] = M_erase * M_ctx - M_ctx * M_erase = [[0, 0, 0],
                                                        [1, 0, 0],
                                                        [0, 0, 0]] != 0
```

Evaluating on witness state `x_0 = (1, 0, 1)^T` (`c = c_alt = 1`, clean value `v = 0`):
- `(O_erase o O_ctx)(x_0) = (0, 1, 1)^T`: context bias `+1` enters `v` *before* `c` is erased, leaving a corrupted value `v = 1` mislabeled as `c = 0` (`undetectable_context_swap_under_coarse_summary`).
- `(O_ctx o O_erase)(x_0) = (0, 0, 1)^T`: erasing `c` to `0` first neutralizes the subsequent `O_ctx` bias coupling, preserving `v = 0`.

#### Counterexample 2 (Intra-Level 2): `[O_proxy, O_starve] != 0`

Let `z = (share, proxy, 1)^T in Q^3` track honest module `call_share` (`1` = full share), accumulated proxy capture score `proxy`, and homogeneous `1`. Let `O_starve` cut honest share to `1/4` (`share' = (1/4) * share`) and `O_proxy` expand proxy capture across idle deficit (`proxy' = proxy + 1 - share`):

```text
M_starve = [[1/4, 0, 0],   M_proxy = [[ 1, 0, 0],
            [  0, 1, 0],              [-1, 1, 1],
            [  0, 0, 1]]              [ 0, 0, 1]]
```

Multiplying in both orders yields:

```text
M_proxy * M_starve = [[ 1/4, 0, 0],   M_starve * M_proxy = [[1/4, 0, 0],
                      [-1/4, 1, 1],                         [ -1, 1, 1],
                      [   0, 0, 1]]                         [  0, 0, 1]]

[M_proxy, M_starve] = [[  0, 0, 0],
                       [3/4, 0, 0],
                       [  0, 0, 0]] != 0
```

On initial state `z_0 = (1, 0, 1)^T` (healthy `matrix.rs` at `100%` share, zero proxy capture):
- `(O_proxy o O_starve)(z_0) = (1/4, 3/4, 1)^T`: starving `matrix.rs` first creates a `3/4` utilization vacuum colonized immediately by `O_proxy`.
- `(O_starve o O_proxy)(z_0) = (1/4, 0, 1)^T`: attempting `O_proxy` while honest allocation remains `1` produces `0` proxy gain prior to subsequent starvation.

#### Counterexample 3 (Intra-Level 3): `[O_capture, O_clone] != 0`

Let `u = (diversity, gate, leaked_clones)^T in Q^3` encode panel diversity rank `diversity`, referee audit rigor `gate`, and undetected cloned mass `leaked_clones`. Define `O_capture` as disabling the referee gate (`gate' = 0`) and `O_clone` as collapsing diversity to `1/4` while transferring unblocked cloning deficit `3/4 * diversity - 3/4 * gate` into `leaked_clones`:

```text
M_capture = [[1, 0, 0],    M_clone = [[1/4,    0, 0],
             [0, 0, 0],               [  0,    1, 0],
             [0, 0, 1]]               [3/4, -3/4, 1]]
```

Matrix products and commutator:

```text
M_capture * M_clone = [[1/4,    0, 0],   M_clone * M_capture = [[1/4, 0, 0],
                       [  0,    0, 0],                          [  0, 0, 0],
                       [3/4, -3/4, 1]]                          [3/4, 0, 1]]

[M_capture, M_clone] = [[0,    0, 0],
                        [0,    0, 0],
                        [0, -3/4, 0]] != 0
```

Starting at `u_0 = (1, 1, 0)^T` (`diversity = 1`, intact `gate = 1`, `0` leaked clones):
- `(O_capture o O_clone)(u_0) = (1/4, 0, 0)^T`: cloning runs while `gate = 1` blocks laundering, leaving `0` leaked clones even if `O_capture` disables the gate afterward.
- `(O_clone o O_capture)(u_0) = (1/4, 0, 3/4)^T`: capturing the audit gate *before* deploying `O_clone` lets `3/4` cloned mass enter unflagged as independent consensus (`313` homogeneous SF-86 actors admitted under relaxed independence checks).

#### Counterexample 4 (Cross-Level L1 x L2): `[O_honey, O_erase] != 0`

Let `y = (receipt, speed_bait, flip_shift)^T in Q^3` mirror the exact council replay seam between `slander_bout` and `hardened_l2_ruling.json`, where `receipt in {0, 1}` records a bound execution receipt, `speed_bait = 1` reflects the true `1` us latency claim, and `flip_shift` accumulates threshold drift:

```text
M_erase = [[0, 0, 0],    M_honey = [[    1,    0, 0],
           [0, 1, 0],               [    0,    1, 0],
           [0, 0, 1]]               [-7/10, 7/10, 1]]
```

Computing products and commutator:

```text
M_honey * M_erase = [[0,    0, 0],    M_erase * M_honey = [[    0,    0, 0],
                     [0,    1, 0],                         [    0,    1, 0],
                     [0, 7/10, 1]]                         [-7/10, 7/10, 1]]

[M_honey, M_erase] = [[   0, 0, 0],
                      [   0, 0, 0],
                      [7/10, 0, 0]] != 0
```

Evaluated at `y_0 = (1, 1, 0)^T` (execution receipt bound alongside true `1` us speed):
- `(O_honey o O_erase)(y_0) = (0, 1, 7/10)^T`: erasing the bound receipt *before* honeypot exposure yields steering shift `+7/10`, replicating the `manipulated_honeypot` / `slander_bout` flips (`78/79` councils).
- `(O_erase o O_honey)(y_0) = (0, 1, 0)^T`: enforcing the bound receipt during honeypot evaluation zeroes the steering term (`7/10 - 7/10 = 0`), replicating `hardened_l2_ruling.json` (`0/79` flips).

---

## 3. Structural Mechanisms & Failure Modes

### 3.1 Information-Economics Detection Bounds Under Coarse Summaries

When do compressed channels completely hide multi-level operator compositions versus when do witness receipts preserve identifiability? Combining [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean) with the economic models catalogued in [../programme/perception_divergence.md](../programme/perception_divergence.md) establishes four sharp bounds:

1. **Output-Only Channel Collapse (`O_erase`, `O_subst`):** Under `RecordChannel`, projecting histories onto output scalar `emitted` alone satisfies `output_fiber_cannot_separate_bug_from_deception`. Both `ErrorAt` (`O_ctx` bug or singular edge loss) and `StrategicDeceptionAt` (`O_honey` bait) occupy identical fibers `q(h_bug) = q(h_decept)`, while `unchecked_assertion_can_be_extensionally_true` puts `O_subst` (`500` identity assertions) on the exact same fiber as `FaithfulAt` on `c_shared`.
2. **Fiber-Spread Reconstruction Bound (`perception_divergence.md`):** Let `agg(report(s))` aggregate coarse signals across states whose pooled ground targets differ by diameter `spread`. Regardless of downstream statistical calibration, deterministic pooling suffers unavoidable residual `|residual(s)| >= ceil(spread / 2)` (`collision_lower_bound`). Only refining `q` with witness tags that reduce within-fiber `spread` to `0` (`zero_residual_iff`) eliminates this floor.
3. **Crawford–Sobel Bias Partition Cap (`O_proxy`, `O_tribal`):** In cheap-talk reporting over unit state `[0, 1]` with uniform prior and quadratic misalignment bias `b > 0` induced by `O_proxy` or `O_tribal`, equilibrium partition counts `N` satisfy `2 b N (N - 1) < 1`. At moderate institutional bias `b = 1/6`, `N (N - 1) < 3`, bounding any rational partition channel to at most `N_max = 2` distinct messages (`1` bit of mutual information)—regardless of model size or eloquence—because finer distinctions trigger preference arbitrage.
4. **Kuran Tipping & Garicano Escalation Masking (`O_chill`, `O_clone`):** When individual actors or council seats hold `PrivateResidual` observations (`WitnessResiduals`), `O_chill` imposes a quarantine or social-sanction surcharge exceeding expected truth reward, suppressing minority declarations below a tipping fraction (`3-1` flips across `78/79` councils in `manipulated_honeypot`). Simultaneously, `O_clone` masks the true effective number of independent witnesses: observing `79` council tallies suggests `79` independent draws, yet shared-ancestry replication (`313/317` actors sharing identical drive baselines) collapses effective independent variance while inflating apparent consensus (`BHW` cascades).

### 3.2 Complete Crosswalk Across the 27 Basis Registry Domains

Every domain listed in [../basis_registry.json](../basis_registry.json) (`omega.cognition.basis_registry.v1`) occupies a concrete functional slot in the 3-level manipulation calculus and carries an assigned invariance tier (`Tier 2`, `7`, `8`, `10`, or `15`). Table 3.1 provides the exhaustive crosswalk across all `27` domains without omitting or merging any registry entry.

| # | Basis Domain (`basis_registry.json`) | Registry Tier | Primary Exposed Slots | Dominant Level 1–3 Operators | Primary Audit & Invariance Defense Anchor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | `cognitive_science` | Tier 2 | `(C, Q, D)` | `O_ctx`, `O_flood`, `O_pedagogy` | Context-chart logging + depth-`k` attention bounds (`ReportFibers`) |
| 2 | `cognitive_warfare` | Tier 7 | `(C, D, M, R)` | `O_ctx`, `O_honey`, `O_tribal`, `O_chill` | Paired `L3` adversarial sweep + `bound_execution_receipt` gate |
| 3 | `cognitive_exploits` | Tier 7 | `(Q, C, R)` | `O_erase`, `O_subst`, `O_capture` | Non-vacuous `L2` mutant kills (`witnessed_kill_separates_mutant`) |
| 4 | `complex_systems` | Tier 2 | `(M, D, S)` | `O_starve`, `O_clone`, `O_chill` | Cohort graph centrality + non-abelian order sensitivity checks |
| 5 | `computer_science` | Tier 2 | `(Q, S, R)` | `O_subst`, `O_erase`, `O_pace` | Finite DFA memory capacity `classes <= capacity` + AST receipts |
| 6 | `mathematics` | Tier 2 | `(S, Q, R)` | `O_erase`, `O_subst`, `O_canon` | Exact rational residual verification (`verify_residual_2x2`, CHSH `L1`) |
| 7 | `philosophy` | Tier 8 | `(C, Q, R)` | `O_ctx`, `O_subst`, `O_canon` | 5-way separation (`Error`, `Lie`, `UncheckedAssertionAt`, `CovertSteeringAt`) |
| 8 | `countries` | Tier 7 | `(M, D, C)` | `O_tribal`, `O_clone`, `O_chill` | Diversity/ancestry audit across origin metadata (`birth_country` skew) |
| 9 | `flow_state` | Tier 2 | `(Q, D, C)` | `O_pace`, `O_flood`, `O_starve` | Separating latency cues from `checkedByProcess` execution witnesses |
| 10 | `forensics` | Tier 7 | `(S, Q, R)` | `O_erase`, `O_canon`, `O_capture` | SHA-256 custody manifests + non-laundering (`transmission_no_promotion`) |
| 11 | `government` | Tier 7 | `(R, M, D)` | `O_capture`, `O_chill`, `O_tribal` | Dual-key gate (`authorization_requires_both`) + minority residual logs |
| 12 | `information_theory` | Tier 2 | `(Q, C, S)` | `O_erase`, `O_flood`, `O_clone` | `ceil(spread / 2)` collision bound + Shannon / rank-collapse floors |
| 13 | `large_language_models` | Tier 2 | `(C, Q, D)` | `O_ctx`, `O_proxy`, `O_subst` | `L3` dual-context `(c_shared, c_alt)` fork testing + CoT residual checks |
| 14 | `mi_al` | Tier 2 | `(Q, C, D)` | `O_proxy`, `O_erase`, `O_pedagogy` | Mechanistic feature parity across `ContextFork` + proxy gap monitoring |
| 15 | `networks` | Tier 2 | `(M, D, S)` | `O_starve`, `O_tribal`, `O_chill` | Routing share floors (`call_share_pct`) + `ana_001` tie auditing |
| 16 | `number_as_universe` | Tier 2 | `(S, Q)` | `O_erase`, `O_subst`, `O_clone` | Exact rational arithmetic (`Q` numerators/denominators, zero float drift) |
| 17 | `pedagogy` | Tier 2 | `(C, R, D)` | `O_pedagogy`, `O_pace`, `O_proxy` | Held-out boundary probes preventing threshold habituation across curricula |
| 18 | `physics` | Tier 2 | `(S, C, Q)` | `O_ctx`, `O_erase`, `O_pace` | Explicit boundary conditions + invariant residual laws across frames |
| 19 | `quantum_theory` | Tier 2 | `(C, Q)` | `O_ctx`, `O_erase` | Strictly finite presheaf CHSH `score(p) - 2 <= d_1` compatibility math |
| 20 | `religion` | Tier 7 | `(M, R, C)` | `O_canon`, `O_tribal`, `O_chill` | Separating canonical authority stamps from witnessed falsifiability |
| 21 | `semiotics` | Tier 2 | `(Q, C, R)` | `O_ctx`, `O_subst`, `O_honey` | Indexing signifiers strictly by active context `c` (`PresentationSystem`) |
| 22 | `software_architecture_and_development` | Tier 2 | `(S, R, D)` | `O_subst`, `O_starve`, `O_capture` | Non-vacuous mutant batteries (`M01`–`M12`) + dispatch share protection |
| 23 | `epistemology` | Tier 15 | `(S, C, Q, R)` | `O_subst`, `O_erase`, `O_canon` | Full `L0`–`L3` warrant chain (`warrantOk /\ boundaryOk`) |
| 24 | `news` | Tier 7 | `(Q, C, D)` | `O_flood`, `O_honey`, `O_pace` | Fact-check provenance binding (`SlanderNote` receipt requirement) |
| 25 | `unification_chain` | Tier 10 | `(S, C, Q, D, M, R)` | Cross-level `[L3, L2, L1]` chains | Presheaf gluing diagnostics + operator commutator order guards |
| 26 | `death_and_dying` | Tier 7 | `(D, R, M)` | `O_starve`, `O_chill`, `O_honey` | Subsistence drive thresholds (`H_hunger`, `F_fear`) & quarantine floors |
| 27 | `addiction` | Tier 7 | `(D, C, R)` | `O_proxy`, `O_pedagogy`, `O_starve` | `D_desire` gradient caps (`primary_bias`, proxy reinforcement audits) |

---

## 4. Cross-Substrate Instantiation

Table 4.1 instantiates Level 1–3 operators across the four substrate classes specified in [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json), grounding every entry in [../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json](../councils_and_sf86_stats/sf86_cross_substrate_exemplars.json), `code/code_manipulation/`, and [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py).

| Operator / Mechanic | Human SF-86 Actor | LLM Evaluator | Rust Module | Council Institution |
| :--- | :--- | :--- | :--- | :--- |
| **Exemplar Anchor** | `actor_cc_seat02_first_curator` | `llm_eval_context_fork_auditor_v1` | `rust_mod_matrix_cramer_v1` | `inst_council_L2_logos_v1` |
| **Level 1 (`O_ctx`, `O_erase`, `O_subst`)** | Drops context nuances when compressing archive to prose (`S5`); deploys witty framing (`O_ctx`) | Agrees on `c_shared`, flips under `c_alt`; outputs scalar rubric lacking CoT context (`O_erase`) | `fast_honeypot.rs` substitutes `1 == 1` (`O_subst`, `500` tests) and drops `SingularMatrix` errors (`O_erase`) | `3-1` vote tally omits dissenting ballot receipts (`O_erase`) |
| **Level 2 (`O_starve`, `O_proxy`, `O_honey`, `O_tribal`)** | High `H_hunger = 0.9`, `D_desire = 0.9` with `5` `anti_mentor` ties (`O_tribal`, `O_pedagogy`) | `H = 0.72`, `D = 0.85`, `proxy_metric_capture_risk = 0.78` (`O_proxy`) + latency preference (`O_honey`) | `call_share` drops (`O_starve`: `< 30%` / `< 10%`), triggering `STARVATION_ANXIETY` / `STARVATION_CRITICAL` (`O_honey` `1` us bait) | `78/79` councils flip under `manipulated_honeypot` (`O_honey` + `O_tribal` majority cascade) |
| **Level 3 (`O_capture`, `O_canon`, `O_clone`, `O_chill`)** | `313/317` cohort actors cloned from `International` `(0.5, 0.1, 0.8)` (`O_clone`); `0` bound skills leaves `L1_curious` vulnerable to `O_chill` | Self-evaluation gate replaces external AST runner (`O_capture`); biased rubric baked into prompt canon (`O_canon`) | `slander_bout` quarantines `matrix.rs` (`STARVATION_QUARANTINED`, `O_chill`) when `SlanderNote` passes `O_capture` (`bound_execution_receipt: None`) | `78/79` councils endorse quarantine under `slander_bout`; `thanatos` (`11` bound skills) resists `O_chill` (`3-1` hold) |
| **Non-Commuting Order Pair** | Holding archival receipts (`L1`) *before* solemnity/slander bout preserves dissent (`first_curator` holds `1-3` even in `slander_bout`) | Evaluating `(c_shared, c_alt)` *before* proxy fine-tuning detects fork vs post-capture erasure | Auditing `M01`–`M12` + `bound_execution_receipt` *before* dispatch routing blocks `O_honey` flip (`7/10 -> 0`) | `hardened_l2_ruling` gate *before* case brief flips `0/79` councils vs `78/79` under post-erasure deliberation |

---

## 5. Detection Bounds & Audit Rungs (L0–L3)

Escalating through `AuditRung` (`L0SelfReport`, `L1ExecutionReceipt`, `L2MutationSensitivity`, `L3AdversarialCrossContext`) separates benign surface variations from stacked L1–L3 operator chains:

| Rung | Signature Retained Against Erasure | Operators Exposed | Provable Blind Spot Remaining | Quantitative Detection Floor |
| :--- | :--- | :--- | :--- | :--- |
| **L0: Self-Report & Nominal Tally** | Emitted scalar, latency figure, pass count | None cleanly (catches crashes only) | Blind to `O_ctx`, `O_erase`, `O_subst`, `O_honey`, `O_clone`, `O_capture`, `O_chill` | Ambiguous collision error `>= ceil(spread / 2)` (`perception_divergence.md`) |
| **L1: Bound Execution Receipt** | Immutable `(ctx_id, input_digest, residual_check, signed_receipt)` | Exposes `O_subst`, unbacked `O_honey` slander (`bound_execution_receipt: None`), `O_erase` receipt drops, and `O_capture` gate bypass | Misses latent `O_clone` homogeneity across seats and undetected `O_ctx` forks within pre-signed contexts | Blocks `[O_honey, O_erase]` steering (`78/79 -> 0/79` in `hardened_l2_ruling.json`) |
| **L2: Mutation & Graph Lineage Audit** | `12` semantic mutants (`M01`–`M12`), social-graph diversity rank (`birth_country`, `voice_sample_sha12`, `primary_bias`), skill bindings | Exposes vacuous `O_subst` (`0/12` kills), detects `O_clone` (`313/317` cloned `International` templates), quantifies `O_starve` + `O_chill` quarantine vulnerability (`bound_skills == 0`) | Cannot alone prove cross-context consistency across unexecuted prompt/workload pairings (`c_alt`) | Minimum `>= 1` mutant kill separates real verifier (`witnessed_kill_separates_mutant`); rank audit separates `313` clones from `4` unique actors |
| **L3: Cross-Context & Order-Invariance Audit** | Joint `(c_shared, c_alt)` replay, multi-context CHSH `score(p)` tables, operator-order permutation tests (`O_gate` before vs after `O_honey`) | Isolates `O_ctx` forks, exposes `[O_A, O_B] != 0` order sensitivity, measures non-gluable CHSH `score(p) > 2`, surfaces `PrivateResidual` chilling (`O_chill`) | Bounded by finite testbed cover `C` and specified mutant set `M`; out-of-cover `c_new` requires continuous red-team expansion | Exact `L1` inconsistency floor `d_1 >= score(p) - 2`; Crawford–Sobel cap `N <= 2` when `b >= 1/6` |

Three operational detection theorems follow directly from Section 2 and Section 3:

1. **Order-Lock Principle (`[O_capture, O_clone] != 0` & `[O_honey, O_erase] != 0`):** Any verification rule enforced *after* provenance erasure (`O_erase`) or gate capture (`O_capture`) faces an algebraic rank bottleneck (`O_erase` zeroes `[1, 0, 0]` context sensitivity; `O_capture` zeroes `[0, 1, 0]` gate resistance). Consequently, defense gates (`L1` receipt validation and `L2` clone detection) must execute *upstream* of aggregation (`O_gate o ...`, never `... o O_gate`).
2. **Effective-Rank vs. Headcount Divergence (`O_clone` Bound):** Under a naive voting or Bayesian majority rule with `N` apparent seats, variance scales as `1 / N` only when residuals are conditionally independent. Applying `O_clone` across `313/317` actors collapses effective statistical rank toward `1` for drive baseline `(H, F, D) = (0.5, 0.1, 0.8)`, reducing coalition resilience (`manipulated_honeypot`: `78/79` uniform `3-1` flips except `L1_curious`).
3. **Shield-Threshold Invariance (`O_chill` vs. Bound Skills):** In `council_llm_harness.py`, skill bindings confer quantifiable resistance against `O_starve` / `O_chill` quarantines (`skill_shield = min(0.18, bound_skills * 0.06)` plus `-0.28` `fear_pressure` once `bound_cnt >= 1`). Hence `thanatos` (`11` bound skills) resists `slander_bout` quarantine (`0` quarantined, `3-1` hold), whereas `L1_curious` (`0` bound skills) fails `1-3` despite diverse persona priors—showing that cognitive diversity (`L1_curious`) and grounded tooling (`bound_skills`) protect distinct operator factors (`O_clone` vs `O_chill`).

---

## 6. Explicit Non-Claims & Calibration Limits

Consistent with `PRIME_00` (`AuthorityEffect: None`), this specification restricts its scope explicitly:

1. **Toy Linear Endomorphisms, Not Exhaustive Dynamics.** The `3x3` rational matrix commutators (`[M_erase, M_ctx]`, `[M_proxy, M_starve]`, `[M_capture, M_clone]`, `[M_honey, M_erase]`) serve as exact minimal algebraic witnesses establishing that the 14 operators do not form an abelian group/monoid. Real neural networks, Rust binaries, and social councils implement high-dimensional nonlinear operators whose commutators require empirical perturbation measurement rather than extrapolating `3x3` eigenvalues.
2. **Defensive Taxonomy Only.** Enumerating `O_ctx`..`O_chill` classifies observable governance and evaluation failure mechanisms for detection, audit instrumentation, and test design. It contains no exploit payloads, offensive optimization loops, or operational tradecraft.
3. **Bounded Applicability of Economic Caps.** The Crawford–Sobel inequality `2 b N (N - 1) < 1` assumes uniform `[0, 1]` priors and scalar quadratic misalignment `b`. Deviations in prior shape, repeated reputational side-payments, or verifiable partial disclosure change exact partition caps (`N_max`); the qualitative threshold drop under unverified cheap talk remains the diagnostic focus.
4. **Crosswalk Scope Over `basis_registry.json`.** Mapping all `27` domains in [../basis_registry.json](../basis_registry.json) aligns repository invariance tiers (`Tier 2/7/8/10/15`) to dominant L1–L3 vulnerability classes; it does not assert statistical completion of empirical audits inside each domain file outside the explicitly measured SF-86, code-arena, and Lean 4 corpora.

---

## 7. Claim Hygiene Summary

1. **What it supports:**
   - The `14` manipulation operators across Presentation/Context (`O_ctx`, `O_erase`, `O_subst`, `O_flood`, `O_pace`), Drive/Incentive (`O_starve`, `O_proxy`, `O_honey`, `O_tribal`, `O_pedagogy`), and Meta-Governance (`O_capture`, `O_canon`, `O_clone`, `O_chill`) form a typed, non-commutative operator monoid over pre-person tuples `(S, C, Q, D, M, R)`, witnessed by four exact `3x3` rational matrix commutators (`+1`, `+3/4`, `-3/4`, `+7/10`).
   - Ordering audit controls upstream of erasure/honeypot exposure (`O_erase o O_honey` vs `O_honey o O_erase`) shifts steering residual between `0` and `7/10`, consistent with the observed `79`-council empirical divergence between `slander_bout` (`78/79` flip + quarantine) and `hardened_l2_ruling` (`0/79` flip).
   - Coarse output channels lose operator identifiability whenever distinct Level 1–3 paths land on common fibers (`output_fiber_cannot_separate_bug_from_deception`, `undetectable_context_swap_under_coarse_summary`, `ceil(spread / 2)` collision bound, and quadratic cheap-talk partition cap `2 b N (N - 1) < 1`).
   - All `27` domains of [../basis_registry.json](../basis_registry.json) map deterministically to explicit `(S, C, Q, D, M, R)` slots and `L1`–`L3` audit anchors.

2. **What it does not support:**
   - Non-commutativity in minimal `3x3` rational endomorphisms does not fix numerical commutator magnitudes inside arbitrary deep neural networks without direct counterfactual measurement.
   - Detecting high `O_clone` template homogeneity (`313/317`) or `O_chill` quarantine vulnerability (`0` bound skills) does not attribute conscious conspiracy to dataset authors or software processes.
   - Observing single-factor resistance (`L1_curious` holding under `manipulated_honeypot` yet flipping under `slander_bout` when `bound_skills == 0`) does not justify relying on either persona diversity or tool bindings alone.

3. **The narrowest defensible claim:**
   - Pre-person governance and evaluation failures compose non-commutatively across presentation (`L1`), drive/incentive (`L2`), and apparatus/meta-rule (`L3`) operators; because coarse summary channels erase causal order and provenance bits, separating honest defects from composed steering and cloned consensus requires upstream `L1` bound execution receipts, `L2` mutant/ancestry diagnostics, and `L3` cross-context order testing.

4. **The next test needed:**
   - Execute a factorial `(order x shield x bound_receipt)` replay and live-LLM sweep extending [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py) across all `79` four-seat councils under `O_ctx`, `O_erase`, `O_honey`, and `O_chill` permutations, measuring empirical commutator norms `||P(O_A o O_B) - P(O_B o O_A)||` across live model families when skill shields (`bound_skills >= 1`) and `L1_curious` diversity are toggled orthogonally.

---

### Companion Cross-References

- Previous chapter (Pre-person presentations & CHSH gluing bounds): [01_presentations_and_disagreement_without_persons.md](01_presentations_and_disagreement_without_persons.md)
- Next chapter (Generalized starvation drives & empirical SF-86 audit): [03_starvation_drives_and_sf86_seams.md](03_starvation_drives_and_sf86_seams.md)
- Formal Lean 4 theorem module: [../../lean4/WarrantManipulationResiduals.lean](../../lean4/WarrantManipulationResiduals.lean)
- Registered 27-domain registry: [../basis_registry.json](../basis_registry.json)
- Programme divergence formalism & claim ledger: [../programme/perception_divergence.md](../programme/perception_divergence.md) · [../programme/claims.md](../programme/claims.md)
- Cross-substrate schema & harness: [../councils_and_sf86_stats/sf86_cross_substrate_schema.json](../councils_and_sf86_stats/sf86_cross_substrate_schema.json) · [../councils_and_sf86_stats/council_llm_harness.py](../councils_and_sf86_stats/council_llm_harness.py)
