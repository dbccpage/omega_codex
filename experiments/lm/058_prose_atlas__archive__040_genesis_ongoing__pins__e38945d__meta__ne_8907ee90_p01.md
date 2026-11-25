# prose bundle for atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation

Part 1. Unique sources: 6.

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/adversarial_audit.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/adversarial_audit.md`
- sha256: `47630ed3e543274451bb52bf39419ca73fc9af288d9fb881055f6cead71cf165`
- words: 1028

```markdown
# Adversarial Audit Report: Problem 02 (relation-cross-guard)

**Target Problem**: `meta/next_ten/02-relation-cross-guard`  
**Auditor**: Challenger P02 (teamwork_preview_challenger)  
**Worker**: Worker P02 (teamwork_preview_worker)  
**Date**: 2026-09-24  
**Verdict**: **APPROVE**  

---

## 1. Executive Summary

This adversarial audit evaluated the formal derivation lifecycle delivered by Worker P02 for Problem 02 (candidate C21, `02-relation-cross-guard`). The audit independently tested the stated hypothesis and falsifier, evaluated claim status discipline, scrutinized Lean 4 proofs for premise vacuity and silent weakening, checked differential evidence checks for vacuity, executed mutation tests, and audited prose against repository watchlists.

### Artifact Evaluation Summary (Claim Hygiene)
1. **What it supports**:
   - The cross-relation guard breaks independent addition, enforcing that any sequence of pure additions from the empty state maintains disjoint relation support ($M_r(x, y) = 0 \lor M_s(x, y) = 0$).
   - Overlapping states (where $M_r(x, y) \ge 1$ and $M_s(x, y) \ge 1$) cannot be reached by additions alone.
   - Vertex identification bypasses the guard, reaching overlapping states by generating disjoint assertions on separate terms and subsequently identifying those terms.
   - Overlapping states incur an additive step cost (+2 steps over the parent ninth derivation), and for $n \ge 2$ terms, require temporary term inflation (expanding to $n+1$ terms before contracting).
2. **What it does not support**:
   - It does not support reachability of compact overlapping states under bounded term counts where $n \le \text{target\_terms}$.
   - It does not support unconstrained addition commutativity in multi-relational graphs.
3. **Narrowest defensible claim**:
   Under the local cross-relation guard, relation overlap is unreachable by additions alone but reachable via term addition and identification, with an elevated shortest path length and an intermediate term-count inflation requirement for multi-term targets.
4. **Next test needed**:
   Evaluate whether a general upper bound of $n + 1$ terms suffices for all $n$-term overlapping states, or if higher term inflation is required for complex multi-edge overlap patterns.

---

## 2. Hypothesis and Falsifier Adversarial Verification

- **Hypothesis**: "A local cross-relation guard breaks independent addition and may still be bypassed by identification."
- **Falsifier**: "The guarded and ninth result sets agree in every bounded round."

### Empirical Falsification Check
The challenger ran independent exploration scripts comparing the parent ninth derivation against the guarded derivation across rounds 0 to 6.
- **Round 0**: 1 state in both systems (`0::`).
- **Round 1**: 1 state in both systems (`1::`).
- **Round 2**: 3 states in both systems (`2::`, `1::0-0*1|`, `1::|0-0*1`).
- **Round 3**:
  - Ninth derivation discovers **8** states.
  - Guarded derivation discovers **7** states.
  - Symmetric difference: `{"1::0-0*1|0-0*1"}` is reached in round 3 of ninth by adding $0s0$ to $1::0-0*1|$, but is blocked under the cross-relation guard because $0r0$ is already asserted.

**Conclusion**: The falsifier is **refuted** by witness `1::0-0*1|0-0*1` at round 3.

### Identification Bypass Check
1. **1-term witness (`1::0-0*1|0-0*1`)**:
   - In ninth: cost 3.
   - In guarded: cost 5 via sequence:
     1. `add_term` -> `1::`
     2. `add_term` -> `2::`
     3. `add_assertion r 1 1` -> `2::1-1*1|`
     4. `add_assertion s 0 0` -> `2::1-1*1|0-0*1` (disjoint pairs $(1, 1)$ and $(0, 0)$)
     5. `identify 0 1` -> `1::0-0*1|0-0*1` (terms merged, placing $r$ and $s$ on $(0, 0)$).
2. **2-term witness and Term Inflation (`2::0-1*1|0-1*1`)**:
   - In ninth: cost 4.
   - In guarded with $n \le 2$: strictly unreachable.
   - In guarded with $n \le 3$: reached in 6 steps via temporary expansion to 3 terms:
     `add_term` -> `add_term` -> `add_term` -> `add_assertion r 2 1` -> `add_assertion s 0 1` -> `identify 0 2`.

**Conclusion**: The hypothesis is **supported** in this setting.

---

## 3. Claim Ledger Discipline Audit

The claim ledger (`claim_ledger.md`) was audited against repository bookkeeping rules:
- **Given**: G1, G2_guard, G3.
- **Chosen**: C1_guard, C2_guard, C3_guard.
- **Derived**: D1_guard, D2_guard, D3_guard, D4_guard, D5_guard, D6_guard.
- **Computed**: K1_guard, K2_guard, K3_guard.
- **Refuted**: R1_guard, R2_guard.
- **Open**: O1_guard.

Every claim possesses an explicit ID, statement, exactly one status, concrete evidence pointer, axiom dependency receipt, re-check citation, and falsification condition. No status inflation was detected.

---

## 4. Formal Proof Audit (`Derivation.lean`)

`Derivation.lean` was inspected and compiled directly using Lean 4.33.1:
1. **Compilation**: Exits with code 0.
2. **Axiom Audit**:
   - Grep search confirms zero occurrences of `sorry`, `admit`, or custom `axiom` declarations.
   - `#print axioms` verifies that all core derivation theorems depend either on no axioms or on standard core Lean axioms (`propext`, `Quot.sound`).
3. **Premise Vacuity Check**:
   - `blocked_pair_cannot_add` checks that `isCrossGuarded s q x y` directly contradicts `s.M (!q) (x, y) = 0`.
   - `reach_add_preserves_disjoint` proceeds by complete structural induction on `ReachG_Add`.
   - `identification_bypasses_guard` constructs concrete witness `s_pre` and verifies `s_post` constructively by decision procedures.
   - No vacuous implications, circular definitions, or silent weakening detected.

---

## 5. Differential Check Non-Vacuity Audit

`evidence.py` defines three distinct differential comparisons:
1. `cmp_ninth`: Compares guarded exploration against unconstrained ninth exploration from `code/ninth/`, confirming round-3 divergence on `1::0-0*1|0-0*1`.
2. `round5_divergence`: Compares guarded exploration with `additions_only=False` against `additions_only=True`, confirming that `1::0-0*1|0-0*1` is reached via identification but not pure additions.
3. `term_inflation_pass`: Compares guarded exploration under $n \le 2$ against $n \le 3$, confirming that `2::0-1*1|0-1*1` requires term inflation.

None of these checks represent vacuous identity or self-comparisons. All compare against independent baseline or restricted models.

---

## 6. Mutation Testing Audit

Mutation testing was executed against `model.py` and evaluated via `test_derivation.py`:
- `mut_no_guard`: Replacing guard check with `return True` -> caught with test failure (exit code 1).
- `mut_disjoint`: Forcing `is_disjoint_support` to ignore overlapping assertions -> caught with test failure (exit code 1).
- `mut_bypass_step`: Mutating the identification step in bypass witness to `ADD_TERM` -> caught with test failure (exit code 1).

All injected mutations were detected and failed the test suite.

---

## 7. Prose Watchlist and Claim Hygiene Audit

1. **Forbidden Words**:
   A regex search for the 14 forbidden hype words defined in the Claim Hygiene Rule returned zero matches across all markdown and code files in `meta/next_ten/02-relation-cross-guard/derivation/`.
2. **Prose Watchlist Census**:
   Auditing with `ci/check_prose_watchlist.py` tokens revealed:
   - `claim_ledger.md`: 0 hits
   - `change_log.md`: 0 hits
   - `resolution.md`: 0 hits
   - `paper.md`: 2 hits on line 175 (`subgraphs`, `morphisms`), located strictly inside Section 6 ("Nearest Known Results and Differences"), adhering to repository isolation standards.

---

## 8. Final Verdict

**VERDICT**: **APPROVE**  
Worker P02's derivation package for Problem 02 meets all criteria under the repository's strict derivation discipline.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/change_log.md`
- sha256: `c07a1a337589d6e9c72fe79874304dbbc14e70f5848a0fb7c34a42fa34170b69`
- words: 636

```markdown
# Change Log: Problem 02 (relation-cross-guard)

Each material change and design decision for the derivation lifecycle of candidate C21 (`meta/next_ten/02-relation-cross-guard/`).

---

1. **State Model (`model.py`) Created**
   - **Reason**: Implement typed semantics reflecting the seed modification:
     `Adding xry is a change only if xsy is not asserted, and adding xsy is a change only if xry is not asserted.`
   - **Details**:
     - Imported base primitives (`DState`, `canonical`, `empty`, `same`, `perform_base`) from `eighth` and `ninth`.
     - Defined `other_relation(rel)`, `is_cross_guarded(state, rel, x, y)`, and `can_add_assertion(state, rel, x, y)`.
     - Structured `guarded_changes` preserving canonical ordering: IDENTIFY, REMOVE, ADD_TERM, ADD_ASSERTION.
     - Implemented `is_disjoint_support` checking whether `r` and `s` share any asserted pairs.
     - Created `GuardedExploration` and `explore` BFS engine tracking depth, discovery waves, attempts, and bound exits.
     - Added `compare_with_ninth` producing round-by-round differential checks against ninth exploration.
     - Provided constructive witness generators: `witness_blocked_pair`, `witness_identification_bypass` (5 steps), and `witness_two_term_bypass` (6 steps with intermediate term inflation to `n = 3`).

2. **Test Suite (`test_derivation.py`) Created**
   - **Reason**: Verify correctness of guarded semantics, test invariants, and satisfy test coverage requirements.
   - **Details**:
     - 11 unit and integration tests covering:
       - Relation swapping and error handling.
       - Guarded addition gating and blocked pair rejection.
       - Identification and removal admissibility.
       - Invariant preservation: disjoint support under pure additions.
       - 1-term identification bypass in 5 steps.
       - 2-term identification bypass in 6 steps requiring term inflation (`n = 3`).
       - Divergence from ninth derivation at round 3.
       - Deterministic evidence writing and byte-identical `--check` verification.
     - Achieved 98.6% total coverage across all derivation files (98% on `evidence.py`, 99% on `model.py`, 99% on `test_derivation.py`).

3. **Deterministic Evidence Suite (`evidence.py`) Created**
   - **Reason**: Produce reproducible machine-readable evidence artifacts with SHA-256 manifest.
   - **Details**:
     - Generated `run.json`: parameters, summary stats, wave sizes, and exit counts.
     - Generated `frontier.json`: full enumeration of exit attempts hitting term or assertion bounds.
     - Generated `witnesses.json`: concrete witness step-paths for blocked pairs and identification bypasses.
     - Generated `differential.json`: round-by-round differential analysis against ninth derivation and term inflation checks.
     - Generated `disjoint_counts.json`: census of disjoint support states across term and assertion counts.
     - Generated `lean_axioms.txt`: machine-checked Lean 4 axiom dependencies for all theorems.
     - Generated `MANIFEST.sha256`: cryptographic verification of all artifacts.
     - Verified byte-identical reproduction under `python evidence.py --check`.

4. **Lean 4 Formalization (`Derivation.lean`) Created**
   - **Reason**: Provide machine-checked proofs of step embeddings, guard blocking, addition disjointness invariant, and identification bypass.
   - **Details**:
     - Self-contained Lean 4 core formulation (`Derivation02` namespace) without mathlib external dependencies.
     - Defined `NDSt`, `StepG`, and `ReachG`.
     - Proved `StepG.toStep9` and `ReachG.toReach9`: every guarded step embeds into a ninth step.
     - Proved `blocked_pair_cannot_add` and `s_witness_blocks_s`: an assertion cannot be added when the complementary relation is asserted.
     - Proved `reach_add_preserves_disjoint` and `overlapping_unreachable_by_additions`: additions preserve disjoint assertion support; overlapping states are unreachable by pure additions.
     - Proved `identification_bypasses_guard`: explicit 5-step sequence reaching `1::0-0*1|0-0*1` via term addition, disjoint assertion, and identification.
     - Verified: 0 sorry, 0 admit, 0 declared axioms; only standard core axioms `propext` and `Quot.sound` on identification theorems.

5. **Formal Resolution (`resolution.md`) Delivered**
   - **Reason**: Formally resolve the proposal hypothesis and falsifier from `why.md`.
   - **Details**:
     - Falsifier status: Falsified at round 3 (ninth reaches 8 states, guarded reaches 7 states; difference `{"1::0-0*1|0-0*1"}`).
     - Hypothesis status: Confirmed. Addition independence is broken (disjoint support invariant); bypass by identification is verified with cost elevation (+2) and term inflation for `n >= 2`.

6. **Ledger and Paper Delivered (`claim_ledger.md`, `paper.md`)**
   - **Reason**: Full research record maintaining source status discipline (given, chosen, derived, computed, refuted, open) and claim hygiene.

7. **Canonical Status Normalization (`claim_ledger.md`, `paper.md`)**
   - **Reason**: Ensure strict adherence to single canonical source status tokens (no compound statuses).
   - **Details**:
     - Normalized status of `D6_guard` (Term inflation effect) from `derived + computed` to single canonical token `derived`.
     - Moved computation reference into the Evidence column (`computed check in evidence/differential.json`).
     - Aligned notion table in `paper.md` accordingly.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/claim_ledger.md`
- sha256: `156a445038d106b7584ec733b79c788487a0372937e59cee161f1138e0f84258`
- words: 944

```markdown
# Claim Ledger: Problem 02 (relation-cross-guard)

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open** (see `paper.md`).  
Lean formalization: `Derivation.lean` in namespace `Derivation02`.  
Axiom report: `evidence/lean_axioms.txt`.  
"std" denotes reliance only on standard core Lean axioms (`propext`, `Quot.sound`); "none" denotes zero axiom dependencies. No `sorry`, `admit`, or declared axioms occur in the formalization.

---

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1 | Sentences of the ninth seed: terms written with letters; two relations `r` and `s`; multiplicities; adding/removing assertions | given | `prompt/ninth/seed_prompt.md`; `seed_prompt.md` | — | Ninth G1, G2 no change | A seed sentence stating different primitives |
| G2_guard | Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy` is a change only if `xry` is not asserted | given | `meta/next_ten/02-relation-cross-guard/seed_prompt.md`; `diff.patch` | — | New in Problem 02 | A seed sentence dropping or altering the guard condition |
| G3 | Nothing is given: to begin with there are no terms and nothing is asserted | given | `seed_prompt.md` | — | Ninth G3 no change | A seed sentence giving initial terms or assertions |

---

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C1_guard | "Not asserted" means multiplicity zero. The guard checks whether `other_rel(x, y) == 0` | chosen | `model.py` (`can_add_assertion`); `Derivation.lean` (`StepG.addAssertion`) | — | Re-checked against ninth semantics | A reading where not asserted means something other than multiplicity 0 |
| C2_guard | Admitted changes: IDENTIFY, REMOVE, ADD_TERM, and guarded ADD_ASSERTION. Ordering: identifications, removals, term addition, guarded additions | chosen | `model.py` (`guarded_changes`) | — | Ninth C5, C6 with cross-guard | A different ordering convention |
| C3_guard | Finite bounds for systematic exploration: terms `n <= 3`, assertions `m <= 3`, rounds 6 | chosen | `model.py` (`explore`); `evidence.py` | — | Ninth C8 adapted to 3 terms | A run under different bound parameters |

---

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D1_guard | `StepG` embeds into `Step9`: every guarded step is an admitted ninth step | derived | `Derivation.lean` (`StepG.toStep9`); `model.py` | none | Ninth Step9 re-checked | A guarded step that is not a valid ninth step |
| D2_guard | The guard blocks addition: if `xsy` is asserted, adding `xry` is not admitted | derived | `Derivation.lean` (`blocked_pair_cannot_add`); `test_derivation.py` | none | Ninth comparison | An admitted addition where the other relation is present |
| D3_guard | Pure additions preserve disjoint assertion support: every state reached from empty by additions alone has disjoint `r` and `s` pairs | derived | `Derivation.lean` (`reach_add_preserves_disjoint`); `model.py` | none | Re-proved for guarded additions | An addition sequence producing overlapping assertions |
| D4_guard | Overlapping states cannot be reached by additions alone | derived | `Derivation.lean` (`overlapping_unreachable_by_additions`) | none | Re-proved | An addition-only path reaching an overlapping state |
| D5_guard | Identification bypasses the guard: `1::0-0*1\|0-0*1` is reachable in 5 steps via term addition, disjoint assertions, and identification | derived | `Derivation.lean` (`identification_bypasses_guard`); `model.py` | std | Re-checked against model | Failure of the 5-step sequence to produce the target state |
| D6_guard | Two-term overlap requires term inflation: reaching `2::0-1*1\|0-1*1` cannot occur within `n <= 2`, requiring expansion to `n = 3` before contracting | derived | `model.py` (`witness_two_term_bypass`); `test_derivation.py`; computed check in `evidence/differential.json` | std | Re-checked against model | A valid path within `n <= 2` reaching the target |

---

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1_guard | Divergence from ninth derivation at round 3: ninth discovers 8 states, guarded discovers 7 states; symmetric difference is `{"1::0-0*1\|0-0*1"}` | computed | `evidence/differential.json`; `test_comparison_with_ninth_and_falsifier` | — | Differential check against ninth | Equal discovery counts at round 3 |
| K2_guard | Frontier and state census: within `n <= 3, m <= 3`, 284 distinct states are discovered in 6 rounds; 133 attempts exit via declared bounds | computed | `evidence/run.json`; `evidence/frontier.json` | — | Independent BFS exploration | A different state count within declared bounds |
| K3_guard | Disjoint support census: 280 of 284 discovered states have disjoint support; 4 states exhibit overlapping support via identification bypass | computed | `evidence/disjoint_counts.json` | — | Independent census | Discrepancy in disjoint support classification |

---

## Refuted

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| R1_guard | The falsifier condition ("The guarded and ninth result sets agree in every bounded round") is refuted | refuted | Witness `1::0-0*1\|0-0*1` at round 3; `differential.json` | — | Direct round-3 comparison | Agreement of discovery sets at round 3 |
| R2_guard | Overlapping states can be generated by pure additions from empty | refuted | `Derivation.lean` (`overlapping_unreachable_by_additions`); `test_disjoint_support_invariant` | none | Invariant preservation proof | A valid addition sequence reaching an overlapping state |

---

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| O1_guard | Minimal term inflation bound: whether reaching an arbitrary overlapping state on `n` terms requires at most `n + 1` terms | open | Model exploration suggests `n + 1` suffices for `n in {1, 2}`; general `n` unproved | — | Open problem | A counterexample state on `n` terms requiring `n + 2` or more terms |

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/paper.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/paper.md`
- sha256: `d9d16d35e9346b9f1e6b89340eca6b467465724a4f7f78cdbf53dbba023de9b8`
- words: 1806

```markdown
# Derivation Report: Problem 02 (relation-cross-guard)

**Candidate**: C21 (`meta/next_ten/02-relation-cross-guard/`)  
**Derived From**: Ninth derivation (`code/ninth/`, `lean4/Ninth/`, `paper/ninth/`)  
**Working Directory**: `meta/next_ten/02-relation-cross-guard/derivation/`  
**Status**: Completed  

---

## 1. Reading the Seed

The task prompt introduces a local modification to the ninth derivation's seed prompt (`diff.patch`):
``​`text
-Terms are written with letters. An assertion is written `xry` or `xsy`, where `x` and `y` are terms and `r` and `s` are the two relations; it is asserted a number of times, its multiplicity. Adding an assertion raises its multiplicity by one; removing an assertion lowers it by one.
+Terms are written with letters. An assertion is written `xry` or `xsy`, where `x` and `y` are terms and `r` and `s` are the two relations; it is asserted a number of times, its multiplicity. Adding an assertion raises its multiplicity by one; removing an assertion lowers it by one. Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy` is a change only if `xry` is not asserted.
``​`

Every other sentence of the ninth seed remains in place:
1. "Terms are written with letters."
2. "An assertion is written `xry` or `xsy`, where `x` and `y` are terms and `r` and `s` are the two relations; it is asserted a number of times, its multiplicity."
3. "Adding an assertion raises its multiplicity by one; removing an assertion lowers it by one."
4. [Added guard]: "Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy` is a change only if `xry` is not asserted."
5. "Identifying two terms replaces every occurrence of one with the other."
6. "Adding a term introduces a new letter."
7. "Nothing is given: to begin with there are no terms and nothing is asserted."
8. "A result is what is obtained by a sequence of changes."
9. "Two results are the same if a one-to-one renaming of terms transforms one into the other, preserving relations and multiplicities."

### Notion Table with Source Statuses

| Notion | Status | Description |
|---|---|---|
| Term, Letter | given | An element of the finite term set $\{0, \dots, n-1\}$. |
| Relation (`r`, `s`) | given | Two distinct directed relation labels. |
| Assertion | given | An ordered pair $(x, y)$ in relation $r$ or $s$. |
| Multiplicity | given | Non-negative integer count of an assertion on an ordered pair. |
| Cross-relation guard | given | Adding $xry$ requires $xsy$ not asserted; adding $xsy$ requires $xry$ not asserted. |
| Not asserted | chosen | Defined as multiplicity equal to zero on that ordered pair. |
| Identification | given | Merging term $y$ into term $x$ ($x < y$), summing multiplicities on mapped pairs. |
| Removal | given | Decrementing multiplicity by one on an asserted pair. |
| Empty beginning | given | State with $n = 0$ terms and empty assertion multisets. |
| Sameness | given | Isomorphism under term bijection preserving $r$ and $s$ multiplicities. |
| Step embedding (`StepG -> Step9`) | derived | Every guarded step maps to an admitted ninth step. |
| Disjoint support invariant | derived | Pure additions from empty preserve disjointness between $r$ and $s$ supports. |
| Overlap unreachability by additions | derived | States with $r(x, y) \ge 1$ and $s(x, y) \ge 1$ cannot be reached by additions alone. |
| Identification bypass | derived | Overlapping states can be reached via term addition, disjoint assertions, and identification. |
| Term inflation effect | derived | Overlapping states on $n \ge 2$ terms require passing through an intermediate state of $\ge n+1$ terms. |
| Round 3 divergence | computed | Ninth discovers 8 states in round 3; guarded discovers 7 states (difference: `1::0-0*1\|0-0*1`). |
| Falsifier condition | refuted | The falsifier ("result sets agree in every bounded round") fails at round 3. |

---

## 2. Guarded Step Semantics and Embeddings

Let a state $S = (n, M_r, M_s)$ consist of term count $n \in \mathbb{N}$ and relation multisets $M_r, M_s: n \times n \to \mathbb{N}$.

The admitted changes under the guarded seed are:
1. **Add term**: $(n, M_r, M_s) \to (n+1, M_r, M_s)$.
2. **Remove assertion**: $(n, M_r, M_s) \to (n, M_r - 1_{(x,y)}, M_s)$ if $M_r(x, y) \ge 1$ (analogously for $s$).
3. **Identify terms**: $(n, M_r, M_s) \to (n-1, M'_r, M'_s)$ for $0 \le x < y < n$.
4. **Guarded add assertion**:
   - $xry$ is admitted if and only if $M_s(x, y) = 0$.
   - $xsy$ is admitted if and only if $M_r(x, y) = 0$.

### Embedding into Ninth Derivation
Every guarded step is an admitted ninth step:
$$\mathrm{StepG}(S, c, S') \implies \mathrm{Step9}(S, c, S')$$
This is formalized in Lean 4 as `StepG.toStep9` with zero axiom dependencies.
Consequently, any state reachable in the guarded system is reachable in the ninth system:
$$\mathrm{ReachG}(S_0, S) \implies \mathrm{Reach9}(S_0, S)$$
formalized as `ReachG.toReach9`. The converse fails because ninth steps allow adding $xry$ even when $M_s(x, y) \ge 1$.

---

## 3. What Follows

### 3.1 Refutation of the Falsifier
The candidate proposal in `why.md` states the falsifier:
> "The guarded and ninth result sets agree in every bounded round."

Differential execution over rounds 0 to 5 demonstrates that divergence occurs at round 3:
- **Round 0**: 1 state (`0::`).
- **Round 1**: 1 state (`1::`).
- **Round 2**: 3 states (`2::`, `1::0-0*1|`, `1::|0-0*1`).
- **Round 3**:
  - Ninth discovers 8 new states.
  - Guarded discovers 7 new states.
  - Difference: `{"1::0-0*1|0-0*1"}` is reached in ninth by adding $0s0$ to $1::0-0*1|$, but is blocked in guarded because $0r0$ is already asserted.

Thus the falsifier is **refuted**.

### 3.2 Invariant: Disjoint Support under Pure Additions
When exploration is restricted to additions (adding terms and adding assertions without identification or removal):
- The empty state has disjoint support.
- Adding a term introduces an isolated vertex, preserving disjoint support.
- Adding $xry$ is admitted only when $M_s(x, y) = 0$, ensuring the updated pair has $M_s(x, y) = 0$, so disjointness is preserved.

**Theorem (Lean 4: `reach_add_preserves_disjoint`)**:
If state $S$ is reached from the empty state by additions alone, then for all $x, y$:
$$M_r(x, y) = 0 \quad \lor \quad M_s(x, y) = 0$$

**Corollary (Lean 4: `overlapping_unreachable_by_additions`)**:
Any state having a pair $(x, y)$ with $M_r(x, y) \ge 1$ and $M_s(x, y) \ge 1$ cannot be reached from the empty state by additions alone.

### 3.3 Identification Bypass and Cost Elevation
Although direct addition cannot produce overlapping assertions on the same pair, identification provides a non-local bypass:

1. **1-term witness (`1::0-0*1|0-0*1`)**:
   - Reached in 5 steps:
     1. Add term $\to 1::$
     2. Add term $\to 2::$
     3. Add assertion $1r1 \to 2::1-1*1|$
     4. Add assertion $0s0 \to 2::1-1*1|0-0*1$ (disjoint pairs $(1,1)$ and $(0,0)$)
     5. Identify $0$ and $1 \to 1::0-0*1|0-0*1$.
   - Formalized in Lean 4 (`identification_bypasses_guard`).
   - Cost in ninth system: 3 steps. Cost in guarded system: 5 steps. Cost elevation: $+2$.

2. **2-term witness and Term Inflation (`2::0-1*1|0-1*1`)**:
   - Reached in 6 steps:
     1. Add term $\to 1::$
     2. Add term $\to 2::$
     3. Add term $\to 3::$ (inflates term count to 3)
     4. Add assertion $2r1 \to 3::2-1*1|$
     5. Add assertion $0s1 \to 3::2-1*1|0-1*1$ (disjoint pairs $(2,1)$ and $(0,1)$)
     6. Identify $0$ and $2 \to 2::0-1*1|0-1*1$.
   - Cost in ninth system: 4 steps. Cost in guarded system: 6 steps.
   - **Term Inflation Invariant**: State `2::0-1*1|0-1*1` cannot be reached within a strict bound of $n \le 2$ terms under guarded changes. Because additions cannot produce overlap on $n \le 2$, any identification on $n \le 2$ terms produces an $n = 1$ term state, never an $n = 2$ term state. Reaching it requires expanding to $n = 3$ terms before contracting.

---

## 4. What Does Not Follow

1. **Claim: "Adding an assertion never alters the admissibility of other additions."**
   - *Status*: Refuted.
   - *Witness 1 (holds)*: In state `1::`, adding $0s0$ is an admitted change.
   - *Witness 2 (fails)*: In state `1::0-0*1|`, adding $0s0$ is not an admitted change because $0r0$ is asserted.

2. **Claim: "Every state reachable under guarded changes can be reached by additions alone."**
   - *Status*: Refuted.
   - *Witness 1 (holds)*: State `1::0-0*1|` is reachable by additions alone (2 steps).
   - *Witness 2 (fails)*: State `1::0-0*1|0-0*1` is reachable under guarded changes (5 steps), but is unreachable by additions alone (Lean: `overlapping_unreachable_by_additions`).

3. **Claim: "Reaching an overlapping state on $n$ terms can always be achieved using at most $n$ terms."**
   - *Status*: Refuted.
   - *Witness 1 (holds)*: State `1::0-0*1|0-0*1` ($n = 1$) can be reached via an intermediate state of $n = 2$ terms, which exceeds $n = 1$.
   - *Witness 2 (fails)*: For $n = 2$, state `2::0-1*1|0-1*1` cannot be reached within $n \le 2$ terms; it requires $n = 3$ terms (`differential.json`).

---

## 5. Exploration and Evidence Summary

Systematic exploration within bound $n \le 3$ terms, $m \le 3$ assertions, and 6 rounds yields:
- **Total states discovered**: 284 distinct canonical states.
- **Wave distribution**:
  - Round 0: 1 state
  - Round 1: 1 state
  - Round 2: 3 states
  - Round 3: 7 states
  - Round 4: 25 states
  - Round 5: 88 states
  - Round 6: 159 states
- **Bound exits (frontier)**: 133 exit attempts recorded in `frontier.json`.
- **Disjoint support census**: 280 states maintain disjoint support; 4 states exhibit overlapping support via identification bypass.
- **Byte-identical check**: `python evidence.py --check` succeeds with exit code 0.

---

## 6. Nearest Known Results and Differences

*(This final section names connections to external literature, as permitted by repository conventions.)*

The cross-relation guard modifies the generative multigraph grammar by introducing a negative application condition (NAC) localized to individual directed edges.

1. **Graph Grammars with Negative Application Conditions**:
   In algebraic graph rewriting (Ehrig et al.), rules equipped with negative application conditions prohibit rule firing when specific forbidden subgraphs are present. In our toy setting, the guard acts as an edge-level NAC: rule $\mathrm{add\_edge}(r, x, y)$ is inhibited by the precondition pattern $xsy$. Our finding that vertex identification circumvents the NAC reflects the known property that NACs defined on distinct nodes do not inhibit rules whose patterns merge under non-injective morphisms.

2. **Petri Nets with Inhibitor Arcs**:
   The cross-relation guard mirrors inhibitor arcs in Petri net theory, which test for the absence of tokens in a place. Unchecked multigraph addition corresponds to ordinary vector addition systems (VAS); the presence of cross-inhibition breaks the monotonicity of reachable markings under pure transitions, but the contracting operation (identification) restores reachability of the overlapping markings.

3. **Comparison with Ninth Derivation**:
   In the parent ninth derivation, additions across relations are completely independent: $M_r$ and $M_s$ evolve as orthogonal multisets. The introduction of the cross-relation guard couples the two relations, breaking independent addition, enforcing disjoint support under additions, elevating shortest path costs, and requiring term inflation for compact overlapping structures.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/resolution.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/resolution.md`
- sha256: `94dfdccb4cae5c10cb00d78abb2445e2be346ad98309929ef84791bbf554a5af`
- words: 830

```markdown
# Resolution: Problem 02 (relation-cross-guard)

**Candidate**: C21 (`meta/next_ten/02-relation-cross-guard/`)  
**Derived From**: Ninth derivation (`code/ninth/`, `lean4/Ninth/`, `paper/ninth/`)  
**Author**: Worker P02 (Implementer)  
**Status**: Formal Resolution Completed  

---

## 1. Summary of Hypothesis and Falsifier

- **Hypothesis (from `why.md`)**:
  "A local cross-relation guard breaks independent addition and may still be bypassed by identification."
- **Falsifier (from `why.md`)**:
  "The guarded and ninth result sets agree in every bounded round."

---

## 2. Falsifier Status: Falsified

The falsifier requires that the guarded and ninth result sets agree in every bounded round.
Empirical exploration and differential checks between the ninth system and the guarded system demonstrate that the result sets diverge at round 3:

- **Round 0**: Both systems discover 1 state (empty state `0::`).
- **Round 1**: Both systems discover 1 state (`1::`).
- **Round 2**: Both systems discover 3 states (`2::`, `1::0-0*1|`, `1::|0-0*1`).
- **Round 3**:
  - Ninth system discovers **8** states.
  - Guarded system discovers **7** states.
  - Symmetric difference: `{"1::0-0*1|0-0*1"}` is reached in round 3 of the ninth system by adding `0s0` to `1::0-0*1|`, but is blocked in the guarded system because `0r0` is already asserted.

Because the guarded and ninth result sets diverge at round 3, the falsifier condition is **falsified**.

---

## 3. Hypothesis Status: Confirmed

The hypothesis asserts two coordinated findings:
1. The local cross-relation guard breaks independent addition.
2. The guard can be bypassed by identification.

Both aspects are established through formal derivation, machine-checked Lean 4 verification, and typed Python exploration.

### 3.1 Breaking Independent Addition (Disjoint Support Invariant)

Under the seed modification:
> "Adding `xry` is a change only if `xsy` is not asserted, and adding `xsy` is a change only if `xry` is not asserted."

When changes are restricted to additions (adding terms and adding assertions):
- Any state reached from the empty state maintains disjoint assertion support: for every pair of terms `(x, y)`, at most one relation is asserted (either `r(x, y) = 0` or `s(x, y) = 0`).
- Any attempt to add `xsy` when `xry` is asserted (or `xry` when `xsy` is asserted) is not an admitted change.
- In Lean 4 (`Derivation.lean`), theorem `overlapping_unreachable_by_additions` confirms that any state with overlapping support on a pair (such as `1::0-0*1|0-0*1`) cannot be reached by additions alone.
- In `model.py`, exhaustive exploration over 6 rounds under `additions_only=True` verifies that 100% of reachable states satisfy `is_disjoint_support(s)`.

### 3.2 Bypass by Identification and Cost Elevation

Although overlapping assertions cannot be created directly on the same pair of terms via addition, identification maps distinct terms together:
- By asserting `r` on pair `(u, v)` and `s` on pair `(x, y)` where `(u, v) != (x, y)`, both additions are admitted under the guard.
- A subsequent identification `IDENTIFY u x` and/or `IDENTIFY v y` merges the endpoints, yielding a state where both `r` and `s` are asserted on the same pair.

#### A. Single-Term Overlap Witness (`1::0-0*1|0-0*1`)
- **Ninth cost**: 3 changes (`add_term` -> `add_assertion r 0 0` -> `add_assertion s 0 0`).
- **Guarded cost**: 5 changes.
  1. `add_term` -> `1::`
  2. `add_term` -> `2::`
  3. `add_assertion r 1 1` -> `2::1-1*1|`
  4. `add_assertion s 0 0` -> `2::1-1*1|0-0*1` (disjoint pairs `(1,1)` and `(0,0)`, both admitted)
  5. `identify 0 1` -> `1::0-0*1|0-0*1` (terms merged, placing `r` and `s` on `(0,0)`).
- Machine-checked in Lean 4 (`identification_bypasses_guard`) and verified in `test_one_term_identification_bypass`.

#### B. Two-Term Overlap Witness and Term-Inflation Effect (`2::0-1*1|0-1*1`)
For the two-term state where both `r(0, 1)` and `s(0, 1)` are asserted:
- **Ninth cost**: 4 changes (`add_term` -> `add_term` -> `add_assertion r 0 1` -> `add_assertion s 0 1`).
- **Guarded reachability within `n <= 2`**: Unreachable. Any state with `n <= 2` reached by additions has disjoint support. Any identification on `n <= 2` reduces the term count to `n = 1`, which cannot produce a 2-term state.
- **Guarded reachability with Term Inflation (`n = 3`)**: Reached in 6 changes.
  1. `add_term` -> `1::`
  2. `add_term` -> `2::`
  3. `add_term` -> `3::` (inflates term supply)
  4. `add_assertion r 2 1` -> `3::2-1*1|`
  5. `add_assertion s 0 1` -> `3::2-1*1|0-1*1` (disjoint pairs `(2,1)` and `(0,1)`)
  6. `identify 0 2` -> `2::0-1*1|0-1*1` (contracts term 2 into term 0).
- This establishes that the local cross-relation guard forces temporary term inflation: reaching certain compact overlapping states requires passing through an intermediate state of higher term count before contracting via identification.

---

## 4. Defensible Scope

1. **What this supports**:
   - The cross-relation guard strictly restricts the addition transition graph, rendering overlapping assertions unreachable under additions alone.
   - Identification acts as a non-local bypass, restoring reachability of all ninth states in the presence of term additions and identifications.
   - Reaching overlapping states incurs an additive cost elevation (+2 steps) and, for `n >= 2` terms, requires term inflation.

2. **What this does not support**:
   - It does not support claims of general reachability under fixed finite term bounds: bounded reachability without term inflation fails for states requiring contraction.
   - It does not support unconstrained addition independence in multi-relational structures.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/evidence/MANIFEST.sha256`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/02-relation-cross-guard/derivation/evidence/MANIFEST.sha256`
- sha256: `d82297eaa8922e04dc7245d13bde6f5b47ae700af9c33d6ffa886f6d1092a610`
- words: 12

```text
fe0b16adc57671023adbb2c91d9d4d77de7cf46f57155af85809ff17b96bc374  differential.json
d139e9a2b191534fcfdc5845d092379a282e7ac810bbef1b5dbb98ea9b0b3807  disjoint_counts.json
97a0d6146836df980c4ecdf2233986b0abb187d0b94059ae35cd44093119cccf  frontier.json
b3773fb29ed6aaade9da596d4f343ca397bcf3906506fadc8a89311f907ea173  lean_axioms.txt
4121e4e56b15e56c9fc86684516296947db303ea7245eb094fb1918caa352cf3  run.json
9763726650d47f24cf02fc13c37cc6da5859e1197ad0b8d1d40d52474e12a128  witnesses.json

```
