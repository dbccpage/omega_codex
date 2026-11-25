# prose bundle for atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation

Part 1. Unique sources: 4.

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/change_log.md`
- sha256: `e06e3fc7f0dad2ceb25499b5f79b59c75ff545cc7aa8aca6f2297486aa4ef3b6`
- words: 221

```markdown
# Change Log: Problem 04 (Written Refusal)

1. **Initialization**:
   - Received Problem 04 assignment (`meta/next_ten/04-written-refusal`) under parent derivation `twentyfirst`.
   - Recorded dispatch and established persistent memory in `.agents/teamwork/worker_p04/DISPATCH.md` and `BRIEFING.md`.

2. **Model Implementation (`model.py`)**:
   - Implemented literal written state representation with `same_written`.
   - Formalized refusal semantics: `refused` detects loops; `refusal_result` ensures under the declared definitions identity invariance ($s \mapsto s$).
   - Implemented `explore_written_refusal` with exact wave generation, refusal tracking, and frontier exit logging.
   - Formulated independent census calculations ($2^{n(n-1)}$ for FREE; multiplier of 2 for ANCHORED $n \ge 2$).
   - Added differential comparison harnesses against Eighteenth and Twentyfirst.

3. **Test Suite (`test_derivation.py`)**:
   - Implemented 11 comprehensive unit and integration tests.
   - Verified branch coverage of 97.26% across the derivation package (exceeding the 95% floor).
   - Validated orbit-stabilizer theorem, census matches, and round-by-round closure equivalence.

4. **Evidence Generation (`evidence.py`)**:
   - Created deterministic evidence pipeline generating `evidence/summary.json` and `evidence/MANIFEST.sha256`.
   - Verified byte-identical regeneration with `python evidence.py --check`.

5. **Lean 4 Formalization (`Derivation.lean`)**:
   - Proved `written_step_preserves_legal`, `refusal_invariant`, `identify_given_refused`, and `adding_self_loop_refused`.
   - Constructed concrete, certified splitting witnesses (`freeW1 ≠ freeW2`, `anchoredW1 ≠ anchoredW2`).
   - Verified zero use of `sorry`, `admit`, or non-standard axioms.

6. **Documentation and Scientific Artifacts**:
   - Authored `paper.md` following claim hygiene standards.
   - Formulated `claim_ledger.md` mapping claims to statuses and proof evidence.
   - Documented the refutation of the core hypothesis in `resolution.md`.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/claim_ledger.md`
- sha256: `33d925177a11f76f17f4bd6263455cef8a364c135e4d227b8eb70f1acc1f8427`
- words: 455

```markdown
# Claim Ledger: Problem 04 (Written Refusal)

Status vocabulary: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**.

| ID | Statement | Status | Evidence | Axioms | What would falsify it | Re-check |
|---|---|---|---|---|---|---|
| C04-1 | Seed edit: "Two results that differ only in how their terms are written are different results." | given | `meta/next_ten/04-written-refusal/seed_prompt.md` | — | A seed sentence stating that different writings are the same result | — |
| C04-2 | An obstructed change asserts some `xrx`, is refused, and changes nothing. | derived | `Derivation.lean` (`refusal_invariant`), `model.py` (`refused`, `refusal_result`) | std | A refused change altering the state representation | Verified: outcome is identical to starting state |
| C04-3 | Identifying `a` with `b` in what is given is refused and not performed. | derived | `Derivation.lean` (`identify_given_refused`) | std | Existence of a `Step` from `givenA` to `givenA.identify 0 1` | Inherited from Twentyfirst `identify_given_refused` |
| C04-4 | Adding a self-loop `xrx` to any legal state is always refused. | derived | `Derivation.lean` (`adding_self_loop_refused`) | std | A valid `Step` adding `(x, x)` | Derived from base `adding_xrx_always_obstructed` |
| C04-5 | Written refusal exploration reaches exactly 69 FREE states and 137 ANCHORED states within bound 3. | computed | `evidence/summary.json`, `test_derivation.py` | — | Exploration finding fewer or more states within bound | Certified by independent census formula $2^{n(n-1)}$ |
| C04-6 | The written refusal closure matches the Eighteenth closure wave-by-wave and state-by-state at every round. | computed | `evidence/summary.json` (`all_eighteenth_closures_match`), `test_derivation.py` | — | Any state present in one closure and absent in the other, or reached at a different round | Re-checked across all 4 configurations |
| C04-7 | Canonical renaming projects the written refusal closure onto the Twentyfirst quotient closure. | computed | `evidence/summary.json` (`all_twentyfirst_quotients_match`), `test_derivation.py` | — | A projected state not in Twentyfirst, or a Twentyfirst state unreached | Verified: 69 maps to 20; 137 maps to 109 |
| C04-8 | Written identity strictly refines the quotient: multiple written states share the same quotient class. | derived | `Derivation.lean` (`free_witness_distinct`, `anchored_witness_distinct`), `model.py` | std | All quotient fibers having size 1 | Witnessed constructively in Lean and Python |
| C04-9 | Orbit-Stabilizer theorem holds for all reached states: $n! = \|\text{Orb}(s)\| \cdot \|\text{Aut}(s)\|$. | computed | `model.py` (`orbit_splits_factorial`), `test_derivation.py` | — | Any reached state where the product does not equal $n!$ | Verified exhaustively on all 137 states |
| C04-10 | Hypothesis: Written sameness and refusal interact beyond a quotient of the same closure. | refuted | `resolution.md`, `evidence/summary.json`, `test_derivation.py` | — | A novel state reached under written refusal that is not in Eighteenth's closure | Falsifier confirmed at every round |

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/paper.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/paper.md`
- sha256: `7d264d8ad09e86c38e48ceabf6a0acbe8b240bf4e72909db0b59d12eaee90665`
- words: 1405

```markdown
# Written Refusal: Literal Term Identity Under Refusal Semantics

## Abstract

We investigate the interaction between literal written term identity and refusal semantics under the seed change: *"Two results that differ only in how their terms are written are different results"*, replacing the twenty-first seed's identification of isomorphic results. In this setting, an obstructed change (which asserts some self-loop $xrx$) is refused, recorded, and changes nothing. We establish formally and demonstrate computationally over a declared finite bound ($B = 3$ terms, $R = 12$ rounds) that written sameness and refusal do not interact beyond a fiber-wise quotient of the same closure. At every round, the written refusal closure coincides identically with the Eighteenth derivation's written closure, refuting the hypothesis that refusal and written sameness interact dynamically to alter the reachable frontier.

---

## 1. Notions and Source Statuses

| Notion | Status | Description |
|---|---|---|
| The four kinds of changes | given | Identifying two terms; removing an assertion; adding a term; adding an assertion |
| Ban on self-loops | given | For no term $x$ may $xrx$ be asserted |
| Initial alternatives | given | $a \ne b$, $arb$ asserted; whether $bra$ is asserted is not given |
| Refusal semantics | given | An obstructed change is refused, recorded, and changes nothing |
| Written distinction | given | Two results that differ only in how their terms are written are different results |
| Declared finite bound | chosen | At most $B = 3$ terms, explored across $R = 12$ rounds |
| Dual sameness readings | chosen | FREE (permutations over all terms) vs ANCHORED (permutations preserving named terms $a, b$) |
| Refusal changes nothing | derived | If change $c$ on state $s$ asserts some $xrx$, the performed outcome is $s$ itself |
| Wave-by-wave identity with Eighteenth | computed | Reached depths, round waves, and frontier counts match Eighteenth identically |
| Fiber splitting over quotient | computed | Written identity strictly refines Twentyfirst's canonical quotient (fibers up to size 6) |
| Independence of closure from refusal | derived | Refusal transitions form identity loops on already-visited states |
| Hypothesis: non-trivial interaction | refuted | The written refusal closure is exactly Eighteenth's closure at every round |

---

## 2. Theoretical Analysis

### 2.1 Refusal Semantics and State Invariance

Under the seed specification, any attempt to execute a change $c$ on a legal state $s$ that would introduce a self-loop $xrx$ is obstructed:
$$\text{obstructed}(s, c) \iff \exists x, \, (x, x) \in \text{perform}(s, c).A$$
When obstructed, the change is refused:
$$\text{eval}(s, c) = \begin{cases} \text{perform}(s, c) & \text{if } \neg\text{obstructed}(s, c) \\ s & \text{if } \text{obstructed}(s, c) \end{cases}$$
Because $s$ is already present in the exploration set $\mathcal{D}$ prior to expanding its outgoing transitions, the refused outcome $\text{eval}(s, c) = s$ satisfies $s \in \mathcal{D}$. Consequently, a refused attempt never introduces a new state into the breadth-first search frontier.

### 2.2 Equivalence with Eighteenth Closure

In the Eighteenth derivation, obstructed changes were required to be answered by removing the obstruction or building structure. However, removal of the obstruction in an identification either restored the initial state or re-visited an existing state, while structure building introduced additions already reachable through unobstructed paths. Eighteenth's forward exploration (`explore_written`) tracked all states reachable via unobstructed changes as written.

Because Problem 04 expands along identical unobstructed transitions and collapses obstructed attempts to the self-state $s$, the set of novel states discovered at every round $r$ is identical:
$$\mathcal{W}_r^{(\text{P04})} = \mathcal{W}_r^{(\text{P18})} \quad \forall r \ge 0$$
Thus, the written refusal closure is exactly the Eighteenth closure at every round.

---

## 3. Bounded Exploration and Census

We execute exhaustive exploration from what is given up to bound $B = 3$ terms and $R = 12$ rounds across all four canonical configurations:

| Initial State | Reading | Written States | Waves (`new_per_round`) | Refusals | Frontier Exits | Quotient Classes (P21) | Splitting Fibers |
|---|---|---|---|---|---|---|---|
| $arb$ only | ANCHORED | 137 | `[1, 3, 8, 16, 23, 22, 21, 21, 15, 6, 1, 0, 0]` | 695 | 128 | 109 | 28 |
| $arb$ only | FREE | 69 | `[1, 3, 8, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0]` | 348 | 64 | 20 | 15 |
| $arb \land bra$ | ANCHORED | 137 | `[1, 3, 8, 16, 23, 22, 21, 21, 15, 6, 1, 0, 0]` | 695 | 128 | 109 | 28 |
| $arb \land bra$ | FREE | 69 | `[1, 3, 8, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0]` | 348 | 64 | 20 | 15 |

### 3.1 Independent Written State Census

For a graph on $n$ terms with no self-loops, there are $n(n-1)$ possible directed pairs. Each pair may independently be asserted or unasserted, yielding:
$$N_{\text{FREE}}(n) = 2^{n(n-1)}$$
- For $n = 1$: $2^0 = 1$ state.
- For $n = 2$: $2^2 = 4$ states.
- For $n = 3$: $2^6 = 64$ states.
$$\sum_{n=1}^3 N_{\text{FREE}}(n) = 1 + 4 + 64 = 69$$

For ANCHORED states, named vertices $(a, b)$ are tracked:
- For $n = 1$: names must be merged $(0, 0)$, giving $1 \times 1 = 1$ state.
- For $n \ge 2$: names can be distinct $(0, 1)$ or merged $(0, 0)$, giving $2 \times 2^{n(n-1)}$ states.
  - $n = 2$: $2 \times 4 = 8$ states.
  - $n = 3$: $2 \times 64 = 128$ states.
$$\sum_{n=1}^3 N_{\text{ANCHORED}}(n) = 1 + 8 + 128 = 137$$
Both independent counts match the explored totals completely.

### 3.2 Orbit-Stabilizer Consistency

For every reached state $s$, the automorphism group $\text{Aut}(s) = \{\sigma \in S_n \mid \sigma(s) = s\}$ and the orbit $\text{Orb}(s) = \{\sigma(s) \mid \sigma \in S_n\}$ satisfy:
$$n! = |\text{Orb}(s)| \cdot |\text{Aut}(s)|$$
This algebraic identity was verified on all 137 anchored and 69 free states with 0 failures.

---

## 4. What Does Not Follow

1. **It does not follow that refusal generates novel states.**
   - *Witness 1 (holds)*: Unobstructed change adding assertion $(0, 2)$ from 2 terms to 3 terms yields a novel state.
   - *Witness 2 (fails)*: Obstructed identification of $a$ and $b$ in what is given is refused, yielding the initial state itself (0 new states).

2. **It does not follow that literal term writings alter the round at which quotient classes appear.**
   - *Witness 1 (holds)*: The quotient class of the empty relation on 2 terms appears at round 1 in both Twentyfirst and Problem 04.
   - *Witness 2 (fails)*: No canonical quotient class appears earlier or later in the written setting than its minimal representation in Twentyfirst.

3. **It does not follow that the quotient map from written states to Twentyfirst is injective.**
   - *Witness 1 (injective on a one-term state)*: A state on one term has exactly one writing (fiber size 1).
   - *Witness 2 (strictly non-injective)*: The state with assertions $0r1, 1r2$ on three terms and the state with assertions $0r2, 2r1$ differ only in how their terms are written and share one quotient result, while remaining distinct written results; states with fewer symmetries have up to $3! = 6$ writings.

---

## 5. Formalization in Lean 4

The core theorems are formalized in `Derivation.lean`:
1. `written_step_preserves_legal`: Every performed step between written states preserves the `Legal` predicate.
2. `refusal_invariant`: If $\neg t.\text{Legal}$, then $\neg \text{Step } s \, t$.
3. `identify_given_refused`: The attempt to merge $a$ and $b$ in what is given is not a performed step.
4. `adding_self_loop_refused`: Adding $xrx$ to any legal state is refused.
5. `free_witness_distinct` and `anchored_witness_distinct`: Constructive existence of states identical under renaming equivalence but distinct as written results.

All proofs compile without `sorry`, `admit`, or non-standard axioms.

---

## 6. Nearest Known Results and Differences

The formalism connects to classical concepts in discrete mathematics and rewrite systems:
1. **Labeled vs Unlabeled Digraph Enumeration**: Labeled digraphs on $n$ vertices correspond to our literal written states ($2^{n(n-1)}$), whereas unlabeled digraphs correspond to Twentyfirst's canonical quotient classes (A000273 in OEIS).
2. **Guarded Rewriting and Refusal**: In transition systems, refusal semantics corresponds to a guarded command where a violation of the invariant aborts the transition into a no-op stutter step ($\text{skip}$).
3. **Difference from Prior Derivations**: Unlike Twentyfirst (which canonicalizes after every step), Problem 04 retains distinct representations, demonstrating that the refusal closure is fiber-wise conservative over the quotient.

```

## `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/resolution.md`

- original: `atlas/archive/040_genesis_ongoing/pins/e38945d/meta/next_ten/04-written-refusal/derivation/resolution.md`
- sha256: `c3289b28d9f1e2149b79d23e48716aca1f08afff635f30510caf68eb733f3e4f`
- words: 819

```markdown
# Resolution of Hypothesis and Falsifier: Problem 04 (Written Refusal)

## 1. Problem Identity and Status

- **Problem ID**: Rank 4 / C07 (`04-written-refusal`)
- **Parent Derivation**: `twentyfirst` (`code/twentyfirst/`, `lean4/Twentyfirst/`, `paper/twentyfirst/`)
- **Reference Derivations**: `eighteenth` (`code/eighteenth/`, `lean4/Eighteenth/`, `paper/eighteenth/`), `H3V7N5QF` (base)
- **Target Hypothesis**: "Written sameness and refusal interact beyond a quotient of the same closure."
- **Declared Falsifier**: "The written refusal closure is exactly the eighteenth's closure at every round."
- **Final Verdict**: **HYPOTHESIS FALSIFIED. FALSIFIER CONFIRMED.**

---

## 2. Executive Summary

Under the seed change:
> "Two results that differ only in how their terms are written are different results."

replacing the twenty-first seed's:
> "Two results that differ only in how their terms are written are the same result."

the derivation investigates whether literal term representations interact non-trivially with refusal semantics.

We establish in this formal model and verify exhaustively that **written sameness and refusal do not interact beyond a fiber-wise quotient of the same closure**:
1. At every exploration round $r \in \{0, 1, \dots, 12\}$ and under all four configurations ($\text{bra} \in \{\text{False}, \text{True}\} \times \text{sameness} \in \{\text{ANCHORED}, \text{FREE}\}$), the set of newly discovered written states under refusal semantics is **identical** to the set discovered by Eighteenth's exploration (`explore_written`).
2. There are 0 disagreements in reached states, 0 mismatches in round depths, and exact matching of all wave counts and frontier exit counts.
3. The canonical projection $\pi: \text{State} \to \text{State}/\!\sim$ maps the 69 FREE written states to the 20 quotient states of Twentyfirst, and the 137 ANCHORED written states to the 109 quotient states of Twentyfirst.

---

## 3. Mathematical Proof of Equivalence

Let $\mathcal{S}$ denote the set of legal states on at most $B = 3$ terms.
In Problem 04:
1. An obstructed change $c$ attempted on state $s$ produces an outcome asserting some self-loop $xrx$, which violates legality.
2. The seed stipulates: *"An obstructed change is refused. A refused change is recorded and changes nothing."*
3. Thus, for any obstructed change $c$, $\text{eval}(s, c) = s$.
4. In BFS exploration, state $s$ is already present in the reached set $\mathcal{D}_{\le r}$ at round $r$ (or earlier). Therefore, $\text{eval}(s, c)$ never introduces a novel state:
   $$\mathcal{D}_{r+1} \setminus \mathcal{D}_{\le r} = \{ \text{perform}(s, c) \mid s \in \mathcal{W}_r, c \in \text{changes}(s), \text{perform}(s, c) \text{ is unobstructed and } n \le B \} \setminus \mathcal{D}_{\le r}.$$
5. In Eighteenth, an obstructed change was required to be answered (by removing the obstruction or building structure). However, as established in the Eighteenth derivation, removal either restores the current state or returns to a prior state, and structure-building introduces additions that are already reachable along unobstructed paths. Consequently, Eighteenth's forward BFS exploration (`explore_written`) expanded exclusively across unobstructed changes.
6. Because both BFS procedures start at the identical given state and expand along identical unobstructed transitions without canonical quotienting, their wave sequences and reachable sets coincide identically at every round:
   $$\mathcal{W}_r^{(\text{P04})} = \mathcal{W}_r^{(\text{P18})} \quad \forall r \ge 0.$$

---

## 4. Empirical Verification Matrix

Exhaustive execution at bound $B = 3$, rounds $R = 12$:

| Alternative | Sameness | P04 Written Results | P18 Written Results | Match? | P04 Wave Sequence (`new_per_round`) | Total Refusals | Frontier Exits | Quotient Classes (P21) |
|---|---|---|---|---|---|---|---|---|
| `bra = False` | ANCHORED | 137 | 137 | **Exact** | `[1, 3, 8, 16, 23, 22, 21, 21, 15, 6, 1, 0, 0]` | 695 | 128 | 109 |
| `bra = False` | FREE | 69 | 69 | **Exact** | `[1, 3, 8, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0]` | 348 | 64 | 20 |
| `bra = True` | ANCHORED | 137 | 137 | **Exact** | `[1, 3, 8, 16, 23, 22, 21, 21, 15, 6, 1, 0, 0]` | 695 | 128 | 109 |
| `bra = True` | FREE | 69 | 69 | **Exact** | `[1, 3, 8, 15, 20, 15, 6, 1, 0, 0, 0, 0, 0]` | 348 | 64 | 20 |

- Disagreements between P04 and P18 depth dictionaries: **0**
- Round-level mismatches: **0**
- Independence census check: **Passed** (1 + 4 + 64 = 69 for FREE; 1 + 8 + 128 = 137 for ANCHORED).
- Orbit-stabilizer theorem verification ($n! = |\text{Orb}(s)| \cdot |\text{Aut}(s)|$): **100% Passed across all states**.

---

## 5. Quotient and Fiber Structure

Under canonical quotient projection $\pi$:
- For FREE sameness: the 69 written states project onto 20 isomorphism classes.
  - 15 classes exhibit fiber splitting ($|\pi^{-1}(c)| > 1$).
  - Maximum fiber size is $3! = 6$, occurring for completely asymmetric digraphs on 3 vertices.
- For ANCHORED sameness: the 137 written states project onto 109 classes.
  - 28 classes exhibit fiber splitting ($|\pi^{-1}(c)| = 2$), corresponding to transposition of un-named terms.

This shows in this model that literal written identity strictly refines the quotient without perturbing the dynamics of refusal or generating new topological pathways.

```
