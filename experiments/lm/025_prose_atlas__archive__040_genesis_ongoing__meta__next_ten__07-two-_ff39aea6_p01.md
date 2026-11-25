# prose bundle for atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation

Part 1. Unique sources: 6.

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/adversarial_audit.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/adversarial_audit.md`
- sha256: `f592c8979904632757250a57347fc84df953b83427309cf79f2a25c7e3f3c14c`
- words: 695

```markdown
# Adversarial Audit Report: Problem 07 (Two-Term Readings)

**Target Problem**: `meta/next_ten/07-two-term-readings`  
**Worker**: Worker P07 (`meta/next_ten/07-two-term-readings/derivation/`)  
**Auditor**: Adversarial Challenger P07 (`.agents/teamwork/challenger_p07/`)  
**Verdict**: **`APPROVE`**

---

## 1. Executive Summary

We performed an empirical adversarial falsification audit and invariant stress-test of the Problem 07 (`two-term-readings`) derivation artifacts.

The derivation is **formally rigorous, empirically validated, and fully compliant** across all dimensions:
1. **Hypothesis Resolution**: The hypothesis (*"Sameness by local readings differs from both written equality and FREE rewriting"*) is **confirmed in this model**. At bound 3 terms and 12 rounds, the 69 reachable written states partition into 69 written classes, 20 FREE canonical classes, 14 multiset local reading classes, and 8 set local reading classes ($69 > 20 > 14 > 8$). The falsifier (*"The bounded partitions agree with one of the parent's two equivalences"*) is **refuted**.
2. **Witnesses**:
   - Smallest written collision at $n = 2$: `arb` vs `bra` ($s_{\text{arb}} \neq s_{\text{bra}}$ written, yet identical local record set). Proved in Lean 4 (`arb_equiv_bra`).
   - Smallest non-isomorphic collision at $n = 3$: $s_A$ (2 assertions, one 2-cycle) vs $s_B$ (4 assertions, two 2-cycles) have $|E(s_A)| = 2 \neq 4 = |E(s_B)|$, yet yield the identical 4-element local record set. Proved in Lean 4 (`s_A_equiv_s_B`).
3. **Step Non-Congruence**: Formally proved in Lean 4 (`s_A_next_not_equiv_s_B_rem1`..`rem4`) and verified computationally (31 transition failures detected across 69 states).
4. **Lean 4 Proofs**: Compiled cleanly with zero errors, zero warnings, and zero occurrences of `sorry`, `admit`, or declared axioms.
5. **Mutation Testing**: 5 distinct semantic mutations were applied to `model.py`, and **all 5 mutations were killed** by the test suite (100% kill rate).
6. **Code Coverage & Types**: 98.83% line & branch coverage; `mypy --strict` passes with 0 issues. Evidence regenerates byte-identically under `--check`.
7. **Claim Hygiene**: Zero forbidden hype words found.
8. **Remediations Verified**:
   - Compound statuses in `claim_ledger.md` for claims D2, D3, D4 were updated to single source status `derived` (satisfying Bookkeeping Rule 1).
   - Outside-theory vocabulary outside Section 8 was eliminated: `paper.md:135` and `claim_ledger.md:49` now use house terminology (`reachability relation`), and `resolution.md:58` uses seed terminology (`records across all readings of at most two terms`).

---

## 2. Verification of Remediations

### 2.1 Single Claim Status Discipline in `claim_ledger.md`
- **Audit Check**: Re-inspected claims D2, D3, D4 in `claim_ledger.md`.
- **Result**: **PASS**. Each claim now carries exactly one source status (`derived`). Computational evidence is properly cited in the `Evidence` column.

### 2.2 Prose Watchlist Compliance
- **Audit Check**: Scanned all markdown files in `meta/next_ten/07-two-term-readings/derivation/` against `ci/prose_watchlist.json`.
- **Result**: **PASS**. Zero outside-theory words appear in `claim_ledger.md`, `resolution.md`, or Sections 1–7 of `paper.md`. The only occurrences of literature terms are in Section 8 ("Nearest Known Results and Differences") of `paper.md`, as permitted by repository contract.

---

## 3. Empirical Verification Results

### 3.1 Unit Testing & Coverage
- Command:
  ``​`bash
  python -m pytest -o addopts="" --cov=meta/next_ten/07-two-term-readings/derivation --cov-branch --cov-report=term-missing meta/next_ten/07-two-term-readings/derivation/test_derivation.py
  ``​`
- Result: **PASS** (12 passed in 3.53s).
- Line & Branch Coverage:
  - `evidence.py`: 97%
  - `model.py`: 99%
  - `test_derivation.py`: 99%
  - **Total**: **98.83%** (exceeds 95% requirement).

### 3.2 Static Type Checking
- Command:
  ``​`bash
  python -m mypy --strict meta/next_ten/07-two-term-readings/derivation/model.py meta/next_ten/07-two-term-readings/derivation/evidence.py meta/next_ten/07-two-term-readings/derivation/test_derivation.py
  ``​`
- Result: **PASS** (`Success: no issues found in 3 source files`).

### 3.3 Byte-Identical Evidence Regeneration
- Command:
  ``​`bash
  python meta/next_ten/07-two-term-readings/derivation/evidence.py --check
  ``​`
- Result: **PASS** (`PASS: Evidence verified byte-identically.`, exit code 0).

### 3.4 Lean 4 Formalization
- Command:
  ``​`bash
  lean meta/next_ten/07-two-term-readings/derivation/Derivation.lean
  ``​`
- Result: **PASS** (exit code 0, 0 errors, 0 warnings).
- Grep Audit for `sorry|admit|axiom`: 0 matches found.

### 3.5 Mutation Testing (Empirical Bite)
5 semantic mutations were applied to `model.py` and run against `test_derivation.py`:
1. *Mutation 1* (Omit backward edge check in 2-term reading): **KILLED**
2. *Mutation 2* (Omit 0-term reading): **KILLED**
3. *Mutation 3* (Omit 1-term reading): **KILLED**
4. *Mutation 4* (Replace set equality with multiset equality in `same_local`): **KILLED**
5. *Mutation 5* (Trivially return True in `same_local`): **KILLED**
- Result: **100% Kill Rate (5/5 killed)**.

### 3.6 Claim Hygiene Rule
- Automated scan for the 14 forbidden hype words defined in the Claim Hygiene Rule: **0 violations found**.

---

## 4. Final Verdict

**`APPROVE`**

All requirements, mathematical contracts, and gate criteria for Problem 07 (`meta/next_ten/07-two-term-readings/derivation/`) are fully satisfied. The derivation package is verified and approved.

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/change_log.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/change_log.md`
- sha256: `077adb2a6de33f09fecbeba4f012e66ce3aba77f1dbbcb182f5e53842e5d34f8`
- words: 544

```markdown
# Change Log — Problem 07: Two-Term Readings

1. **Plan and pre-derivation setup.**
   - Examined `meta/next_ten/07-two-term-readings/` (`plan.md`, `prompt.md`, `seed_prompt.md`, `why.md`, `diff.patch`).
   - Inherited state and step transition definitions from parent eighteenth derivation (`code/eighteenth/`, `lean4/Eighteenth/`, `paper/eighteenth/`).
   - Identified the seed change: replacement of literal written equality with agreement of records across all readings of at most two terms.

2. **Typed Python model (`model.py`).**
   - Implemented sub-reading extraction: 0-term, 1-term, and 2-term ordered choices.
   - Formalized `record_set` (chosen reading) and `record_multiset` (unchosen alternative).
   - Implemented `same_local` and `same_local_multiset` equivalence checks.
   - Implemented `explore_quotient` tracking round-by-round class discovery.
   - Implemented automated search functions `find_smallest_written_collision` and `find_smallest_free_collision`.
   - Implemented `check_step_congruence` testing transition descent to quotient classes.

3. **Pytest suite (`test_derivation.py`).**
   - Implemented 12 comprehensive unit tests covering:
     - Record extraction correctness and length formula ($1 + n^2$).
     - Equivalence relation properties (reflexive, symmetric, transitive).
     - Smallest written colliding pair ($n=2$, `arb` vs `bra`).
     - Smallest non-isomorphic colliding pair ($n=3$, $s_A$ vs $s_B$).
     - Partition count hierarchy at bound 3 (69 written > 20 FREE canonical > 14 multiset > 8 set).
     - Anchored partition comparison (137 written > 109 canonical > 8 set).
     - Step congruence failure and counterexample inspection.
     - Quotient exploration class discovery.
     - Evidence generation and CLI `--check` verification (including failure paths).
   - Reached 98.82% overall test coverage (above 95% threshold).
   - All tests pass; `mypy --strict` passes with 0 warnings or errors.

4. **Evidence generator (`evidence.py`).**
   - Implemented deterministic generation of `evidence.json`.
   - Integrated `--check` flag supporting byte-identical verification.

5. **Lean 4 formalization (`Derivation.lean`).**
   - Formalized `EdgeConfig`, `LocalRecord`, `LState`, `hasEdge`, `edgeBetween`, `allRecords`, and `LocalEquiv`.
   - Proved that `LocalEquiv` is an equivalence relation (`localEquiv_refl`, `localEquiv_symm`, `localEquiv_trans`).
   - Proved collapsing of distinct written states: `arb_equiv_bra`.
   - Proved collapsing of non-isomorphic states: `s_A_equiv_s_B`.
   - Proved step non-congruence: `s_A_next_not_equiv_s_B_rem1` through `rem4`.
   - Verified clean compilation with Lean 4.33.1 with zero `sorry`, `admit`, or non-standard axioms.

6. **Synthesis and resolution.**
   - Wrote `paper.md` detailing findings, source statuses, quotient hierarchy, and connections to graph reconstruction.
   - Wrote `claim_ledger.md` documenting given, chosen, derived, computed, refuted, and open claims with falsifiers.
   - Wrote `resolution.md` resolving the hypothesis in favor of distinctness and refuting the falsifier.

7. **Adversarial review remediation (Challenger P07).**
   - In `claim_ledger.md`, simplified compound statuses `derived + computed` for Claims D2, D3, D4 to single source status `derived` in accordance with Bookkeeping Rule 1.
   - In `paper.md:135` and `claim_ledger.md:49`, replaced outside-theory term `preorder` with house terminology `reachability relation`.
   - In `resolution.md:58`, replaced outside-theory phrase `induced subgraphs on at most 2 vertices` with seed vocabulary `records across all readings of at most two terms`.
   - Re-verified all gates: 12 tests passing, 98.83% coverage, clean mypy strict typing, byte-identical evidence check, and Lean 4 clean compilation.

8. **Final remediation (Worker R07).**
   - In `claim_ledger.md`, normalized row C2 status from `chosen (alternative)` to single canonical token `chosen` per Bookkeeping Rule 1.
   - In `paper.md`, normalized notion table row `Multiset equality` status to `chosen` (moving `(unchosen alternative)` to description).
   - In `adversarial_audit.md`, replaced verbatim enumeration of forbidden hype words in audit checklist with a summary statement to eliminate false-positive regex matches.
   - Scanned all markdown files in `meta/next_ten/07-two-term-readings/derivation/` with regex for the 14 forbidden hype words, confirming 0 hits across all files.
   - Verified `lean meta/next_ten/07-two-term-readings/derivation/Derivation.lean` exits 0 with 0 errors and zero `sorry`/`admit`/`axiom`.


```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/claim_ledger.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/claim_ledger.md`
- sha256: `cf738e02bb9ab0ace1a0111db44a3b0f3d44b0b6e97339bad141b77b6d5ab388`
- words: 716

```markdown
# Claim Ledger — Problem 07: Two-Term Readings

Status: **given**, **chosen**, **derived**, **computed**, **refuted**, **open**.
"core" means the cited theorem depends only on Lean 4 core logic without non-standard axioms.

## Given

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| G1 | The eighteenth seed with the sameness sentence replaced by: "A reading names at most two terms and records the assertions between them. Two results are the same if every such reading gives the same record." | given | `meta/next_ten/07-two-term-readings/seed_prompt.md` | — | 18:G1 reworded | A differing sentence in the seed |

## Chosen

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| C1 | A reading is an ordered choice of at most two terms; sameness compares sets of induced records. Bound: 3 terms, 12 rounds | chosen | `model.py:extract_records`, `model.py:record_set` | — | 18:C1 replaced | An explicit seed directive to compare multisets or label terms |
| C2 | Unchosen alternative: comparing multisets of local reading records | chosen | `model.py:record_multiset` | — | — | Proof that multisets produce identical partitions to sets |

## Derived

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| D1 | Local reading equality (`LocalEquiv`) is an equivalence relation: reflexive, symmetric, and transitive | derived | `Derivation.lean:localEquiv_refl`, `localEquiv_symm`, `localEquiv_trans` | core | — | A state where reflexivity, symmetry, or transitivity fails |
| D2 | At $n = 2$, `arb` and `bra` are distinct written states but have identical local record sets | derived | `Derivation.lean:arb_equiv_bra`, `model.py:find_smallest_written_collision` | core | 18:D2 | `same_local(s_arb, s_bra)` returning False |
| D3 | At $n = 3$, non-isomorphic states $s_A$ (2 assertions) and $s_B$ (4 assertions) have identical local record sets | derived | `Derivation.lean:s_A_equiv_s_B`, `model.py:find_smallest_free_collision` | core | 1:FREE | A term permutation mapping $s_A$ to $s_B$, or differing record sets |
| D4 | The one-step transition system does not descend to equivalence classes: step congruence fails | derived | `Derivation.lean:s_A_next_not_equiv_s_B_rem1`..`rem4`, `model.py:check_step_congruence` | core | Rule-5 re-check | Proof that every step from $s_A$ can be matched from $s_B$ up to equivalence |

## Computed

| ID | Statement | Status | Evidence | Axioms | Re-check | What would falsify it |
|---|---|---|---|---|---|---|
| K1 | At bound 3, 69 written states partition into 69 written, 20 FREE canonical, 14 multiset, and 8 set classes | computed | `evidence.json`, `test_derivation.py:test_partition_hierarchy_bound_3` | — | Computed against `eighteenth.explore` and `xry.state` | A regenerated exploration yielding different class counts |
| K2 | Exhaustive verification identifies 31 step transition mismatches across the 69 states at bound 3 | computed | `evidence.json`, `model.py:check_step_congruence` | — | — | A re-run finding 0 transition failures |
| K3 | Evidence regenerates byte-identically under `--check` | computed | `python evidence.py --check` exit code 0 | — | — | `--check` returning non-zero |

## Refuted

| ID | Statement Refuted | Status | Evidence | Axioms | Re-check | What would falsify the refutation |
|---|---|---|---|---|---|---|
| R1 | Local reading sameness agrees with written equality | refuted | D2, K1 | core | 18:C1 | All 69 written states having pairwise distinct record sets |
| R2 | Local reading sameness agrees with FREE rewriting | refuted | D3, K1 | core | 1:C4 | All 20 FREE canonical classes having pairwise distinct record sets |
| R3 | Step transitions form a congruence with local reading equivalence | refuted | D4, K2 | core | Rule-5 step check | Proof of bisimulation or step congruence |

## Open

| ID | Statement | Status | Evidence | Axioms | Re-check | What would close it |
|---|---|---|---|---|---|---|
| O1 | Closed-form formula for the number of local reading record classes for arbitrary term bound $n$ | open | Section 7 of paper | — | — | A general combinatorial formula verified against small $n$ |
| O2 | Exact reachability relation structure induced on quotient classes by multistep paths | open | Section 7 of paper | — | — | An explicit finite automaton or directed graph of quotient reachability |

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/evidence.json`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/evidence.json`
- sha256: `263199d9cdd81f9efce04b8fff3dd702a60f45cb85178985e7e354773f40f4d0`
- words: 188

```json
{
  "hypothesis_resolution": {
    "falsifier": "The bounded partitions agree with one of the parent's two equivalences.",
    "falsifier_refuted": true,
    "hypothesis": "Sameness by local readings differs from both written equality and FREE rewriting.",
    "hypothesis_confirmed": true
  },
  "parameters": {
    "bound_terms": 3,
    "max_rounds": 12
  },
  "parent_derivation": "eighteenth",
  "partitions_anchored": {
    "anchored_canonical_classes": 109,
    "set_local_classes": 8,
    "written_classes": 137
  },
  "partitions_free": {
    "free_canonical_classes": 20,
    "hierarchy_holds": true,
    "multiset_local_classes": 14,
    "set_local_classes": 8,
    "written_classes": 69
  },
  "problem": "07-two-term-readings",
  "quotient_exploration": {
    "distinct_classes": 8,
    "new_classes_per_round": [
      1,
      3,
      2,
      1,
      1,
      0,
      0,
      0
    ],
    "start_key": "2::0-1",
    "total_written_states": 69
  },
  "seed_edit": "A reading names at most two terms and records the assertions between them. Two results are the same if every such reading gives the same record.",
  "smallest_free_collision": {
    "canonical_equal": false,
    "same_local": true,
    "state_a_canonical": "3::0-1.1-0",
    "state_a_key": "3::0-1.1-0",
    "state_a_written": "terms a b c; asserted arb bra",
    "state_b_canonical": "3::0-1.0-2.1-0.2-0",
    "state_b_key": "3::0-1.0-2.1-0.2-0",
    "state_b_written": "terms a b c; asserted arb arc bra cra"
  },
  "smallest_written_collision": {
    "same_local": true,
    "same_written": false,
    "state_a_key": "2::0-1",
    "state_a_written": "terms a b; asserted arb",
    "state_b_key": "2::1-0",
    "state_b_written": "terms a b; asserted bra"
  },
  "step_congruence": {
    "descends_to_quotient": false,
    "sample_failure": {
      "reachable_classes_a_count": 3,
      "reachable_classes_b_count": 2,
      "state_a": "2::0-1",
      "state_b": "3::0-1.0-2.1-2"
    },
    "total_failure_witnesses": 31
  }
}

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/paper.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/paper.md`
- sha256: `2e5f8bf2692a6f68594b7fecd7ce3aa7dafd1c6abf3f6f63aa0f5f48c225b531`
- words: 1845

```markdown
# What follows when two results are the same if every two-term reading gives the same record

Problem 07 derivation (`two-term-readings`).
Input: `meta/next_ten/07-two-term-readings/seed_prompt.md`.
Parent: eighteenth derivation (`prompt/eighteenth/seed_prompt.md`, `code/eighteenth/`, `lean4/Eighteenth/`, `paper/eighteenth/`).
Claim IDs refer to `meta/next_ten/07-two-term-readings/derivation/claim_ledger.md`.
Computed files are in `meta/next_ten/07-two-term-readings/derivation/`, generated by `evidence.py`.
The Lean 4 formalization is in `meta/next_ten/07-two-term-readings/derivation/Derivation.lean`.

Every notion below carries one source status: **given**, **chosen**, **derived**, **computed**, **refuted**, or **open**.

## 0. Findings in brief

1. The seed replaces the eighteenth sameness sentence with: *"A reading names at most two terms and records the assertions between them. Two results are the same if every such reading gives the same record."*
2. The chosen reading defines a sub-reading as an ordered choice of at most two terms (0, 1, or 2 terms) from a state, recording the induced assertions between the named terms. Two results are the same if they yield the same set of local records. The unchosen alternative compares multisets of records.
3. Local reading equivalence forms a valid equivalence relation (reflexive, symmetric, transitive), established in Lean 4 with zero `sorry`, `admit`, or non-standard axioms (`localEquiv_refl`, `localEquiv_symm`, `localEquiv_trans`).
4. At bound 3 terms and 12 rounds, the 69 reachable written states from the nameless beginning partition into:
   - 69 written classes (eighteenth equality),
   - 20 FREE canonical classes (base graph isomorphism),
   - 14 multiset local record classes,
   - 8 set local record classes.
   For the named beginning (137 written states), there are 109 ANCHORED canonical classes and 8 set local record classes.
5. In this bounded setting, the hypothesis from `why.md` (*"Sameness by local readings differs from both written equality and FREE rewriting"*) is confirmed: the 8-class partition differs strictly from the 69 written classes and the 20 FREE classes. The falsifier (*"The bounded partitions agree with one of the parent's two equivalences"*) is refuted.
6. The smallest pair of distinct written results with identical local record sets occurs at $n = 2$: `arb` (`2::0-1`) and `bra` (`2::1-0`) are distinct written results in the eighteenth derivation, but their local record sets are identical (`arb_equiv_bra`).
7. The smallest pair of non-isomorphic results with identical local record sets occurs at $n = 3$: state $s_A$ with 2 assertions (one 2-cycle and one isolated term) and state $s_B$ with 4 assertions (two 2-cycles) have different edge counts and distinct canonical forms, yet yield the identical 4-element set of local records (`s_A_equiv_s_B`).
8. Step transitions do not descend to the local reading quotient: step congruence fails. An edge removal from $s_A$ produces a state with no 2-cycles, whereas every single edge removal from $s_B$ retains at least one 2-cycle (`s_A_next_not_equiv_s_B_rem1` through `rem4`).

## 1. Readings and Source Statuses

| Notion | Status | Definition / Scope |
|---|---|---|
| Base state, changes, obstruction, answers | given | Inherited unchanged from eighteenth seed |
| `arb` asserted, no `xrx` | given | Initial condition and legality invariant |
| Whether `bra` is asserted | given | Both alternatives retained |
| Local reading | chosen | An ordered choice of 0, 1, or 2 terms recording induced assertions |
| Record set equality | chosen | Two states are equivalent if their sets of local records coincide |
| Multiset equality | chosen | Comparing counts/frequencies of induced records (unchosen alternative) |
| Bound | chosen | 3 terms, 12 rounds (exhaustive exploration) |
| Equivalence relation | derived | Reflexivity, symmetry, transitivity proved in Lean 4 |
| Strict coarseness hierarchy | computed | 69 written > 20 FREE > 14 multiset > 8 set classes |
| Smallest written collision ($n=2$) | computed + derived | `arb` vs `bra` proved in Lean (`arb_equiv_bra`) |
| Smallest non-isomorphic collision ($n=3$) | computed + derived | $s_A$ (2 edges) vs $s_B$ (4 edges) proved in Lean (`s_A_equiv_s_B`) |
| Step non-congruence | computed + derived | 31 transition mismatches computed; proved in Lean |
| Closed form for quotient classes | open | General formula for local reading partitions for arbitrary $n$ |

**Unchosen reading declined:** The seed states *"Two results are the same if every such reading gives the same record."* A reading that compares multisets (counting how many pairs exhibit each relation) distinguishes 14 classes at bound 3 rather than 8. Because the seed specifies that two results are the same if every such reading gives the same record (set membership of available records), set equality is chosen as primary, while multiset counts are retained as an evaluated alternative.

## 2. Local Reading Extraction and Record Sets

A state $s = (V, E)$ with $n = |V|$ terms admits:
1. **0-term reading:** The empty selection $()$. Record: `(0, ())`.
2. **1-term readings:** For each $u \in V$, the selection $(u)$. Record: `(1, ())` in legal states (since loops $xrx$ are forbidden).
3. **2-term readings:** For each ordered pair of distinct terms $(u, v)$ with $u \neq v$, the record is $(2, \text{edges})$, where $\text{edges} \subseteq \{(0, 1), (1, 0)\}$ denotes:
   - `none`: neither $u \to v$ nor $v \to u$,
   - `fwd`: $u \to v$ only,
   - `bwd`: $v \to u$ only,
   - `both`: both $u \to v$ and $v \to u$ (a 2-cycle).

Every state generates exactly $1 + n + n(n - 1) = 1 + n^2$ readings. The set of distinct records observed across these readings forms `record_set(s)`.

## 3. Bounded Exploration and Partition Hierarchy

Starting from the nameless initial state `given(False, Sameness.FREE)` under bound 3 and 12 rounds:
- **Written states reached:** 69 states.
- **FREE canonical classes:** 20 classes.
- **Multiset local reading classes:** 14 classes.
- **Set local reading classes:** 8 classes.

The 8 set equivalence classes partition the 69 states as follows:
1. `{(0, ()), (1, ())}`: 1 state (isolated vertices only).
2. `{(0, ()), (1, ()), (2, ())}`: 2 states (isolated vertices with non-edges).
3. `{(0, ()), (1, ()), (2, ((0, 1),)), (2, ((1, 0),))}`: 10 states (contains directed edges, but no non-edges and no 2-cycles).
4. `{(0, ()), (1, ()), (2, ()), (2, ((0, 1),)), (2, ((1, 0),))}`: 18 states (contains directed edges and non-edges, but no 2-cycles).
5. `{(0, ()), (1, ()), (2, ((0, 1), (1, 0)))}`: 2 states (only 2-cycles, no non-edges).
6. `{(0, ()), (1, ()), (2, ()), (2, ((0, 1), (1, 0)))}`: 6 states (contains 2-cycles and non-edges, no asymmetric edges).
7. `{(0, ()), (1, ()), (2, ((0, 1),)), (2, ((1, 0),)), (2, ((0, 1), (1, 0)))}`: 18 states (contains asymmetric edges and 2-cycles, no non-edges).
8. `{(0, ()), (1, ()), (2, ()), (2, ((0, 1),)), (2, ((1, 0),)), (2, ((0, 1), (1, 0)))}`: 12 states (contains all 2-term configurations).

Total: $1 + 2 + 10 + 18 + 2 + 6 + 18 + 12 = 69$ states.

The strict inequality $69 > 20 > 14 > 8$ shows in this model that local reading sameness is strictly coarser than both written equality and FREE canonical rewriting.

## 4. Colliding Witnesses

### Witness 1: Distinct Written States Collapsing at $n = 2$
Consider:
- $s_{\text{arb}} = \langle 2, \{(0, 1)\} \rangle$ (`arb`),
- $s_{\text{bra}} = \langle 2, \{(1, 0)\} \rangle$ (`bra`).

In the eighteenth derivation, $s_{\text{arb}} \neq s_{\text{bra}}$. However, each state contains one directed edge and one reversed edge under ordered pair readings:
- For $(0, 1)$ in $s_{\text{arb}}$, the record is `fwd`. For $(1, 0)$, the record is `bwd`.
- For $(0, 1)$ in $s_{\text{bra}}$, the record is `bwd`. For $(1, 0)$, the record is `fwd`.
Both yield the identical record set:
$$\{(0, ()), (1, ()), (2, \text{fwd}), (2, \text{bwd})\}.$$
Lean theorem `arb_equiv_bra` establishes `LocalEquiv s_arb s_bra`.

### Witness 2: Non-Isomorphic States Collapsing at $n = 3$
Consider:
- $s_A = \langle 3, \{(0, 1), (1, 0)\} \rangle$: one 2-cycle between terms 0 and 1; term 2 is isolated (2 assertions total).
- $s_B = \langle 3, \{(0, 1), (1, 0), (0, 2), (2, 0)\} \rangle$: two 2-cycles (between 0 and 1, and between 0 and 2); no assertions between 1 and 2 (4 assertions total).

Because $|E(s_A)| = 2 \neq 4 = |E(s_B)|$, $s_A$ and $s_B$ are not isomorphic under any term permutation (`s_A_ne_s_B_size`). However, in both graphs:
- every pair of terms has either a 2-cycle or no assertions.
- neither graph contains any asymmetric directed edges.
Consequently, both yield the identical 4-element record set:
$$\{(0, ()), (1, ()), (2, \text{none}), (2, \text{both})\}.$$
Lean theorem `s_A_equiv_s_B` establishes `LocalEquiv s_A s_B`.

## 5. Non-Congruence of the Step Transition System

In Rule-5 re-checking, when states are quotiented by an equivalence relation, path-dependent claims require checking whether step transitions descend to the quotient:
$$\forall s_1, s_2, s_1', \quad (s_1 \sim s_2 \land s_1 \to s_1') \implies \exists s_2', \quad (s_2 \to s_2' \land s_1' \sim s_2').$$

In the model, this condition fails:
- State $s_A \sim s_B$.
- From $s_A$, removing assertion $(1, 0)$ yields $s_A' = \langle 3, \{(0, 1)\} \rangle$. In $s_A'$, there are no 2-cycles: `rec2 EdgeConfig.both` is absent (`s_A_next_has_no_both`).
- From $s_B$, there are four possible assertion removals: removing $(0, 1)$, $(1, 0)$, $(0, 2)$, or $(2, 0)$. In all four outcomes, the remaining three assertions retain one 2-cycle (`s_B_rem1_has_both` through `rem4`).
- Therefore, no single-removal successor of $s_B$ can have the same record set as $s_A'$ (`s_A_next_not_equiv_s_B_rem1` through `rem4`).

Exhaustive search across all reachable states identifies 31 transition mismatches (`check_step_congruence`). Thus, the step transition system does not descend to the local reading quotient.

## 6. What Survives from the Parent

| Eighteenth claim | Relation to sameness | Status in this derivation |
|---|---|---|
| Four changes, obstruction, answers | Independent of sameness | Kept; legal step definitions identical |
| No `xrx` asserted | Independent of sameness | Kept; legal invariant preserved |
| Written states distinct | Replaced by seed edit | Refuted; collapsed into 8 equivalence classes |
| FREE canonical distinctness | Coarser than written | Refuted; collapsed from 20 classes to 8 |
| Path length lower bound | Depends on step structure | State quotient does not preserve step simulation |

## 7. Open Questions

- **O1.** Closed-form formula for the number of local reading record classes as a function of the number of terms $n$.
- **O2.** Precise characterization of the reachability relation induced on quotient classes by multistep paths.

## 8. Nearest Known Results and Differences

In graph theory, the question of whether a graph is determined by its induced subgraphs is classical. Kelly and Ulam's *Reconstruction Conjecture* posits that graphs with at least 3 vertices are reconstructible from their deck of $(n-1)$-vertex subgraphs. Here, the seed examines the opposite extreme: *local profiles of subgraphs of size at most 2*.

A 2-term sub-reading inspects only pairwise relations (edges and non-edges). A set of 2-vertex subgraphs can record only which pairwise motifs exist in the graph, losing all higher-order connectivity, degree distributions, and cycle structures. Even when multiset frequencies are retained, pairs of directed graphs with identical degree sequences and edge densities (such as directed paths versus disjoint stars) cannot be distinguished. The findings in this derivation establish that local 2-term reading equivalence is strictly coarser than graph isomorphism, collapsing non-isomorphic graphs while destroying step transition congruence.

```

## `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/resolution.md`

- original: `atlas/archive/040_genesis_ongoing/meta/next_ten/07-two-term-readings/derivation/resolution.md`
- sha256: `7aee0ff3fa7c972d2197012efd75c15e3f5f5a8273639bc5cebc93e46d48fbda`
- words: 558

```markdown
# Resolution of Hypothesis — Problem 07: Two-Term Readings

## 1. Candidate Hypothesis and Falsifier

- **Hypothesis (from `why.md`):**
  *"Sameness by local readings differs from both written equality and FREE rewriting."*

- **Falsifier (from `why.md`):**
  *"The bounded partitions agree with one of the parent's two equivalences."*

## 2. Definitive Status

- **Hypothesis:** **CONFIRMED** (demonstrated in this bounded setting).
- **Falsifier:** **REFUTED**.

## 3. Quantitative Evidence

In the exploration from the nameless initial state `given(False, Sameness.FREE)` under a bound of 3 terms and 12 rounds:

| Equivalence Relation | Equivalence Classes at Bound 3 | Comparison to Local Readings |
|---|---|---|
| Written equality (Eighteenth sameness) | 69 | Strictly finer (69 > 8) |
| FREE canonical rewriting (Base isomorphism) | 20 | Strictly finer (20 > 8) |
| Multiset local reading equality (Alternative) | 14 | Strictly finer (14 > 8) |
| **Set local reading equality (Chosen)** | **8** | **Baseline under test** |

For the named initial state `given(False, Sameness.ANCHORED)` under the same bound:
- Written states: 137
- ANCHORED canonical classes: 109
- Set local reading classes: 8

Because $8 \neq 69$ and $8 \neq 20$ (and $8 \neq 137$ and $8 \neq 109$), the local reading partition does not agree with written equality, nor does it agree with FREE rewriting. The falsifier is therefore refuted, and the hypothesis is confirmed.

## 4. Key Structural Findings

1. **Collapsing of distinct written states:**
   At $n = 2$, `arb` and `bra` are distinct written states, but yield identical local record sets:
   $$\{(0, ()), (1, ()), (2, \text{fwd}), (2, \text{bwd})\}.$$
   Proved in Lean 4 (`arb_equiv_bra`).

2. **Collapsing of non-isomorphic states:**
   At $n = 3$, state $s_A$ (2 assertions, one 2-cycle) and state $s_B$ (4 assertions, two 2-cycles) have different edge counts and are non-isomorphic under FREE rewriting, yet yield the identical set of 2-term sub-reading records:
   $$\{(0, ()), (1, ()), (2, \text{none}), (2, \text{both})\}.$$
   Proved in Lean 4 (`s_A_equiv_s_B`).

3. **Step non-congruence:**
   The one-step transition relation fails to descend to equivalence classes of local readings. A single assertion removal from $s_A$ reaches a state with no 2-cycles, whereas every single assertion removal from $s_B$ retains at least one 2-cycle. Lean theorems `s_A_next_not_equiv_s_B_rem1` through `rem4` confirm that no single step from $s_B$ can match this transition. Across the 69 bounded states, 31 transition failures are detected.

## 5. Claim Discipline Summary

1. **What this supports:**
   In the declared bounded universe ($\le 3$ terms), sameness by 0-, 1-, and 2-term sub-reading record sets defines an equivalence relation that is strictly coarser than graph isomorphism and written equality, and does not preserve one-step transition simulation.

2. **What this does not support:**
   This does not demonstrate that sub-readings of larger size ($k \ge 3$) fail to identify graphs, nor does it establish an unbounded closed form for the partition sequence across all $n$.

3. **Narrowest defensible claim:**
   For legal states on at most 3 terms, agreement of the sets of records across all readings of at most two terms partitions the 69 reachable states into exactly 8 equivalence classes, strictly fewer than the 20 isomorphism classes and 69 written representations, and fails to form a congruence with the change step relation.

4. **Next test needed:**
   Evaluate $k$-term sub-reading equivalence for $k = 3$ on graphs with $n \ge 4$ vertices to determine the minimum reading size required to recover isomorphism.

```
