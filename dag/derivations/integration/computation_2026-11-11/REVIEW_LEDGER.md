# Review ledger: computation wave (PR #41)

One row per reviewed slice. "Final SHA-256" is the first 16 hex digits of the committed file after rework
(full digests are in the receipts under `lean4/receipts/`). The reviews ran on the slice drafts in the cloud work
directory before rework; those draft states were not hashed when reviewed, so the reviewed state is named by its
draft, not by a digest. From the next wave on, a review row records the digest of the exact file it read.

Reviewer for every row: an independent adversarial subagent (Opus, fresh context, no access to the author's
reasoning), which compiled the module, printed axioms, ran the mutation test and wrote scratch countermodels.
C00 (`Computation.Rewriting`, 5 theorems) had no separate review; it was read by every review of C04, C05 and C06,
which import it, and its mutation test was added after the PR #41 first pass.

| Slice | Node | Final SHA-256 (16) | Verdict | Strongest objection | Counterexample or probe | Disposition | Recurrence test |
|---|---|---|---|---|---|---|---|
| C00 | DER-182 | aa84310637cb1cdc | no own review | Node had only the meta check | - | `test_rewriting_mutations.py` added (6 mutants) | `test_rewriting_mutations.py` |
| C01 | DER-183 | 7f025ff97fa7ef4e | PLAUSIBLE | `toBool_counterpart` hypothesis `hinv` follows from `hfix` and `htwo` | scratch `toBool_counterpart'` without `hinv` compiles | `hinv` removed; Boolean laws added; full legacy revision recorded | `toBool_counterpart_needs_two_slot`; `test_boole_from_difference_mutations.py` |
| C02 | DER-184 | ab1bf8e6870f33f3 | PLAUSIBLE | "legacy uses one more bit than needed" is false at k = 0 | `encWord 0 idx [a] = encWord 0 idx [a, a]` compiles | claim scoped to k >= 1; provenance and legacy differences added | `test_binary_coding_mutations.py` |
| C03 | DER-185 | e10700755eb52daa | VERIFIED | n = 0 instance vacuous (no constant wires) | scratch `no_wf_n0`, `n0_trivial` | n = 0 emptiness stated in the `nand_straight_line_model` admission | `four_input_needs_three`, `five_input_needs_six`; `test_circuit_counting_mutations.py` |
| C04 | DER-186 | 61bbca2a7efbda1d | PLAUSIBLE | `succB` restatement changes `verdict` for starts longer than the bound; upstream nodes TFQ-0381, DER-138 not used | start with `|a| > L` reported unreachable | verdict no longer answers for such starts; upstream list corrected | `verdict_unreachable_needs_complete`, `reachSet_subset_needs_bound`; `test_word_rewriting_mutations.py` |
| C05 | DER-187 | c9c6369d701d4a60 | VERIFIED | minor documentation only | seven scratch semantic edits all fail | docstring fixes | `halts_iff_needs_rep`, `step_bwd_needs_rep`; `test_turing_rewriting_mutations.py` |
| C06 | DER-188 | 934605299c5ee684 | PLAUSIBLE (twice) | first headline premise `DiagonalAdmission` is classically equivalent to the conclusion; O05 contained the conclusion | scratch `X.adm_iff`, `X.fi_iff` | headline rebuilt on `Realises` plus closure; O05 split; second review: premise strictly stronger (`rowSystem`, `ConstClass`) | `row_system_self_countermodel`, `bool_fixed_interpreter_fixture`, `o05_sim_needed`; `test_diagonal_halting_mutations.py` |
| C07 | DER-189, DER-190 | 45dc8ba72558dcf0, 6e8312fbc804530b | VERIFIED (Lean) | by-definition results unlabelled; legacy `Core.lean` provenance wrong; some mutants failed on syntax | PDBridge restatement equal by `Iff.rfl`/`rfl` against legacy | labels, provenance, mutants rewritten to fail on content | `closed_two_sided_needs_*`, `sound_complete_needs_*`; two mutation tests |
| C08 | DER-191 | f415237d4e3d4b8b | PLAUSIBLE | `PvsNP` name read as the question; it holds in the degenerate `fnModel` | `fnModel_PEqualsNP` | renamed `PEqualsNP`; pairing laws split; Turing bridge owed as OWE-54 and, after PR review, OWE-62 | `fnModel_PEqualsNP`, `minModel_not_inP`, `p_sub_np_needs_projection`; `test_poly_time_classes_mutations.py` |
| C09 | DER-192 | d41727879806d6e7 | PLAUSIBLE | `oneBit_iff_even_closed` hypothesis `RootPaths` unused under WF | removal compiles | hypothesis dropped; countermodels added for each WF hypothesis | `check_needs_wf`, `twoColB_needs_wf`; `test_tag_colouring_mutations.py` |
| C10 | DER-193 | 29e89b7a822d61db | VERIFIED | `cnf_sat_iff` hypotheses `hy`, `hz` had no countermodel | decided fixture for dropped `hy` | countermodels added | `needs_length_y`, `needs_length_z`; `test_signed_sum_count_mutations.py` |
| C11 | DER-192, DER-193 (python) | 87cc2e200f5086ef | PLAUSIBLE | docstring said controls detect vacuous checks; they do not | `frustration_index := 0` passes check and control | docstring reworded; pinned fixtures added | `tests/test_complexity_small_instances.py` |
| C13 | DER-194 | 02cc52549f44ca15 | PLAUSIBLE | `bounded_overhead_tendsToZero` strictly weaker than legacy (natural bound) | c_k = 3/2, p0 = 3/5 | restated with rational bound; restatements listed | `dexp_not_ampBounded`, `not_viable_without_supply`; `test_fault_tolerance_recurrences_mutations.py` |

## PR #41 review (Jeremy, adversarial, request changes)

| Item | Strongest objection | Counterexample | Disposition | Recurrence test |
|---|---|---|---|---|
| ASK-01 | instantiating `CostModel` does not give the standard classes | `fnModel` satisfies every law and has P = NP | OWE-54 rewritten as explicit obligations; class equivalence owed as OWE-62 | `fnModel_PEqualsNP` |
| ASK-02 | theorem is about an allowed class, not computable deciders | `bool_fixed_interpreter_fixture` with `ConstClass` | bridge owed as OWE-63; DER-188 text forbids reading it as unconditional undecidability | `bool_fixed_interpreter_fixture` |
| ASK-03 | receipts bind only the module and its direct imports | edit to a transitive import left receipts valid | receipts carry `import_closure`; checked before and after build | `tests/test_lean_receipts.py::ImportClosureTests` |
| supply | OWE-56 was inherited by every unbounded computation | List semantics need no fresh-mark supply | admission attached only to operational realization claims | DAG validator edges |
| ledger | reviews not replayable | - | this file | - |
| mutations | campaign mixed with fast checks; timeouts counted as kills | - | separate `computation-mutations` job; timeout raises INCONCLUSIVE | every slice mutation test, `OMEGA_MUTATION_TIMEOUT` |
