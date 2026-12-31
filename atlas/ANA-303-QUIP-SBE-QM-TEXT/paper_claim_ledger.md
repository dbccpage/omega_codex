# QUIP Claim Ledger

**AuthorityEffect:** None. **Manuscript:** [paper.md](paper.md) 0.1.2. **Date:** 2026-12-30.

Labels: **PROVED** (Lean 4.35.0 with Mathlib v4.35.0, no `sorry`), **TESTED** (Rust or Python check on stated cases), **CITED**, **OPEN**.
"Standard axioms" means `propext`, `Classical.choice` and `Quot.sound`, as printed by `#print axioms` in [lean4/Quip.lean](lean4/Quip.lean).

| ID | Sec | Label | Statement | Evidence | Limit |
| --- | --- | --- | --- | --- | --- |
| QUIP-01 | 3 | PROVED | $\operatorname{Tr}(AB)^{n}=\operatorname{Tr}(BA)^{n}$ for $n\ge1$ | `trace_pow_gram`, standard axioms | Equality of nonzero eigenvalues follows in prose |
| QUIP-02 | 3 | PROVED | Diagonal purity is $\sum p_i^2$ | `purity_diagonal`, standard axioms | Real matrices |
| QUIP-03 | 3 | TESTED | Density entropy equals cluster entropy without partial overlap and differs with it | `tests/quip.rs`, `quip_pilot.rs` | Fixed small cases |
| QUIP-04 | 4 | PROVED | An invertible change of coordinates keeps the characteristic polynomial | `charpoly_conj`, standard axioms | Says nothing about meaning |
| QUIP-05 | 4 | PROVED | A global sign on a branch leaves its term unchanged | `branch_sign_invisible`, standard axioms | Relative signs inside one vector do matter |
| QUIP-06 | 4 | PROVED | Purity 1 can carry weight 0 on the right answer | `pure_and_wrong`, standard axioms | One explicit example |
| QUIP-07 | 5 | PROVED | Expected purity after a reply is at least the purity before | `expected_purity_ge`, standard axioms | Average only; real matrices |
| QUIP-08 | 5 | CITED | Expected entropy drop is nonnegative | Concavity of von Neumann entropy | Tested in Rust on fixed cases, not proved here |
| QUIP-09 | 6 | PROVED | Two camps exist iff every closed walk has an even sign sum | `two_camps_iff`, standard axioms | Yes/no claims only |
| QUIP-10 | 6 | PROVED | A grouping exists iff no contradiction lies inside a chain of agreements | `groups_iff`, `propext` and `Quot.sound` | Does not say which verdict is wrong |
| QUIP-11 | 6 | PROVED | Three mutually exclusive answers can be grouped but not split into two camps | `exclusive_triangle`, standard axioms | None |
| QUIP-12 | 7 | PROVED | A fact survives compression iff equal compressions have equal facts | `fact_survives_iff`, standard axioms | The reader exists; it need not be easy to compute |
| QUIP-13 | 7 | PROVED | A dropped negation cannot be recovered | `dropped_negation_unreadable`, `propext` and `Quot.sound` | Two-field model of a text |
| QUIP-14 | 8 | TESTED | The Rust procedures behave as described | `cargo test` in `omega_engine_v0` | The literal fact reader protects statements word for word and does not understand paraphrase |
| QUIP-15 | 4 | TESTED | The archived 28-dimensional state does not see a change of digits; 54 saved runs show no variation | Check script run on 2026-12-30, kept outside the repository | Archived code, not current code |
| QUIP-16 | 9 | OPEN | Density entropy beats cluster and diagonal entropy at spotting ambiguous prompts | Pilot only (QUIP-24) | The rule in Section 9 decides |
| QUIP-17 | 9 | OPEN | The full loop finds verified solutions with fewer tokens | Not run | None |
| QUIP-18 | 2 | OPEN | The combined loop is new | Several sources read only in part | No novelty is claimed |
| QUIP-19 | 3.1 | TESTED | The stated recipe reproduces purity and coherence of the saved 364-dimensional runs | `code/letter_pair_state.py`: largest gap 0.00004 | Eight distinct prompts; the hash was fitted to these runs, and the source was not found |
| QUIP-20 | 3.1 | TESTED | The saved entropies equal the entropy of the real part, not of the full state | Same script: gap 0.00005 against 0.34 bits | Same eight prompts; which line of the lost code caused it is not known |
| QUIP-21 | 3.1 | TESTED | Two instructions with opposite roles can have the same letter-pair state | Same script: trace distance 0 | One example pair |
| QUIP-22 | 3.1 | TESTED | Letter-pair purity of Rust files depends mostly on indentation | Same script: median 0.832 as written, 0.210 without | 49 files of one crate, at this commit |
| QUIP-23 | 3.1 | TESTED | Letter-pair entropy and purity are near chance at spotting ambiguous CLAMBER questions | Same script: AUROC 0.466 to 0.510 over 3,202 questions | Question text only; single features, no fitted model |
| QUIP-24 | 9 | TESTED | In the pilot, density entropy did not score above its ordinary twins or the direct rating on AUROC | `quip-pilot`, `code/analyse_pilot.py`: 0.575 against 0.585, 0.584 and 0.708 | 44 of 48 items, one model, one run; the judge setting was changed after a first run; raw rows are kept outside the repository |
| QUIP-25 | 9.1 | TESTED | Answers to the nine short templates differ in basic design choices | `code/ladder_run.py`: mean 0.66 bits per question over L022 to L030 | 8 answers per prompt, one model, self-classified, two spot checks |
| QUIP-26 | 9.1 | TESTED | With the choices stated, every answer that compiled passed four known-answer cohomology tests | `code/ladder_run.py test` with `code/ladder_known.rs`: 68 of 68; 68 of 72 compiled | Four small cases; answers are kept outside the repository; only t = 0 of the Lie action is tested |
| QUIP-27 | 9.2 | TESTED | Appending a list of the asks raised the asks graded as worked out from 306 to 335 of 336 | 32 answers, one grader model | Two prompts; graded against the appended list |
| QUIP-28 | 9.2 | TESTED | No Hubbard answer built its sign obstruction from actual Hubbard determinants | Closed question to the same model over 16 answers | Not hand-checked for all 16 |
| QUIP-29 | 9.2 | TESTED | With two hard-core particles and one hop at a time, equal occupations and hop counts with opposite signs need four vertices | `code/worldline_check.py` up to 8 hops, and the argument in Section 9.2 | Simple graphs only |
| QUIP-30 | 8 | TESTED | The committed Lean project builds and its theorems use only standard axioms | `lake build`; reported axioms | One toolchain: Lean and Mathlib v4.35.0 |
| QUIP-31 | 8 | TESTED | Of 320 mutants of the QUIP Rust code, 16 survive the tests | `cargo mutants` 27.1.0: 285 caught, 2 timeouts, 17 unviable | The survivors are in floating-point code; the Python scripts were not mutated |
