# Reader C — computation intake

Source paths in this digest are intake names. [source_pin_manifest.json](source_pin_manifest.json) maps each name to commit `9a4cf3ec08b886775fef538e391a5ba0bdb8350e`, or records that the name is absent from that tree.


### experiments/z_jhc/dag_derivations/29_computation/README.md

- path: `experiments/z_jhc/dag_derivations/29_computation/README.md` pinned at [dag/derivations/29_computation/README.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/README.md)
- statement: The file is the Stage 29 index, not a derivation. It says this folder is the primary home for 22 DAG claims ("`DERIVED`: 17, `OWED`: 5") on finite computation — word and Turing rewriting, Boole from difference, binary coding, circuit counting, authorization, poly-time classes, and related bounds — each answered on its declared `holds_on` terms, with `comparison_propagation.md` named as the canonical reading entry.
- scope: It does not itself prove those claims. Each recorded formal statement is scoped to the named finite or constructive model, and the index repeats that "no unconstructed continuum or external physical closure is claimed." Five of the 22 are `OWED`.
- depends_on: `comparison_propagation.md` as the canonical reading entry; `OWE-01` supplies `S0_lean_core_host` for the derived nodes it lists; later owed rows name `OWE-54`, `OWE-3000`, `DER-16300`, and `DER-32076`.
- gap: The inventory still records three open proof obligations, `INTAKE-4075`, `INTAKE-4077`, and `INTAKE-4078`, as recovered prose claims with no Lean or Rust statement. The presentation-family search question is marked discharged by `DER-16300`, while the same record says the question "is not yet a mathematical statement" until a problem, a family of presentations, a cost model, and a comparison class are fixed.

### experiments/z_jhc/dag_derivations/29_computation/comparison_propagation.md

- path: `experiments/z_jhc/dag_derivations/29_computation/comparison_propagation.md` pinned at [dag/derivations/29_computation/comparison_propagation.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/comparison_propagation.md)
- statement: "The general theorems are conditional on an admitted symmetric rational kernel, positivity of every finite Gram form, and (where stated) comparison invariance." For such a form, a zero quadratic value forces every finite pairing with that vector to vanish, and comparison invariance induces an injective linear isometry on the quotient by the radical; the Rust checker certifies only a declared finite closed carrier.
- scope: "Neither result asserts that an unobserved physical comparison family satisfies these premises." Distinct labels need not be distinct quotient points. Finite-dimensional rank-nullity and the Kronecker PSD argument are written proofs, not separately formalized Lean results. Descent alone gives neither isometry nor injectivity. A four-point prefix with no successor on the last label is "OUT_OF_SCOPE for the closed-carrier theorem." The Rust algorithms "are not extracted from or formally verified by these Lean theorems."
- depends_on: the handoff attachment *Codex implementation handoff: exact comparison propagation* (SHA-256 `007213a435951dee3427dd47111b963da9ed75face62880918a74eb9bfd3f33e`); the constructive rationals `Q` of `FiniteHermitianization.lean`; `RationalMatrix` in `code/rust/src/po/core_types.rs`. Inspected `DaggerObserverPairing.lean` and `FiniteHermitianization.lean` do not prove this theorem.
- gap: Without finite dimension the successor shift on `Nat` with the Kronecker kernel is injective but not surjective (`infinite_shift_misses_initial_class`). Completeness of a kernel basis "cannot be replaced by checking a few supplied null vectors." Withholding `K(x0,x3)` leaves enlarged PSD as an admissibility premise or a conditional completion; feeding the predicted entry back "does not independently certify a prediction about a missing observation." Full-workspace Rust tests and hardware gates were not run, and the broad checks were not rerun on the later PR base.

### experiments/z_jhc/dag_derivations/29_computation/der_11000_peel_one_form.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_11000_peel_one_form.md` pinned at [dag/derivations/29_computation/der_11000_peel_one_form.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_11000_peel_one_form.md)
- statement: On a finite carrier with a supplied addition and a symmetric Bool form `T` additive in each argument, `Peel T S k` — null, or cut by one true row `T p q` and peel at `k` — agrees with being cut to a null set by at most `k` additive forms, when `S` is closed (`peel_iff_valid`). The form of `x1 x2 x3` on bit triples "peels at 1 and is not valid at 0."
- scope: Lean checks soundness and completeness of row peeling. It does not check the three candidate-count statements that make the Rust search polynomial for fixed `k`. "Nothing is said for `k` growing with `n`." No literature search was made and "no novelty is claimed."
- depends_on: none named as a prior derivation node. The checks are in `lean4/Computation/PeelOneForm.lean` (no imports) and `code/rust/src/spine/information/peel_one_form.rs`. The three prune statements are recorded open as `OWE-9000`.
- gap: The open prune claims are: a `(k+1)`-dimensional `W` transverse to the radical meets a codimension-`k` null set outside the radical; contraction by a point of that null set has rank at most `2k`; a nonzero alternating form in the ideal of `U = K^perp` has a row in `U`. The branch count then grows like `2^(3k^2/2)`. On 64 variables the `k = 4` answer uses a sampling shortcut rather than the complete search.

### experiments/z_jhc/dag_derivations/29_computation/der_12900_check_against_blind_search.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_12900_check_against_blind_search.md` pinned at [dag/derivations/29_computation/der_12900_check_against_blind_search.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_12900_check_against_blind_search.md)
- statement: On one declared cost model — one unit per mark compared, list cell walked, and mark written — checking a reach certificate costs at most `5(N+1)^3` when `N` bounds the rule count, side length, and the lengths of the start, target, and certificate (`checkC_cost_cubic`), while a refusing blind enumeration makes exactly `(R(B+1))^n` checks.
- scope: "No lower bound for any search algorithm is stated." Completeness holds only for the declared length `n` and offset bound `B`. "OWE-51 (P versus NP) and OWE-119 (search over a family of presentations) are not answered." Another unit-cost model gives other constants; only the shape of the bounds is carried.
- depends_on: the reach-certificate functions of `DER-702` (`stripC`, `getC`, `dropC`, `applyMoveC`, `runC`, `checkC`); Milestone 9 of the ten milestones. The edges to `OWE-51` and `OWE-119` are `motivates_bridge`.
- gap: A search lower bound would need "a task, a comparison class and a cost measure," and "none is fixed here." "Reach under an arbitrary rule list has no certificate length bound given in advance."

### experiments/z_jhc/dag_derivations/29_computation/der_12901_sign_reversing_involution.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_12901_sign_reversing_involution.md` pinned at [dag/derivations/29_computation/der_12901_sign_reversing_involution.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_12901_sign_reversing_involution.md)
- statement: For a duplicate-free list, an involution of that list, and an integer weight reversed off the fixed points, "only fixed points keep their weight": the signed sum equals the sum over fixed points, and equals the fixed-point count when the weight is `1` there. On the cubic `(-1)^(x0 x1 x2)` the reversing flip gives signed sum `6`, read as a count with no signs.
- scope: "It does not address the sign problem, and P versus NP (OWE-51) stays open." The involution is supplied. A flip of `x0` that does not reverse the weight is a countermodel: signed sum `6` against an empty fixed sum `0`.
- depends_on: written from the idea of TFQM `FSP-INVOLUTION-PAIR-CANCELLATION`, "whose source was not read or copied"; the fixture `6` is `DER-193`'s `S = 6` for the same cubic. Checked in `lean4/Computation/SignCancellation.lean`.
- gap: "Finding a sign-reversing involution, or one with few fixed points, is a search problem. It is not addressed here." For degree-3 signed sums in general that search "would bear on the #P-hard counting cited in DER-193."

### experiments/z_jhc/dag_derivations/29_computation/der_12902_counted_np_verifier.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_12902_counted_np_verifier.md` pinned at [dag/derivations/29_computation/der_12902_counted_np_verifier.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_12902_counted_np_verifier.md)
- statement: The counted reach checker of DER-12900, run as the one program of `certModel` on a self-delimiting encoding, accepts a language in P of that model because its step count is at most `5(|bits|+1)^3`. Languages of instances that have an accepted continuation inside that same cubic bound are in NP as DER-191 defines it (`short_witness_np`). The token `[true]` is accepted at cost 1 and "is not an encoding."
- scope: "P versus NP stays open (OWE-51)." The cubic bound is the checking budget of DER-12900, "reused, not a new measure." Cook–Levin (`OWE-52`) is not imported. Agreement with the standard classes (`OWE-62`) is not shown. "The model is not a Turing-machine model (OWE-54)." No lower bound is stated.
- depends_on: `DER-12900` for the counted checker and the cubic budget; `DER-191` for the definitions of NP, a polynomial witness bound, and a polynomial verifier. Milestone 9 of the ten milestones.
- gap: `OWE-10900` asks for a polynomial bound, in the length of the instance, on the bit length of some certificate for every reachable target. "Without it, unbounded reach is not placed in NP of this model." A lower bound would need a task, a comparison class, and a cost measure, and "none is fixed here."

### experiments/z_jhc/dag_derivations/29_computation/der_182_rewriting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_182_rewriting.md` pinned at [dag/derivations/29_computation/der_182_rewriting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_182_rewriting.md)
- statement: For a declared rule relation on words, one step replaces an occurrence of a left side inside a context, `Reach` is the reflexive-transitive closure grown at the end, and a finite rule list is read as a relation. Carried: one step is a reach, reaches compose, a step can be put in front of a reach, and steps and reaches are preserved in a context (`Reach.single`, `Reach.trans`, `Reach.head`, `Step.context`, `Reach.context`).
- scope: "layer operational specification, no physical reading." "Nothing here is stated about P versus NP beyond the declared model." Mathlib's `ReflTransGen` is replaced by an own inductive; the file does not reconstruct a legacy Lean development. Irreducibility is defined as no step applying, but no decision procedure is claimed here.
- depends_on: `OWE-01` supplies the terms `S0_lean_core_host`; the rewriting relation is a core-only restatement of TFQM@`fdf9bbd6` `fm/lean/Studies/GenesisComputation.lean` (`Step`, `Reach`, `inRules`). Children named: `DER-186`, `DER-187`, `DER-188`, `DER-191`. The declared rule relation is an input of every statement.
- gap: The node stops at the relation. Bounded decision, supply growth, Turing simulation, and diagonal halting are left to the named children. The falsification boundary is receipt and mutation failure, not a complexity separation.

### experiments/z_jhc/dag_derivations/29_computation/der_183_boole_from_difference.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_183_boole_from_difference.md` pinned at [dag/derivations/29_computation/der_183_boole_from_difference.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_183_boole_from_difference.md)
- statement: On a two-slot carrier — a fixed-point-free involution `c` and a point `a` such that every element is `a` or `c a` — reading `a` as false gives mutually inverse maps to `Bool` that send `c` to `not`. Difference-and-constant formulas are affine and do not express `and`; `and`/`or`/constant formulas are monotone and do not express `not`. With a NAND, Shannon expansion holds and every `n`-input Boolean function has a NAND formula of size at most `10·2^n − 7`; the map `(x, y) ↦ (x, y xor f x)` is a self-inverse injection that reads `f`.
- scope: "no physical reading." The size bound "is an upper bound for this construction, not a minimum." Without the two-slot hypothesis the transfer to `not` fails. "Nothing here is stated about P versus NP beyond the declared model." Unitarity is not claimed: the edge to `OWE-60` says the reversible embedding is a self-inverse bijection and "unitarity is a further step."
- depends_on: `OWE-01` (`S0_lean_core_host`); `DER-01` (`PrimitiveDifference`, counterpart and difference on the two-slot carrier). The file's named inputs are `two_slot_carrier` and `admitted_conjunction`. Extends toward `DER-185`; motivates `OWE-60`.
- gap: NAND is an extra supplied operation, not obtained from the difference alone. The budget is not shown to be least. Uniform quantum circuits and BQP remain the open bridge `OWE-60`.

### experiments/z_jhc/dag_derivations/29_computation/der_184_binary_coding.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_184_binary_coding.md` pinned at [dag/derivations/29_computation/der_184_binary_coding.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_184_binary_coding.md)
- statement: For the task of injective coding of `N` letters, comparison class fixed-width letter codes into Bool strings, and cost the width `w`, an injective code exists if and only if `N ≤ 2^w` (`code_exists_iff`), so at `N = 2^k` the exact width is `k`. A supplied letter index below `2^w` with a partial inverse makes the word code a monoid map of length `w|word|`, decoded by a fuel-bounded decoder and injective; width `0` collapses words over one letter.
- scope: "Counting form only: no entropy or probability statement (that is owed, OWE-59)." "no physical reading." "Nothing here is stated about P versus NP beyond the declared model." The legacy width `clog N + 1` is one more than this letter-code floor needs; that is a comparison with the legacy width, not an entropy theorem.
- depends_on: `OWE-01` (`S0_lean_core_host`); `DER-26` (`pigeonhole_inj_le` from `ProfilePreorderAndGenerator`). Reconstructs TFQM@`fdf9bbd6` COMP-C8. The file's named inputs are `letter_enumeration` and `two_separated_marks`. Motivates `OWE-59`.
- gap: `OWE-59` remains: "Shannon entropy and the coding theorems need a real-number host." For words, the least decoding width at one letter is the legacy width `1`, which is separate from the letter-code floor `k` at `N = 2^k`.

### experiments/z_jhc/dag_derivations/29_computation/der_185_circuit_counting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_185_circuit_counting.md` pinned at [dag/derivations/29_computation/der_185_circuit_counting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_185_circuit_counting.md)
- statement: If the number of NAND straight-line circuits on `n` inputs with `s` gates is strictly less than `2^(2^n)`, some truth table of length `2^n` is computed by no such circuit (`shannon_counting`). The count is `(∏_{i<s}(n+i)^2)·(n+s)`, bounded by `(n+s)^(2s+1)`. Decided: some 4-input function needs at least 3 gates (`circuitCount 4 2 = 2400 < 65536`); the exact count at `n = 5` reaches `s = 5` while the bound reaches only `s = 4`; no one-gate circuit on 2 inputs computes xor.
- scope: Claims are meant for `n ≥ 1`; at `n = 0` no circuit is well formed. The count "over-counts NAND-equivalent circuits by about `2^s`, which only weakens the bound." At `n = 1`, `s = 3` there are 144 circuits and every one of the 4 tables is computed, so the conclusion of `shannon_counting` fails there. "The asymptotic `2^n/n` form (Shannon 1949) and the matching upper bound (Lupanov 1958) are imported, not derived." No physical reading, and nothing is stated about P versus NP beyond the declared model.
- depends_on: `OWE-01` (`S0_lean_core_host`); `DER-183` is cited, not imported, as the NAND-formula source. Named modelling inputs: `nand_straight_line_model`, `truth_table_order`. Motivates `OWE-59`.
- gap: The Shannon asymptotic and Lupanov's matching upper bound are cited and not carried. The obstruction is only the counting form of the Shannon bound; entropy still needs a real-number host (`OWE-59`). The pigeonhole does not name a particular missing function except in the xor one-gate enumeration.

### experiments/z_jhc/dag_derivations/29_computation/der_186_word_rewriting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_186_word_rewriting.md` pinned at [dag/derivations/29_computation/der_186_word_rewriting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_186_word_rewriting.md)
- statement: On the custody copy of the Genesis event step, unary separation of data is a decidable search over admitted unary forms, and the canonical regime with `n` data and `n−1` diagonal unary instances is pairwise separated and replayed from the empty regime in `n + 2(n−1)` steps. Bounded reach over a complete enumerated alphabet is decided by an explicit search whose three-valued verdict is sound: reachable gives a reach, unreachable (when the alphabet is complete) gives no reach at any length, and `boundExceeded` records escape past the length bound. If births strictly exceed deaths, the supply satisfies `s n ≥ s 0 + n`.
- scope: "no physical reading," and nothing is stated about P versus NP beyond the declared model. "No minimum is claimed: n-1 forms is the cost of the construction, and the fuel is sufficient, not least." A regime that reaches every length "is closed at no bound." Completeness of the alphabet, injectivity of renaming, and the births are each needed, with countermodels. Mark2, the identity convention, context counts, and the atlas arity count `|u|+|v| = a−1` "are not carried."
- depends_on: `OWE-01` (`S0_lean_core_host`); `DER-182` (`Step`, `Reach`, `Irreducible`). Named inputs: the custody copy of `stepE`, a declared rule list, an enumerated alphabet, a declared length bound, and supplied births. Motivates `OWE-56`.
- gap: "unbounded fresh-mark supply stays the declared property UnboundedSupply (O06)." The right-runner instance is left to slice C05. Births are an input; with `d = b = 0` the growth bound fails.

### experiments/z_jhc/dag_derivations/29_computation/der_187_turing_rewriting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_187_turing_rewriting.md` pinned at [dag/derivations/29_computation/der_187_turing_rewriting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_187_turing_rewriting.md)
- statement: For an own list-tape TM0, a machine step is one rewrite step on every word representing the configuration, and conversely, up to the blank-padding relation `CfgEq`. The machine halts from `c` if and only if some word reachable from a representing word is irreducible. A right-runner reaches words of length `n+4` for every `n`, so no length bound holds on its reach set, and it never halts; `writeOne` does halt.
- scope: "no physical reading." `rep_unique` concludes `CfgEq`, not equality of list configurations. `halts_iff` and `step_bwd` need the representation hypothesis: the empty word is irreducible for the runner, which never halts. "No minimum is claimed; the mark count is an exact count of the declared mark type." Nothing is stated about P versus NP beyond the declared model.
- depends_on: `OWE-01`; `DER-182`. Reconstructs TFQM@`fdf9bbd6` `GenesisCompTM.lean`. Named inputs: the declared machine and blank, `CfgEq`, two end markers, and explicit enumerations `gs`, `qs`. Motivates `OWE-54`, `OWE-55`, and `OWE-56`. Extends toward `DER-188` and `DER-190`, cited not imported.
- gap: Still open: "the link of ReachBounded to the bounded verdict of the word-rewriting slice, a fixed interpreter machine in the rewriting model (O05), the TM0 step-count cost model (O04)." The right-runner's fresh blank at every step is the host term `OWE-56`, not a proved unbounded supply.

### experiments/z_jhc/dag_derivations/29_computation/der_188_diagonal_halting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_188_diagonal_halting.md` pinned at [dag/derivations/29_computation/der_188_diagonal_halting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_188_diagonal_halting.md)
- statement: "Claim label: CONDITIONAL on fixed_interpreter_in_rewriting_model (OWE-55)." For a declared program system and a declared class of allowed Bool deciders, if every allowed predicate on codes is realized as a halting row and the class is closed under the flipped diagonal, no allowed pair decider is correct even only on quoted codes (`pair_halting_no_allowed_decider`). The same shape, applied to normal-form reach, is undecidable relative to that class only when the fixed-interpreter bundle is supplied (`nfReach_undecidable_of_fixed_interpreter`).
- scope: "no concrete machine model" in the headline, and "it is not unconditional undecidability." "No minimum or lower bound is claimed." The composition with C05 "is not stated in this module, which does not import C05." Finite-marks statements, the TM2 output form, and `halting_transport_instance` are not carried. Nothing is stated about P versus NP beyond the declared model.
- depends_on: `OWE-55` (`fixed_interpreter_in_rewriting_model`); `OWE-01`; `DER-182`; `DER-108` (`diagFlip`, `diagFlip_ne_row`). `DER-17` and `DER-187` are cited, not imported. Motivates open `OWE-57` and `OWE-63`.
- gap: The fixed interpreter in the rewriting model remains owed (`O05` / `OWE-55`). "Reading it as non-computability of normal-form reach needs the computable-class bridge (OWE-63)." Output decoding of that interpreter "is open" (`OWE-57`): "halting equivalence alone is carried; the output form is open." A Bool fixture meets the owed bundle with constant deciders while `isEmpty` decides the predicate outside that class.

### experiments/z_jhc/dag_derivations/29_computation/der_189_authorization_boundary.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_189_authorization_boundary.md` pinned at [dag/derivations/29_computation/der_189_authorization_boundary.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_189_authorization_boundary.md)
- statement: A decision that reads only a report is totally correct only if validity is constant on report fibers, so one fiber with two validity values blocks every report-only decision, while the identity report decides every validity. Under a supplied `NoTotalDecider` premise, a terminalizer is not both acceptance-sound and acceptance-complete, and not acceptance-sound, rejection-sound, and closed. Report-only authorization "does not depend on its site labels."
- scope: "no physical, organizational or LLM reading." "no Rice or halting theorem." Site separation is neither needed nor sufficient for the toy authorization; "the only content is the report adequacy of the complete report and the split fiber of the collapsed one." The Bool extensions "read only the carrier type of the primitive, not mark or zero, so this is not a fact about difference structure." "No minimum is claimed." A finite closed terminalizer on Bool remains possible.
- depends_on: `OWE-01`; `DER-05` (`ZeroEquivalence.Kernel`); `TFQ-0684` cited, not imported. Transport theorems of `GlobalLift.lean` are left to C06. Extends toward `DER-190`.
- gap: `Decides` and `NoTotalDecider` are restated locally; the transport that would move them is C06 and is not proved here. Each blocking hypothesis is necessary only by the listed Bool countermodels, and the quotient decision exists only when validity is constant on `ZeroRel` classes.

### experiments/z_jhc/dag_derivations/29_computation/der_190_authorization_machines.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_190_authorization_machines.md` pinned at [dag/derivations/29_computation/der_190_authorization_machines.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_190_authorization_machines.md)
- statement: For a direct machine with a halt state, one step returns halted exactly when the state is the declared halt state, and a fuel-bounded evaluator then stays halted; a syntactic halt does not select the accept-versus-leave-open policy. A control-only report and an always-unread report each fail to decide a content contract that a reading observer decides on halting presentations. Replay equality is structural: a replayed status requires the bound submission, and verification ignores the self-pass field.
- scope: The file states "no Turing completeness, no fixed interpreter, no halting, Rice or P versus NP statement." "Replay equality is structural, not a digest." `blank_symbol_is_not_option_absence` is Option-constructor disjointness "with no model content." "No minimum is claimed." Nothing here is a physical reading.
- depends_on: `OWE-01`. `DER-189` and `DER-187` are cited, not imported. Named inputs: Nat tokens, Int heads, total tapes, left-biased lookup, the fuel bound, and the declared fixtures.
- gap: The encoder/decoder round trip and the report obstructions are fixture-scoped. No digest, custody, or cryptographic claim is made, and syntactic halt still does not choose a terminal policy (`terminal_policy_is_not_selected_by_verification`).

### experiments/z_jhc/dag_derivations/29_computation/der_191_poly_time_classes.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_191_poly_time_classes.md` pinned at [dag/derivations/29_computation/der_191_poly_time_classes.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_191_poly_time_classes.md)
- statement: "DERIVED_CONDITIONALLY." Budgets `f n ≤ c (n+1)^k` are closed under sum, product, and composition, and `2^n` is not polynomially bounded. Over a declared cost model, P is the languages decided within such a step bound and NP is the languages with a witness of length at most `c(|x|+1)^k` accepted by a P-verifier; P is contained in NP, and both transport along a polynomial round trip. `PEqualsNP` holds in the degenerate `fnModel`, so it "is not the Clay question."
- scope: "no physical reading." The growth comparison of `2^n` "is not a lower bound for any task." Choice replay has "no time bound for the replay, no bit size of the choice sequence and no link to NP or CostModel." "NP membership of the reach language in the cost model itself is not stated." Cook–Levin and NP-completeness are not stated. Nothing is stated about P versus NP beyond the declared model.
- depends_on: `OWE-54` (`tm_cost_model_laws`); `OWE-01`; `DER-182`. Reconstructs `19L57G1` `Budgets.lean` and prose of the atlas propositions that have no Lean. Motivates `OWE-51`, `OWE-52`, and `OWE-62`.
- gap: The Turing-machine instance of the cost-model laws is owed (`O04` / `OWE-54`); because `run` is total, that instance "must use clocked or halting programs." Reading these classes as the standard P and NP needs that instance and, separately, `OWE-62`. `fnModel` meets the laws and collapses the classes. The polynomiality hypotheses of transport "are not shown to be needed."

### experiments/z_jhc/dag_derivations/29_computation/der_192_tag_colouring.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_192_tag_colouring.md` pinned at [dag/derivations/29_computation/der_192_tag_colouring.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_192_tag_colouring.md)
- statement: A `b`-bit tag on `n` vertices exists if and only if a proper `2^b`-colouring exists, and one apex vertex turns `k`-colourability into `(k+1)`-colourability. With every endpoint below `n`, a one-bit tag exists if and only if every closed walk of the all-negative signing is even. "Frustration of the all-negative signing equals `|E|` minus maximum cut": `frustration n (negSign es) = |E| - maxCut n es`, and the minimum is attained.
- scope: "no complexity or running-time claim." "no time bound is a theorem." One apex step is stated and "iteration not carried." Prop 4.2 (switching normal form and class count) is not carried. NP-completeness of `q`-colouring for `q ≥ 3` and of MAX-CUT is "imported, not carried." Nothing is stated about P versus NP beyond the declared model.
- depends_on: `OWE-01`; `DER-155` (`SignedGraphBalance`, `RootPaths`, switchings). Motivates imported `OWE-53` and open `OWE-58`.
- gap: The well-formedness hypotheses are necessary: on `n = 0` the triangle is 2-colourable while `twoColB` is false, and several checks fail without `RootPaths` or `WF`. `OWE-58` (the Phi1 coefficient dichotomy) is not answered here; only the F2 identity of frustration with edges minus max cut is carried.

### experiments/z_jhc/dag_derivations/29_computation/der_193_signed_sum_count.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_193_signed_sum_count.md` pinned at [dag/derivations/29_computation/der_193_signed_sum_count.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_193_signed_sum_count.md)
- statement: For an F2 polynomial `p` of `m` monomials on `n` variables, the checks-script CNF over `n+2m` variables has width at most `max(degree p + 1, 3)` and, for well-formed `p`, a model count equal to the number of zeros of `p`. The signed sum `S(p) = Σ_x (−1)^{p x}` equals `2·#models − 2^n`. The cubic `x0 x1 x2` has 7 models and `S = 6`.
- scope: "no complexity or physical reading." "No minimum is claimed: the counts are upper bounds on the size of this one construction." "no explicit bijection between models and zeros is stated." Degree-2 polynomial time and #P-hardness of degree-3 signed sums are "imported, cited only." "The reported ETH refutation and Conditional 5.2 are not used." A constant-term sign remark is not carried.
- depends_on: `OWE-01`. `DER-01` is cited, not imported. Motivates imported Cook–Levin `OWE-52`. Encoding inputs: Nat indices, the checks-script variable layout, `allVecs`, and an `Int` signed sum.
- gap: "OPEN/OWED: any counting algorithm and its cost, the imported hardness results." Well-formed indices are required: an index `≥ n` gives 2 models against 1 zero. The clause bound is for this construction, not a least CNF.

### experiments/z_jhc/dag_derivations/29_computation/der_194_fault_tolerance_recurrences.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_194_fault_tolerance_recurrences.md` pinned at [dag/derivations/29_computation/der_194_fault_tolerance_recurrences.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_194_fault_tolerance_recurrences.md)
- statement: On declared recurrences with cleared denominators, the repair queue `q_{t+1} = max(0, q_t + d)` is bounded for every start if and only if `d ≤ 0`, and is exactly linear when the start and drift are nonnegative. Concatenation `p_{k+1} = c p_k^2` tends to zero if and only if `C P < E F`, is the fixed point `1/c` at ratio `1`, and diverges when the ratio is greater than `1` and the denominators are positive. A conditional viability certificate is met by declared toy numbers.
- scope: "the models are declared recurrences, not physics, and nothing is said about any device, code or noise model." The drift form reads as `r ≥ λ/((1−g)κ)` "only under `g < 1`, `κ > 0`." Block-size overhead cases and atlas sections 2.6–2.7 (trace distance, complex matrices) "are not carried."
- depends_on: `OWE-01`. Reconstructs TFQM@`fdf9bbd6` `QcRepairQueue.lean`, `QcConcatenation.lean`, and `QcSelfObstruction.lean`. Named input: `ClearedDenominators`. Motivates `OWE-61`.
- gap: "OWED: sections 2.6–2.7 trace distance and Bloch decay; the block-size overhead cases." The passage from a rational amplitude bound to a natural `U` is argued in the docstring and "not formalised." `E k > 0` is needed for the overhead criterion.

### experiments/z_jhc/dag_derivations/29_computation/der_363/evidence/fixed_basis_fit_worked_example.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_363/evidence/fixed_basis_fit_worked_example.md` pinned at [dag/derivations/29_computation/der_363/evidence/fixed_basis_fit_worked_example.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_363/evidence/fixed_basis_fit_worked_example.md)
- statement: "The fitting problem's variables and feasible set depend on which part is admitted (fixed in advance, at a stated price) and which part is searched." Admitting the basis `U` leaves a problem linear in the remaining `G = w w^T`, with a convex relaxation; "no separation of complexity classes is established here." The exact Rust fixture checks that algebra on two synthetic rational instances, not on the 76-orbital case.
- scope: "It is not a complexity result and it says nothing about P versus NP ([OWE-51] is unchanged)." "PROVED here means a short written argument in this note; none of it is checked in Lean." Float64 measurements "are not lower bounds" and "are not reproduced in this repository." "No semidefinite program is solved." General tensor NP-hardness is cited (Håstad 1990; Hillar and Lim 2013) and not re-proved, and "supplies no reduction for this structured free-U family."
- depends_on: the exact fixture is `DER-363`; the open question of section 8 is `OWE-119`. The checker is `code/rust/checks/checks_g07/src/check_fixed_basis_fit.rs`.
- gap: "Choosing U is an additional search whose cost must be accounted for. Neither its hardness nor a transfer of hardness into U is established here." `OWE-119` stays open: a statement needs "a declared problem, a declared family, a cost model and a comparison class; none of these is fixed yet." "No count of steps, bits or time for finding a U is recorded, so the price is named and not yet measured." The fixture "says nothing about how hard any search is" and does not touch the 76-orbital case.

### experiments/z_jhc/dag_derivations/29_computation/der_363_fixed_basis_fit_fixture.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_363_fixed_basis_fit_fixture.md` pinned at [dag/derivations/29_computation/der_363_fixed_basis_fit_fixture.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_363_fixed_basis_fit_fixture.md)
- statement: On two synthetic instances in exact rational arithmetic, the one-block model equals `M(w w^T)`, `M` is linear in symmetric `G` and not linear in `w`, the squared error is convex on segments, and the true `G` is a rank-`C` positive-semidefinite zero-residual solution of `A g = c`. On independent projectors (instance A, rank `K = 5`) that `G` is the only solution; on dependent projectors (instance B) `G + t k k^T` keeps the residual and raises the rank.
- scope: "The node is a finite computation in exact rational arithmetic on two synthetic instances. It is Rust only; there is no Lean module." "No minimum or lower bound is stated for any task." "Not a statement for all `n`, `B`, `C`." "No semidefinite program is solved, and no search cost is measured." The cited tensor-rank hardness "is not used here, and no reduction to this structured family is given." "the node has no bearing on `OWE-51`."
- depends_on: `OWE-01` (named even though no Lean is used); the worked example `der_363/evidence/fixed_basis_fit_worked_example.md`; motivates `OWE-119`. Checker: `code/rust/checks/checks_g07/src/check_fixed_basis_fit.rs`.
- gap: The expansion and convexity arguments "are not checked in Lean. The fixture checks the instances." Fixing the basis changes the problem, so no free-basis instance is solved. Float64 measurements in the atlas entry are not reproduced.

### experiments/z_jhc/dag_derivations/29_computation/der_44977_witnessed_difference_erasure.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44977_witnessed_difference_erasure.md` pinned at [dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md)
- statement: "Over two fixed readout poles (`Bool`), erasing one witness bit per 3-occurrence difference report separates bipartite parity checking (`DER-155`, `DER-192`) from clocked nondeterministic computation (`DER-16200`, `DER-16210`)." Six punctured-Fano reports force `a = b = c` with interior multiplicity 5 on boundary-agreeing assignments, all seven Fano reports are unsatisfiable, and a 7-report negation gadget compiles signed NAE-3-SAT and clocked `LocalTableau.Machine` acceptance to monotone `AllMixed` reports of length `22 * nClauses`.
- scope: The exact `×5` law needs the boundary-equality filter; unfiltered counting gives `countModels 7 fanoPatch = 10 = 5 × 2`, not `5 × 8`. Strict 3-uniform linearity is established only for the individual `negGadget`, not for the compiled reports, which inherit repeated ports such as `(flag, bot, bot)`. "No lower bound on general polynomial-time algorithms is established, and `OWE-51` remains open."
- depends_on: terms `S0_lean_core_host`; fed by `DER-155`, `DER-192`, `DER-16200`, and `DER-16210`. Feeds `DER-44978`, `DER-44979`, `DER-44980`, `DER-44982`, and `DER-44983`. Motivates a bridge to `OWE-51`. Lean: `lean4/Computation/WitnessedDifferenceErasure.lean`.
- gap: `OWE-51` stays an open proof obligation. The separation is this compilation and the parity reading of marked reports (satisfiable iff the induced graph is 2-colourable), not a proved gap between polynomial time and the clocked machine.

### experiments/z_jhc/dag_derivations/29_computation/der_44978_difference_patch_algebra.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44978_difference_patch_algebra.md` pinned at [dag/derivations/29_computation/der_44978_difference_patch_algebra.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44978_difference_patch_algebra.md)
- statement: A decidable `k`-ary Boolean relation is boundary-realizable by a finite monotone 3-occurrence witnessed-difference patch, repeated ports allowed, if and only if it is invariant under global pole flip. A 5-vertex non-linear patch forces binary equality with multiplicity 4, and a 2-edge tree on 4 boundary ports has multiplicity histogram `0:2, 1:10, 2:4`.
- scope: Any relation with `R (!b) ≠ R b` is excluded. "`BoundaryRealized` here permits repeated ports and non-unit multiplicities." "Uniform constant-factor counting compression does not hold across arbitrary boundary patches, and realizing arbitrary pole-flip-invariant relations does not fix minimum patch size."
- depends_on: terms `S0_lean_core_host`; fed by `DER-44977` via `negGadget`. Feeds `DER-44979`, `DER-44980`, and `DER-44982`. Motivates a bridge to `OWE-51`. Lean: `lean4/Computation/DifferencePatchAlgebra.lean`.
- gap: "Minimality of patch vertex/edge counts across general arities is not claimed; `OWE-51` stays `OPEN_PROOF_OBLIGATION`." Strict linearity and `×1` parsimony are left to `DER-44982`.

### experiments/z_jhc/dag_derivations/29_computation/der_44979_local_replacement_obstructions.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44979_local_replacement_obstructions.md` pinned at [dag/derivations/29_computation/der_44979_local_replacement_obstructions.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44979_local_replacement_obstructions.md)
- statement: Punctured-Fano replacement is incomplete: both non-linear `K_5^{(3)}` and the linear affine plane `AG(2,3)` (9 vertices, 12 lines) are unsatisfiable and contain no 7-vertex, 6-triple subpatch. Deleting two intersecting lines yields a 10-line Fano-free patch forcing `a = b = c` with one interior assignment, an exact `×1` compression. On Boolean support, every finite 3-uniform hyperforest is satisfiable and 3-boundary transparent, "fixing `|B| = 4` as the exact arity threshold for acyclic Boolean-support forcing."
- scope: A single line deletion of `AG(2,3)` stays unsatisfiable. Acyclic patches exclude no assignment on 2 or 3 non-edge boundary ports; exact multiplicity already sees structure at `|B| = 2`. "A Boolean-support rewrite engine limited to punctured-Fano contractions or acyclic non-edge rules of arity `|B| ≤ 3` cannot decide arbitrary linear 3-uniform difference hypergraphs."
- depends_on: terms `S0_lean_core_host`; fed by `DER-44977` and `DER-44978`. Feeds `DER-44980`, `DER-44982`, and `DER-44984`. Motivates a bridge to `OWE-51`. Lean: `lean4/Computation/LocalReplacementObstructions.lean`.
- gap: Lower bounds for weighted or exact-multiplicity replacement "require their own analysis (`DER-44984`)." Existence of 3-chromatic hypergraphs of arbitrarily high girth is "cited as imported combinatorics, not mechanized." `OWE-51` stays open.

### experiments/z_jhc/dag_derivations/29_computation/der_44980_erasure_counting_and_barriers.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44980_erasure_counting_and_barriers.md` pinned at [dag/derivations/29_computation/der_44980_erasure_counting_and_barriers.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44980_erasure_counting_and_barriers.md)
- statement: Global pole negation is a fixed-point-free involution on nonempty bitvectors that preserves `AllMixed`, so total model counts are twice `halfCount` and hence even, and every pole-flip sign-reversing sum vanishes by `DER-12901`. Mod-2 and mod-5 readings of `halfCount` are blind to satisfiability when a punctured Fano patch has a sealed interior (`halfCount = 5 ≡ 0 (mod 5)` for a satisfiable patch, and `0` for the unsatisfiable complete Fano).
- scope: Touching an interior port can break the `×5` orbit: `fanoBreached7Nat` has `halfCount = 4`, not divisible by 5, and the linear breach has `halfCount = 1`. `ag23Ten` keeps `halfCount = 1`. The file "obstructs" treating mod 2 or mod 5 of `halfCount` as a complete satisfiability indicator, or claiming mod-5 divisibility once ambient reports touch the interior.
- depends_on: terms `S0_lean_core_host`; fed by `DER-12901`, `DER-44977`, `DER-44978`, and `DER-44979`. Feeds `DER-44981` and `DER-44991`. Motivates a bridge to `OWE-51`. Lean: `lean4/Computation/ErasureCountingAndBarriers.lean`.
- gap: "Does not establish `#P`-hardness or permanent-counting lower bounds; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44981_cost_model_independence.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44981_cost_model_independence.md` pinned at [dag/derivations/29_computation/der_44981_cost_model_independence.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44981_cost_model_independence.md)
- statement: Paired with `fnModel_PEqualsNP` from `DER-191`, the proposition `PEqualsNP M pair` is independent of the four declared `PolyTimeClasses` structures. A finite-AST adaptive bounded-query oracle algebra with an explicit stage-diagonalizing oracle instantiates all four and places `searchLang diagOracle` in NP and outside P (`diag_not_PEqualsNP`, `pequalsnp_independent_of_costmodel_laws`).
- scope: The countermodel "is not a full unbounded-loop oracle Turing-machine Baker-Gill-Solovay theorem on `StandardTapeClasses`." "Any argument using only the abstract `PolyTimeClasses` laws cannot decide `PEqualsNP`." It motivates a bridge to `OWE-51` without settling it.
- depends_on: terms `S0_lean_core_host`; fed by `DER-191` and `DER-44980`. Lean: `lean4/Computation/CostModelIndependence.lean`.
- gap: "Full unbounded-loop oracle Turing-machine separation over `StandardTapeClasses` (`DER-16233`) remains a separate follow-up; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44982_parsimonious_patch_algebra.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44982_parsimonious_patch_algebra.md` pinned at [dag/derivations/29_computation/der_44982_parsimonious_patch_algebra.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44982_parsimonious_patch_algebra.md)
- statement: Every decidable `k`-ary Boolean relation is realized by an explicitly finite, strictly 3-uniform, strictly linear monotone witnessed-difference patch with a unique interior extension on allowed boundary tuples, and none on forbidden tuples, if and only if the relation is invariant under global pole flip. At arity 3, all 16 pole-flip-invariant masks are realized on 27 vertices with 30–34 strictly linear triples.
- scope: A relation that fails pole-flip symmetry has no such realization. Standard Tseitin NAE splitting fails `×1` parsimony (multiplicity 2 when both halves are already mixed), so the 3-clause gate `relOr3` is required. The characterization "does not claim minimum patch size or resolving `OWE-51`."
- depends_on: terms `S0_lean_core_host`; fed by `DER-44977`, `DER-44978`, and `DER-44979` (`ag23TenPatch`). Feeds `DER-44986`, `DER-44990`, and `DER-44991`. Lean: `lean4/Computation/ParsimoniousPatchAlgebra.lean`.
- gap: "Minimality of vertex/triple count for general `k`-ary relations is not claimed; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44983_fano_retraction_and_matchgates.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44983_fano_retraction_and_matchgates.md` pinned at [dag/derivations/29_computation/der_44983_fano_retraction_and_matchgates.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44983_fano_retraction_and_matchgates.md)
- statement: The 6-report punctured Fano patch has a surviving-line interface realizing `mixedBit`, and a three-rotation parallel cover multiplies exact model counts by `3^m`. Under explicit polynomial-time finite-test and recoding hypotheses, polynomial-time reduction of every NP language to the fixed 3-bit deleted-line Fano target is equivalent to `PEqualsNP`. An explicit section coexists with failed `DeltaCongruent` under the exchange sign `(-1)^((u xor a)(v xor a))`. On the easy `m`-link loose NAE chain, every cover of the `2·3^m` legal readouts by binary affine subspaces needs at least `(3/2)^m` sectors.
- scope: Zero Pfaffian residual of the two pinned summands does not give zero residual for the unpinned ordinary fan, "the Pfaffian constraint is quadratic." Planar FKT contraction is cited (Kasteleyn 1967; Valiant 2002; Cai–Gorenstein 2014) and "is not mechanized here." `universality_iff_pequalsnp` is conditional on its declared cost-model hypotheses. Two disjoint crossings do not cancel to one term. `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; fed by `DER-191`, `DER-16038`, and `DER-44977`. Feeds `DER-44992`. Lean: `lean4/Computation/FanoRetractionAndMatchgates.lean`.
- gap: "General planar matchgate FKT contraction (`O(n^?)`) is cited as external (`IMPORTED`); `OWE-51` stays `OPEN_PROOF_OBLIGATION`." The affine-cover lower bound is for this chain and this comparison class of binary affine sectors, not a Turing-machine time lower bound.

### experiments/z_jhc/dag_derivations/29_computation/der_44984_replacement_cost_and_reversal_barrier.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44984_replacement_cost_and_reversal_barrier.md` pinned at [dag/derivations/29_computation/der_44984_replacement_cost_and_reversal_barrier.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44984_replacement_cost_and_reversal_barrier.md)
- statement: Boolean-support replacement and natural-number replacement are both sound for refutation and already separate on one edge `NAE(0,1,2)`: a flat all-true support table against the count table `(1, 2, 2, 1)`, at the same peak arity 3 and 12 entries. Support replacement is identically true on every 3-port non-edge boundary of a finite 3-uniform hyperforest, and refutes the complete Fano at peak arity 7 and 599 entries. For `×1` equality assemblies, a `t`-copy chain reverses with at most 2 simultaneous violated reports for every `t`, while a `t`-copy star forces peak defect at least `t`, and the 3-regular Petersen assembly (10 vertices, 15 edges, 150 reports) forces at least 5.
- scope: Private port 4 occurs in four reports on a single graph edge of degree one, so there is no global `3d` degree bound. Projecting one port twice gives weight 2 where the true extension count is 1, obstructing an exact model-count reading of unrestricted count-replacement trees. "neither yields a super-polynomial lower bound on arbitrary deterministic Turing machines, and `OWE-51` remains open." The barrier charges simultaneous violated reports along single-occurrence-flip paths, a local-search cost, not a machine-time cost.
- depends_on: terms `S0_lean_core_host`; fed by `DER-44979` (`ag23TenPatch`, hyperforest transparency). Lean: `lean4/Computation/ReplacementCostAndReversalBarrier.lean`.
- gap: "Infinite explicit bounded-degree expander families (e.g., Margulis / Ramanujan graphs mechanized in Lean) and super-polynomial lower bounds for `CountDeriv` on high-treewidth instances remain open follow-up targets; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44985_witnessed_occurrence_cost.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44985_witnessed_occurrence_cost.md` pinned at [dag/derivations/29_computation/der_44985_witnessed_occurrence_cost.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44985_witnessed_occurrence_cost.md)
- statement: For any declared calculus `(M, pair)`, `PEqualsNP` holds precisely when erasing a polynomially bounded second end from any polynomially checkable relation leaves a relation decidable in polynomial cost. With run charge fixed at exact output length, `fnModel` has both `InP` and `NP` equivalent to decidability and satisfies `PEqualsNP`, while `oOutLenModel diagOracle` meets the same four structures and the same charge yet places `searchLang` in NP and outside P. Fibre decision, ordinary section, and equivariant section are three targets: the punctured-Fano boundary has 0 colourings fixed by global flip, 25 ordinary sections, and 5 pole-flip-equivariant sections.
- scope: The separation obstructs "attributing `fnModel_PEqualsNP` to output-length run charge alone rather than permitted program grammar," and obstructs reading section existence as fibre decision or reading the absence of fixed full colourings as the absence of equivariant sections. It motivates a bridge to `OWE-51` without settling it.
- depends_on: terms `S0_lean_core_host`; fed by `DER-191`, `DER-44977`, and `DER-44981`. Lean: `lean4/Computation/WitnessedOccurrenceCost.lean`. The open note points at `DER-16233`, `OWE-54`, `OWE-62`, and `DER-44987`.
- gap: "Identifying which concrete local maps preserve `InP` decidability after second-end erasure on `StandardTapeClasses` (`DER-16233`, discharging `OWE-54` and `OWE-62`)" remains open. Unbounded-loop oracle-tape relativization is deferred to `DER-44987`. `OWE-51` stays an open proof obligation.

### experiments/z_jhc/dag_derivations/29_computation/der_44986_linear_machine_compiler.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44986_linear_machine_compiler.md` pinned at [dag/derivations/29_computation/der_44986_linear_machine_compiler.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44986_linear_machine_compiler.md)
- statement: This closes the linearity gap left by `DER-44977`: every CNF clause is split into distinct-variable signed NAE-3 clauses, then compiled through `compileLinear` to a strictly 3-uniform, strictly linear pure monotone `AllMixed` hypergraph, equisatisfiable with the input, of exact report count `10 * (|baseVars| + C * M + 3) * (4 + C + Σ|c|) + (4 + C + Σ|c|)`. Every clocked nondeterministic `LocalTableau.Machine` of width `w` and clock `t` compiles to such a hypergraph on the finite carrier `BoundedTableauVar w t`, with clause count at most `w + t * (w * 2^(k+1)) + 1` and max width at most `k+2` when the tap arity is at most `k`.
- scope: Uniform max-width flags leave `U = Σ_c (M − |c|)` unused flags that multiply satisfiable model counts by `2^U` (`4 = 2^1 * 2` on `(y ∨ ¬x) ∧ x` in the later witness). Treating `cnfToLinearMonotone` as `#P`-parsimonious without removing Tseitin split-gate slack and that `2^U` factor is obstructed. Minimum hypergraph size is not claimed. `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; `LocalTableau.Machine` (`DER-16200`); `AllMixed` (`DER-44977`); `StrictlyLinear` / `compileLinear` (`DER-44982`). Feeds `DER-44991`.
- gap: "Sparse `O(|V| + Σ|c|)` symmetry-normalized `#P` counting compilation (`U = 0`, `halfCount = #F`, `unpinned = 2 · #F`) is mechanized in `DER-44991`; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44987_oracle_tape_bgs.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44987_oracle_tape_bgs.md` pinned at [dag/derivations/29_computation/der_44987_oracle_tape_bgs.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44987_oracle_tape_bgs.md)
- statement: On an explicit write-and-query oracle tape that allows unbounded loops and adaptive polynomial-time queries, both directions of Baker–Gill–Solovay (1975) are mechanized. The empty oracle agrees with standard P and NP. A 20-state one-head machine places `oracleSearchLang` in oracle-NP for every oracle. A computable stage-diagonalizing oracle `bgsOracle` has oracle-P unequal to oracle-NP, and a fuel-stabilized collapsing oracle `bgsCollapseOracle` has them equal, so there is an oracle where they differ and an oracle where they agree.
- scope: This obstructs any purely relativizing argument for either `StandardP = StandardNP` or `StandardP ≠ StandardNP`. The empty-oracle case only binds `OraclePEqualsNP (fun _ => false)` to `StandardNP ⊆ StandardP` being equivalent to the oracle statement. It does not settle the unrelativized question.
- depends_on: terms `S0_lean_core_host`; upgrades `DER-44981` onto `StandardTapeClasses` (`DER-16233`) and `UnaryWitnessBudget` (`DER-16220`). Discharges `WDE-15` and its collapsing companion. Motivates a bridge to `OWE-51`.
- gap: "Unrelativized `StandardP` vs `StandardNP` (`OWE-51`) requires non-relativizing (and non-algebrizing) structure and stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44988_count_deriv_lower_bounds.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44988_count_deriv_lower_bounds.md` pinned at [dag/derivations/29_computation/der_44988_count_deriv_lower_bounds.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44988_count_deriv_lower_bounds.md)
- statement: Live-port-indexed contraction evaluates to the exact marginal of the absorbed reports, and the live-port guard blocks the double-projection that turns `(1,2,2,1)` into `(2,4,4,2)`. A `1/3`–`2/3` balanced separator gives `peakArity ≥ b` and `totalEntries ≥ 2^b`. On `k`-wire parallel equality, integer Gaussian elimination forces `ports.length ≥ 2k`, `peakArity ≥ 2k`, and `totalEntries ≥ 2^(2k)`. The positivity map `decide (0 < n)` sends every `CountDeriv` node-for-node onto a `SupportDeriv` of the same ports, peak arity, and total entries, so zero-port positive refutations have the same minimum cost as Boolean support refutations.
- scope: Without the live-port guard the count is not an exact marginal. Positive `Nat` multiplicities give "zero savings" over `SupportDeriv` for 0-port unsatisfiable refutations. Signed addition breaks that shadow because `1 + (−1) = 0`. The chain still runs at `peakArity ≤ 9` and `totalEntries ≤ 9020 * (t + 1)`. This does not by itself lower-bound Turing machines. `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; strengthens `CountDeriv` (`DER-44984`) and `ag23TenPatch` (`DER-44979`). Feeds `DER-44989`, `DER-44990`, and `DER-44992`.
- gap: "mechanizing that `SupportDeriv` width/size lower bound on UNSAT expanders (analogous to Ben-Sasson–Wigderson 1999) remains a natural next target, and `OWE-51` stays `OPEN_PROOF_OBLIGATION`." Any such support lower bound would transfer to unrestricted 0-port `CountDeriv` by the shadow equivalence.

### experiments/z_jhc/dag_derivations/29_computation/der_44989_explicit_expander_family.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44989_explicit_expander_family.md` pinned at [dag/derivations/29_computation/der_44989_explicit_expander_family.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44989_explicit_expander_family.md)
- statement: An explicit infinite family `expanderG t` of constant-degree spectral expanders is built in exact integer arithmetic, from finite-field affine graphs on `F_37` (spectral bound at most `1/6`) and `F_1369` (at most `1/36`), then zig-zag iteration. The combined base `baseB = baseH1` with `baseH2` has `|V| = 37^6`, degree `37^2`, and `λ ≤ 6/25`. On this family every balanced cut in `[N_t/16, 15 N_t/16]` has size at least `87,850 * N_t` with `N_t = 37^{6+8t}`, every single-port reversal path suffers at least `370000 * N_t` simultaneous defects, and every complete read-once contraction needs peak arity at least `N_t/43` and at least `2^(N_t/43)` entries.
- scope: The same pure equality assembly has model count `2`, computed from `numComponents = 1` in `DER-44990`, and flipping all ports at once changes state in one macro-step with `0` intermediate defects. The file obstructs treating the reversal defect or the read-once table size "as an unconditional Turing-machine hardness lower bound." `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; lifts `DER-44984` and instantiates `DER-44988`. Feeds `DER-44990`. The spectral step uses Cauchy–Schwarz and the Reingold–Vadhan–Wigderson zig-zag bound as stated in the file.
- gap: "Lower-degree Ramanujan / Cayley expander mechanizations (e.g., `d = 3` or `d = 6`) and UNSAT signed/frustrated expander `SupportDeriv`/`CountDeriv` refutation lower bounds remain open technical targets; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44990_shortcuts_and_quantitative_erasure.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44990_shortcuts_and_quantitative_erasure.md` pinned at [dag/derivations/29_computation/der_44990_shortcuts_and_quantitative_erasure.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44990_shortcuts_and_quantitative_erasure.md)
- statement: For a graph assembled from disjoint `ag23TenPatch` equality blocks, the number of satisfying models is exactly `2` to the power of the number of connected components. On every `expanderG t` that count is `2`, beside the read-once contraction lower bound of at least `2^(N_t/43)` entries. `k`-wire equality is decided by `k` coordinate comparisons, while a full-table `CountDeriv` output has size at least `2^{2k}`. An indexed-array solver for `r` erased marks charges at most `2^r * (13*n + 21*m + 7)` store operations under unit-cost indexed access.
- scope: Replacing one block on `K_3` by a negated port yields the unsatisfiable assembly `triangleParityConflict_unsat`, so the component shortcut is for pure equality assemblies. An 8-vertex edgeless sweep does 28 equality comparisons in a nested-closure store against 17 abstract visits, so a visit counter is not an operational lookup cost. Unit-cost indexed-array bounds do not transfer to single-tape Turing-machine step counts without tape-scan overhead. `OWE-51` is not settled.
- depends_on: terms `S0_lean_core_host`; extends `DER-192`, `DER-44982`, `DER-44988`, and `DER-44989`. Lean: `lean4/Computation/ShortcutsAndQuantitativeErasure.lean`.
- gap: "On `StandardTapeClasses` single-tape Turing machines without random-access addressing, indexed-array accesses incur polynomial tape-scan overhead; whether subexponential algorithms exist in the linear-erasure regime `r = Θ(m)` on general signed/frustrated assemblies remains open, and `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44991_sparse_counting_compiler.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44991_sparse_counting_compiler.md` pinned at [dag/derivations/29_computation/der_44991_sparse_counting_compiler.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44991_sparse_counting_compiler.md)
- statement: Arbitrary CNF formulas and clocked `LocalTableau.Machine` instances compile to sparse, strictly 3-uniform, strictly linear pure monotone hypergraphs with symmetry-normalized counts: pinned count equals the number of satisfying assignments and the unpinned count is twice that. Raw unpinned `×1` compilation is impossible for `x ∨ y` because nonempty carriers have even model counts and that formula has 3 models. Prefix-OR flags with `U = 0` remove the unused-flag doubling of `DER-44986`. Binary encoding of a hypergraph is `O(m log N)` bits, and `verifyColoringLinear` checks a candidate coloring in `|rs|` report steps. Unary clock magnitude `t` (`2^k`) is separated from binary clock bit-length `k+1`.
- scope: Do not treat uniform max-width `FinLinWire` as parsimonious without removing unused flags. Do not read `eth_linear_vs_quadratic_exponent_transfer` as a formalized ETH reduction; it is arithmetic exponent scaling. Do not read a size polynomial in the clock value `t` as polynomial in `log t` when clocks are supplied in binary. `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; upgrades `DER-44986`, using `DER-44980`, `DER-44982`, and `DER-16200`. Lean: `lean4/Computation/SparseCountingCompiler.lean`.
- gap: "Classical `#P`-hardness of `#SAT` / permanent and complexity-theoretic ETH reductions remain outside this arithmetic/combinatorial compiler slice; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/der_44992_boundary_projection_bridge.md

- path: `experiments/z_jhc/dag_derivations/29_computation/der_44992_boundary_projection_bridge.md` pinned at [dag/derivations/29_computation/der_44992_boundary_projection_bridge.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/der_44992_boundary_projection_bridge.md)
- statement: One typed finite boundary pushforward `(pushforward M carrier q w)(b) = Σ_{e in carrier, q(e)=b} w(e)` is stated for any commutative additive monoid, instantiated on Boolean support, natural multiplicity, signed integers, and Gaussian integers `Z[i]`. On a commutative monoid, sequential projection composes and additive homomorphisms commute with the pushforward, so the positivity shadow commutes with it. Ordered-list concatenation does not: filtering `[0,1,2]` can regroup as `[0,2,1]`. A weight `[1,2]` on `Bool → Unit` does not descend along `q` but still aggregates to `3`.
- scope: Do not transfer the monoid composition laws to ordered `List` concatenation without a permutation quotient. Do not infer Boolean unsatisfiability from a vanishing signed or `Z[i]` sum: opposite signs and opposite phases push forward to `0` while support stays `true`. Do not conflate multiway schedule counts with causal-history class counts, or observer-invariant descent with marginal fibre summation. Infinite measure-theoretic pushforwards and continuous Hilbert-space Born projections are outside this finite slice. `OWE-51` remains open.
- depends_on: terms `S0_lean_core_host`; connects `DER-04` (`ZeroEquivalence`), `DER-9800` (`BookedPhase.Kernel`), `DER-44983`, and `DER-44988`. Mirrored in `FromU0ToComputation.BoundaryProjectionBridge`.
- gap: "Multiset/permutation-quotient composition laws for retained witness lists, infinite measure-theoretic pushforwards, and continuous Hilbert-space Born projections remain outside this finite slice; `OWE-51` stays `OPEN_PROOF_OBLIGATION`."

### experiments/z_jhc/dag_derivations/29_computation/genesis_to_universal_computation.md

- path: `experiments/z_jhc/dag_derivations/29_computation/genesis_to_universal_computation.md` pinned at [dag/derivations/29_computation/genesis_to_universal_computation.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/genesis_to_universal_computation.md)
- statement: Starting from the inert mark `<>`, the note records how far a checked chain reaches a general-purpose evaluator: a fixed rewriting regime over a finite mark set exists whose normal-form reachability from a family of start words is the halting of that evaluator, that reachability is not decidable, and bounded versions are decidable and cannot reach it. C6 carries one fixed TM2 and one fixed composite TM0 halting-equivalent to `Code.eval`, with a finite mark set. The composite `M0` has 1250 tape marks.
- scope: "`<>` is inert." The file does not derive the identity convention, an alphabet beyond the declared construction, or an unbounded supply of fresh marks. Mathlib computability is imported, not re-derived. "No physical Church-Turing claim is made, and no smallest general-purpose machine is claimed." Genesis `Step3` is not shown to be a word step. The TM0 output form is open. Fixed-target undecidability is open. `TFQ-0482` gives unbounded sequence lengths, "not an unbounded set of results."
- depends_on: Genesis records including `TFQ-0451`, `TFQ-0487`, `TFQ-0504`, `PG-DEMAND-ACCOUNTING`, and `TFQ-0482`; Lean modules `GenesisComputation`, `GenesisCompTM`, and `GenesisCompUniv`. The axiom report allows `propext`, `Classical.choice`, and `Quot.sound`.
- gap: Honest support stops at five named holes: endogenous unbounded data (`TFQ-0504`) or an explicit statement that supply stays exogenous; the identity convention; an encoding under which `addTerm`, `addAssertion`, and `identify` are word steps, or a proof that none exists; full `TFQ-0497`; and `startWord_computable`, the TM0 output form, and fixed-target reach undecidability.

### experiments/z_jhc/dag_derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md

- path: `experiments/z_jhc/dag_derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md` pinned at [dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/owe_4264_auth_incompleteness_replay_audit.md)
- statement: All 79 theorems in the 11 Lean files of the external authorization-incompleteness tree are already reconstructed core-only in Lean 4.33.0 across `DER-188`, `DER-189`, and `DER-190`. Repairing four Rust paths and restoring the dropped `lean-toolchain` bytes makes the offline `tfqm_auth_incompleteness` suite pass 32 tests, including 23 replay cases and 21 rejected tamper mutations, and the formal replay reports `"verification_status": "verified"` with `"terminal": "open"`.
- scope: The audit does not re-import any theorem. It does not claim that `DER-190`'s abstract Lean replay theorems check concrete SHA-256 bytes. It does not weaken the discharge gate. The four absent support logs "carry no claims beyond the archived v0.14 ledger."
- depends_on: target obligation `OWE-4264` (`INTAKE-4264`, `AIT-G3`); base revision `88071094e379586a2707d34142caa96729ffabad`; reconstructions in `DER-188`, `DER-189`, and `DER-190`; validator `code/rust/src/checks/checks_g03/src/validate.rs`.
- gap: "`OWE-4264` stays `OPEN_PROOF_OBLIGATION`" because discharge requires an incoming `extends_to` edge from a `DERIVED` node carrying verified Lean theorems, and `resolve_runner` does not yet wire `code/rust/src/auth_incompleteness/tests/replay_packet.rs`.

### experiments/z_jhc/dag_derivations/29_computation/quantum_computation_self_obstruction.md

- path: `experiments/z_jhc/dag_derivations/29_computation/quantum_computation_self_obstruction.md` pinned at [dag/derivations/29_computation/quantum_computation_self_obstruction.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/quantum_computation_self_obstruction.md)
- statement: "Inside the finite, exactly declared model of this note the answer is: it is a threshold condition with four named resource requirements, not a self-referential no-go." The repair backlog stays bounded exactly when the net repair rate `(1-g)*mu` covers `lam`; if `g ≥ 1`, no repair rate bounds the backlog. Concatenation `p_{k+1} = c p_k^2` has threshold exactly `1/c`. A positive physical error below threshold exists if and only if the weighted geometric means of the overhead stay bounded. Without fresh resources, trace distance of two histories is multiplied by exactly `∏(1-p_i)`.
- scope: "Nothing here says that a quantum computer is, or is not, physically viable." The note does not claim that any noise model obeys the recurrence, any value of `c` for any code, or the concatenated-code threshold theorem. Independent per-qubit noise and the `n`-dependent ABIN statement are not proved. "The statement is about computation without fresh resources; it does not say anything about computations with them." Exact `Phi_1` decoding is imported as NP-hard for general codes; the classical cost of repair is not modelled. Literature threshold theorems are cited, not re-proved.
- depends_on: source ids `QCV-Q0` through `QCV-Q6`; Lean library `QcSelfObstruction` (`QcConcatenation`, `QcRepairQueue`, `QcEntropySink`); open locality record `MAJ-OPEN-LIEB-ROBINSON-LOCALITY`; repair-cost records `L1-WDP-WINDOW-PHI1-GAMMA2` and `PG-WDP-GROWTH-NO-REPAIR`. Axioms of the 62 cited declarations are `[propext, Classical.choice, Quot.sound]`.
- gap: Whether any physical system meets independent or local noise, fresh ancillas, classical control, and bounded overhead "is not derived and stays OPEN (`QCV-Q5C`)." Still open: derive `g` and `kappa` for a declared stabilizer packet; the `n`-dependent decay; a Lean threshold theorem with an explicit `c` for a named code; a common theorem for the Turing-universality bridge Q6; and a Lieb–Robinson bound for a declared local Hamiltonian.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1283_comp_c1_first_separation_replay.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1283_comp_c1_first_separation_replay.md` pinned at [dag/derivations/29_computation/tfq_1283_comp_c1_first_separation_replay.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1283_comp_c1_first_separation_replay.md)
- statement: "In the byte copy of the sealed event semantics, the history of two admitted data, one unary form, one instance on datum 0 and the demand (0,1) replays from the empty regime to a regime in which datum 0 and datum 1 are told apart by a unary instance, giving the alphabet {mark0, mark1}; a fixed instance."
- scope: "The cost-two minimum (TFQ-0381) and the external definition of separable are not re-proved here; mark0 as <> and mark1 as its first separated successor is a declared labelling."
- depends_on: parent `TFQ-0486`; source record `COMP-C1a` in `genesis_to_universal_computation.md`; prerequisites `PG-GEN-COLLAPSE-AND-FIRST-SEPARATION` and `PG-INERT-DIAMOND`; the byte copy of sealed `Regime`, `Event`, `stepE`, `replayE`. Theorems: `first_separation_replay`, `first_separation_pairwise`.
- gap: The replay is one closed five-event history, not a general alphabet theorem. The labelling of `mark0` as `<>` remains a declared input.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1284_comp_c1_canonical_separated_alphabet.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1284_comp_c1_canonical_separated_alphabet.md` pinned at [dag/derivations/29_computation/tfq_1284_comp_c1_canonical_separated_alphabet.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1284_comp_c1_canonical_separated_alphabet.md)
- statement: "For every n, the regime with n data, n-1 unary forms and the instances (i,[i]) is pairwise separated under the unary separation mirror UnarySep, which is decidable with Collapsed and PairwiseSeparated; two admitted marks with no form are collapsed."
- scope: "UnarySep is a mirror of the hole-only unary case of the Genesis separable, not the external definition; the lift to all contexts including uniform rules is not done."
- depends_on: parent `TFQ-1283`; prerequisite `PG-GEN-IRREFLEXIVE-DISTINCT`; Lean `canonicalRegime_pairwise`, `canonicalRegime_four_pairwise_decide`, `two_marks_without_forms_collapsed`, `unarySep_iff`. The named input is `UnarySep` as that mirror.
- gap: Separation is only the hole-only unary mirror. The lift to all Genesis contexts, including uniform rules, is not done.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1285_comp_c1_identity_convention_input.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1285_comp_c1_identity_convention_input.md` pinned at [dag/derivations/29_computation/tfq_1285_comp_c1_identity_convention_input.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1285_comp_c1_identity_convention_input.md)
- statement: "Whether an admitted mark is a new state or one internal class with another depends on the identity convention, which is not derived; on a pairwise separated alphabet the opaque and exact-inscription conventions give the same marks, so blank, state and end marks must be admitted as separated marks or the convention declared."
- scope: "Declare the identity convention before reading any mark of a machine alphabet as a new state; nothing in this chain derives it." `IdentityConvention` is an inductive type with two constructors and no theorem about it.
- depends_on: parent `TFQ-1283`; prerequisite `PGW-IDENTITY-CONVENTION-UNDECIDABLE`; Lean `separated_marks_not_collapsed` and the type `IdentityConvention`.
- gap: The identity convention stays a declared input. The file records that a pairwise separated regime has no collapsed pair, and does not decide which constructor applies to a machine mark.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1286_comp_c2_word_rewriting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1286_comp_c2_word_rewriting.md` pinned at [dag/derivations/29_computation/tfq_1286_comp_c2_word_rewriting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1286_comp_c2_word_rewriting.md)
- statement: "Words are lists over the marks; Step R holds between w and w2 when w = u ++ l ++ v and w2 = u ++ r ++ v for a rule l -> r of R; Reach is the reflexive-transitive closure; step_iff_plug reads a step as a rule applied under a one-hole context."
- scope: "The rule predicate is supplied by the regime; Genesis Step3 is a different relation (COMP-C2e)." This node is status `DEFINITION`.
- depends_on: parent `TFQ-1284`; prerequisite `PG-FREE-MONOID-NONISO`; Lean `Step`, `Reach`, `Ctx.plug`, `step_iff_plug`, `Step.context`, `Reach.context`.
- gap: The rule predicate is not derived from the regime. Equating this `Step` with Genesis `Step3` is left to the later node named `COMP-C2e`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1287_comp_c2_letter_rename_commutes.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1287_comp_c2_letter_rename_commutes.md` pinned at [dag/derivations/29_computation/tfq_1287_comp_c2_letter_rename_commutes.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1287_comp_c2_letter_rename_commutes.md)
- statement: "For every letter map f, a step or reach on words gives a step or reach of the f-image rule predicate on the f-image words; for an injective f a reach of the image comes from a reach of the original (Reach.of_map)."
- scope: "This is the word-side analogue of Genesis Step.rename and Reach.rename, not an instance of them." Injectivity is required for the converse direction.
- depends_on: parent `TFQ-1286`; prerequisite `PG-GEN-REWRITING-COMMUTATION`; Lean `Step.map`, `Reach.map`, `Reach.of_map`, `Step.exists_of_map`, `Reach.exists_of_map`.
- gap: The commutation is not an instance of the Genesis rename theorems. The file points at `COMP-C2-STEP3-NOT-WORD-STEP` and does not show that a non-injective map preserves the converse.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1288_comp_c2_one_hole_contexts.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1288_comp_c2_one_hole_contexts.md` pinned at [dag/derivations/29_computation/tfq_1288_comp_c2_one_hole_contexts.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1288_comp_c2_one_hole_contexts.md)
- statement: "A Genesis-style context (a slot tuple with holes, one datum plugged into every hole) has exactly one hole iff it is ofSplit u v for a unique pair of letter lists, and plugging d gives u ++ d :: v; so the one-hole contexts of arity a are the word contexts (u,v) with |u| + |v| = a - 1."
- scope: "Genesis plugs one datum into every hole while a word rule plugs a word into one hole, which is the wider operation; the sealed regime contexts with forms and rules are not modelled."
- depends_on: parent `TFQ-1286`; prerequisite `PGW-CONTEXTS-PLUGGING-PROFILES`; Lean `oneHole_iff_split`, `ofSplit_injective`, `plug1_ofSplit`.
- gap: The one-hole correspondence does not model sealed-regime contexts that carry forms and rules, and it does not make a word-rule plug an instance of the Genesis multi-hole plug.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md` pinned at [dag/derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1289_comp_c2_context_counts_checked.md)
- statement: "For 2 data and arity 3 there are 19 = 3^3 - 2^3 contexts with a hole and 12 = 3*2^2 with exactly one hole (decide); Rust enumerates n from 0 to 4 and a from 1 to 5, Python n from 0 to 3 and a from 1 to 4, and both match (n+1)^a - n^a and a*n^(a-1)."
- scope: "Finite ranges only; the general formula is the trunk record TFQ-0436."
- depends_on: parent `TFQ-1288`; prerequisite `PGW-CONTEXT-COUNT-FORMULA`. The two Lean theorems are `decide` on closed lists from `allCtxs`.
- gap: The counts are checked instances, not a general proof of the context-count formula. That formula stays on `TFQ-0436`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1290_comp_c2_step3_not_word_step.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1290_comp_c2_step3_not_word_step.md` pinned at [dag/derivations/29_computation/tfq_1290_comp_c2_step3_not_word_step.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1290_comp_c2_step3_not_word_step.md)
- statement: "Genesis Step3 acts on states of a finite term set, a finite assertion set and two named terms by add-term, add-assertion and identify (a non-injective merge); no word encoding of these states under which each move is a word step is proved or claimed."
- scope: The node is `OPEN_OBLIGATION`. "Still open: an encoding of every Genesis Step3 state, with a finite term set, a finite assertion set and two named terms, under which add-term, add-assertion and identify are word steps, or a demonstration that none exists."
- depends_on: parent `TFQ-1287`; prerequisite `PG-GEN-REWRITING-COMMUTATION`; source record `COMP-C2e`. The witness `ComputationC2Step3NotWordStep` records three concrete one-hole list moves and the map `merge01`.
- gap: That witness "does not encode the staged Step3 relation on term sets, assertion sets and two named terms." Neither an encoding nor a no-encoding proof is given.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1291_comp_c3_bounded_reach_decidable.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1291_comp_c3_bounded_reach_decidable.md` pinned at [dag/derivations/29_computation/tfq_1291_comp_c3_bounded_reach_decidable.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1291_comp_c3_bounded_reach_decidable.md)
- statement: "For k marks, a finite rule list and a length bound L, ReachB is decided by an explicit closure of at most card(wordsLE L) rounds (decideReachB_iff); the configuration space has exactly 1 + k + ... + k^L words (card_wordsLE); Step on a finite rule list is decidable (mem_succList)."
- scope: "This decides rewriting reachability in a declared bound; the decision procedure over all Genesis contexts of the sealed regime asked by TFQ-0497 is not built (COMP-C3c)."
- depends_on: parent `TFQ-1286`; prerequisite `PGW-RUNS-PAST-DECLARED-BOUNDS`; Lean `decideReachB_iff`, `card_wordsLE`, `mem_succList`, `reachB_iff`.
- gap: The decision is inside a declared length bound. The sealed-regime procedure asked by `TFQ-0497` is not built.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md` pinned at [dag/derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1292_comp_c3_verdict_sound.md)
- statement: "The three-valued verdict returns reachable only for a true Reach, returns unreachable only when the bounded search is closed so no longer path exists, and otherwise returns a witness step that leaves the bound; every Reach is a ReachB for some bound."
- scope: "Soundness only; the verdict boundExceeded does not decide the unbounded question."
- depends_on: parent `TFQ-1291`; Lean `verdict_unreachable_sound`, `closed_reach`, `Reach.exists_bound`. See also the authorization terminal records named in the file.
- gap: `boundExceeded` is a witness that a step leaves the bound, not a decision of unbounded reach. The file does not say what the unbounded question answers.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1293_comp_c3_context_decision_partial.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1293_comp_c3_context_decision_partial.md` pinned at [dag/derivations/29_computation/tfq_1293_comp_c3_context_decision_partial.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1293_comp_c3_context_decision_partial.md)
- statement: "The earlier GenesisComputation module decides only unary hole-only separability, collapse and pairwise separation on a finite regime. GenesisContextDecision now supplies complete finite slot-context decisions with multiple holes, arbitrary finite admitted arities and uniform-rule coverage in the existing Regime. TFQ-0497 remains open for first-count existence, Y-2 history-level necessity and external implementation refinement."
- scope: The node stays `OPEN_OBLIGATION`. "Use the general finite context procedure for the remaining TFQ-0497 history claims under their declared predicates; keep operational refinement separate." "The original unary instances remain scoped to unary forms."
- depends_on: parent `TFQ-1291`; prerequisite `PGW-CONTEXT-DECISION-PROCEDURE`. The campaign module supplies the full finite slot-context decision and quotient-count theorems.
- gap: "`TFQ-0497` remains open" for first-count existence, Y-2 history-level necessity, and external implementation refinement. "The larger bundled target remains open."

### experiments/z_jhc/dag_derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md` pinned at [dag/derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1294_comp_c3_runner_needs_blanks.md)
- statement: "The one-state machine that moves right forever reaches words of every length under the TM0 encoding, so its bounded search is closed at no bound and the bounded decider returns boundExceeded at every bound; any regime that reaches arbitrarily long words is closed at no bound."
- scope: "One concrete machine; the general statement for every general-purpose regime is conditional (COMP-C3e)."
- depends_on: parent `TFQ-1292`; prerequisite `COMP-C5-TM0-STEP-SIMULATION`. Witnesses: `runner_step`, `runnerWord` of length `n+4`, `not_closed_of_unbounded`.
- gap: The unbounded-length fact is for this right-runner. It does not by itself supply the fresh blanks; the general no-fixed-bound claim for every general-purpose regime is the conditional node `COMP-C3e`.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1295_comp_c3_no_fixed_bound.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1295_comp_c3_no_fixed_bound.md` pinned at [dag/derivations/29_computation/tfq_1295_comp_c3_no_fixed_bound.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1295_comp_c3_no_fixed_bound.md)
- statement: "If the map from an input to its start word were computable and one length bound witnessed every halting start word inside the bound, normal-form reachability would be decidable, contradicting nfReach_not_computable."
- scope: "The checked slice is one letter, no rewrite step, and length bound 1: (0) reaches itself, misses the empty word, and (0, 0) has length 2. A computable map from an input to a start word, one bound containing every halting start word, and a clash with normal-form reachability stay open. The older citations reachB_iff and nfReach_not_computable do not discharge this slice."
- depends_on: parent `TFQ-1294`; prerequisite `COMP-C7-NF-REACH-UNDECIDABLE`. Background names `GenesisCompBounded.reachB_iff` and `GenesisCompUniv.nfReach_not_computable` are not witnesses of this example.
- gap: "A computable start-word map and a general no-fixed-bound theorem remain open." The file checks only the three words `[]`, `[0]`, and `[0,0]` under reflexive-only reachability.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1296_comp_c4_stepe_uncapped.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1296_comp_c4_stepe_uncapped.md` pinned at [dag/derivations/29_computation/tfq_1296_comp_c4_stepe_uncapped.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1296_comp_c4_stepe_uncapped.md)
- statement: "In the byte copy of stepE, k copies of admitDatum replay to data = base.data + k, for every n a history reaches at least n data, and no event lowers the number of data; unbounded admission is permitted by the event semantics."
- scope: "This is a statement about the copied stepE; every admitDatum is a host event and nothing here generates them."
- depends_on: parent `TFQ-1283`; prerequisite `PG-GEN-SUPPLY-NO-OP`. Lean: `replay_admitDatum_replicate`, `stepE_data_mono`.
- gap: The event semantics permit unbounded admission and do not produce the events. Each `admitDatum` remains a host event.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1297_comp_c4_unbounded_supply_import.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1297_comp_c4_unbounded_supply_import.md` pinned at [dag/derivations/29_computation/tfq_1297_comp_c4_unbounded_supply_import.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1297_comp_c4_unbounded_supply_import.md)
- statement: "A general-purpose rewriting regime needs words of unbounded length, which in Genesis terms is unbounded admission of fresh marks; stepE permits it but every admitDatum is a host event, closed Genesis saturates (TFQ-0451, TFQ-0487), TFQ-0482 gives unbounded sequence length over bounded state and not unbounded space, and no endogenous generator exists (TFQ-0504)."
- scope: Status `IMPORTED_ASSUMPTION`. "Derive an endogenous source of unboundedly many admitted data (TFQ-0504) or keep the supply as a recorded host input." "no theorem derives the supply."
- depends_on: parent `TFQ-1296`; prerequisites `PGW-NO-ENDOGENOUS-DEMAND-GENERATOR`, `PGW-GO-LEFTOVER-UNBOUNDEDNESS`, `PGW-ENDOGENOUS-DEMAND-OB1`; records `TFQ-0451`, `TFQ-0487`, `TFQ-0482`, `TFQ-0504`. `UnboundedSupply` is a definition, and `not_closed_of_unbounded` draws the decider consequence.
- gap: The supply of fresh blank marks is "declared, not derived." The open alternative is an endogenous source (`TFQ-0504`) or an explicit statement that the supply stays a host input.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1298_comp_c4_supply_growth.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1298_comp_c4_supply_growth.md` pinned at [dag/derivations/29_computation/tfq_1298_comp_c4_supply_growth.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1298_comp_c4_supply_growth.md)
- statement: "If in s_next = s - d + b with d_n <= s_n every round has strictly more births than discharges, then the active count is at least s_0 + n after n rounds; the births are an input."
- scope: "Genesis does not derive the births; this is arithmetic on the accounting identity." The proof "uses the three hypotheses on d, s and b and no Genesis definition."
- depends_on: parent `TFQ-1297`; prerequisite `PG-DEMAND-ACCOUNTING`. Lean: `supply_growth`. See also `QCV-FRESH-MARK-SUPPLY-BRIDGE`.
- gap: The inequality is conditional on births strictly exceeding discharges at every round. The births themselves are not derived.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1299_comp_c5_tm0_step_simulation.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1299_comp_c5_tm0_step_simulation.md` pinned at [dag/derivations/29_computation/tfq_1299_comp_c5_tm0_step_simulation.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1299_comp_c5_tm0_step_simulation.md)
- statement: "For a Mathlib TM0 machine encoded on configuration words lend, left cells, q, a, right cells, rend, a machine step from a represented configuration is matched by a rewrite step to a word representing the next configuration, and every rewrite step of a represented word is the machine step; a word represents at most one configuration."
- scope: "Machines in the TM0 form only (one write or one move per transition); representations allow blank padding at the far ends; the end rules write a fresh blank, the only place where words grow." Mathlib `Turing.TM0.Machine`, `step`, `Reaches`, `Tape`, and `ListBlank` are admitted imports.
- depends_on: parent `TFQ-1286`; prerequisite `COMP-C1-CANONICAL-SEPARATED-ALPHABET`. Lean: `step_fwd`, `step_bwd`, `rep_unique`, `split_st`.
- gap: The simulation is one step, both ways, for this encoding. Growth of words happens only by writing a fresh blank at an end, which is not derived as an endogenous supply.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1300_comp_c5_closures_halting.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1300_comp_c5_closures_halting.md` pinned at [dag/derivations/29_computation/tfq_1300_comp_c5_closures_halting.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1300_comp_c5_closures_halting.md)
- statement: "Forward and backward simulation extend to the closures, and the machine halts from c iff some word reachable from a word representing c is irreducible."
- scope: "Existential in the target word because a configuration has many padded representations."
- depends_on: parent `TFQ-1299`. Lean: `reaches_fwd`, `reach_bwd`, `halts_iff`, using `step_fwd` and `step_bwd`. See also `AUTHF-DTM0-SIMULATION-OPEN` and `AUTH-DTM2-INPUT-REQUEST-PLANNED`.
- gap: Halting is existence of some irreducible represented word, not equality with one fixed target word. The named authorization simulation records stay outside this equivalence.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1301_comp_c5_mark_budget_rule_list.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1301_comp_c5_mark_budget_rule_list.md` pinned at [dag/derivations/29_computation/tfq_1301_comp_c5_mark_budget_rule_list.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1301_comp_c5_mark_budget_rule_list.md)
- statement: "A machine with tape alphabet G and state type L uses |G| + |L| + 2 marks, all of which must be admitted and separated; for finite G and L the rule set is the finite list ruleList M and the bounded decider of C3 applies to it."
- scope: "The enumeration of marks by an equivalence with Fin is a declared choice."
- depends_on: parent `TFQ-1299`; prerequisite `COMP-C1-CANONICAL-SEPARATED-ALPHABET`. Lean: `card_sym`, `mem_ruleList`.
- gap: The mark count is the cardinality of the declared sum type, not a minimum machine. The `Fin` enumeration is chosen, not derived, and the bounded decider applies only once `G` and `L` are finite.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md` pinned at [dag/derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1302_comp_c5_small_machines_checked.md)
- statement: "Rust: a binary incrementer on inputs 0 to 40 with 0 to 2 padding cells (steps 2c+1, value n+1), the two-state busy beaver in the TM0 form (12 steps, 4 ones), step simulation on all 3150 small configurations of that machine, and all 6561 two-state two-symbol TM0 machines for 20 steps from the blank tape (genesis_tm_census.rs); Lean: one write-and-halt machine."
- scope: "Finite instances; they are not a proof for other machines."
- depends_on: parent `TFQ-1300`. Rust census `genesis_tm_census.rs`; Lean `writeOne_halts`. See also `AUTHF-DTM0-FIXTURES`.
- gap: The checks compare steps of these machines only. They do not extend to machines outside the incrementer, the one busy beaver, the 3150 configurations, the 6561 machines at 20 steps, or the one write-and-halt proof.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1303_comp_c6_eval_has_a_code.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1303_comp_c6_eval_has_a_code.md` pinned at [dag/derivations/29_computation/tfq_1303_comp_c6_eval_has_a_code.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1303_comp_c6_eval_has_a_code.md)
- statement: "There is a fixed Nat.Partrec.Code u with eval u (pair (encode c) n) = eval c n for all codes c and inputs n, and a fixed ToPartrec code computing the same function on one natural number."
- scope: "Imported infrastructure is cited, not re-derived; the codes are existence statements chosen by Classical.choose."
- depends_on: parent `TFQ-1300`; admitted Mathlib `Nat.Partrec.Code.eval_part`, `exists_code`, and `Turing.ToPartrec.Code.exists_code`. Lean: `universal_code`.
- gap: The fixed code is an existence witness from `Classical.choose`, not an exhibited program. The partial-recursive infrastructure is not re-derived.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1304_comp_c6_tm2_output_form.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1304_comp_c6_tm2_output_form.md` pinned at [dag/derivations/29_computation/tfq_1304_comp_c6_tm2_output_form.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1304_comp_c6_tm2_output_form.md)
- statement: "The fixed TM2 machine PartrecToTM2.tr, started on init of the fixed code and the paired input, evaluates to halt applied to the value of Code.eval c n exactly when that value is defined."
- scope: "TM2 level only; the corresponding output form at the TM0 level is open (COMP-C6e)." Mathlib `PartrecToTM2.tr_eval` is admitted.
- depends_on: parent `TFQ-1303`. Lean `tm2_computes_eval` rewrites with Mathlib `tr_eval`, `univCode_eval`, and `univFun_apply`.
- gap: The output reading is at TM2. The TM0 output form, named `COMP-C6e`, is not proved here.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1305_comp_c6_tm0_halting_equivalence.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1305_comp_c6_tm0_halting_equivalence.md` pinned at [dag/derivations/29_computation/tfq_1305_comp_c6_tm0_halting_equivalence.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1305_comp_c6_tm0_halting_equivalence.md)
- statement: "For the fixed TM0 machine M0 = TM1to0.tr (TM2to1.tr PartrecToTM2.tr) and the explicit initial configurations initCfg0, M0 halts from initCfg0 (pair (encode c) n) iff Code.eval c n is defined."
- scope: "Halting form only; the TM0 output form is open (COMP-C6e)."
- depends_on: parent `TFQ-1304`; prerequisite `COMP-C5-CLOSURES-HALTING`; admitted Mathlib `TM2to1.tr_respects`, `TM1to0.tr_respects`, and `StateTransition.tr_eval_dom`. Lean: `dom_chain`, `trCfg_init_gen`.
- gap: The equivalence is halting against definedness of `Code.eval`. It does not say that the halting tape reads the value.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1306_comp_c6_finite_marks.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1306_comp_c6_finite_marks.md` pinned at [dag/derivations/29_computation/tfq_1306_comp_c6_finite_marks.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1306_comp_c6_finite_marks.md)
- statement: "Every word reachable from a start word of the fixed rewriting regime has its marks in the finite set markSet: two end markers, the 1250 tape marks of Bool x (K -> Option G), and the state marks of the finite set S0 given by the Mathlib tr_supports chain."
- scope: "The size of S0 is not computed and the machine is not claimed small."
- depends_on: parent `TFQ-1305`; admitted Mathlib `tr_supports` for `PartrecToTM2`, `TM2to1`, and `TM1to0`. Lean: `step_closed`, `used_marks_finite`, `card_G1`.
- gap: Finiteness of the mark set is proved, and the state-set cardinality is not. The 1250 tape marks are a count of this composite, not a lower bound.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1307_comp_c6_tm0_output_form_open.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1307_comp_c6_tm0_output_form_open.md` pinned at [dag/derivations/29_computation/tfq_1307_comp_c6_tm0_output_form_open.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1307_comp_c6_tm0_output_form_open.md)
- statement: "The tape of the halting TM0 configuration of M0 from initCfg0 should read the value of Code.eval c n; Mathlib gives this only existentially through TM2to1.tr_eval and is not composed here."
- scope: Status `OPEN_OBLIGATION`. "Still open: a natural number v lies in Code.eval c n exactly when M0 halts from initCfg0 with the encoded v on its output tape."
- depends_on: parent `TFQ-1305`; see also `COMP-C6-TM2-OUTPUT-FORM` and `COMP-C6-TM0-HALTING-EQUIVALENCE`. The witness `ComputationC6Tm0OutputFormOpen` records one blank-cell writer and the constant evaluator `evalConst`.
- gap: That witness "does not compose Mathlib TM2to1.tr_eval with M0." The output-tape reading remains unproved.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1308_comp_c7_machine_halting_undecidable.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1308_comp_c7_machine_halting_undecidable.md` pinned at [dag/derivations/29_computation/tfq_1308_comp_c7_machine_halting_undecidable.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1308_comp_c7_machine_halting_undecidable.md)
- statement: "For each n, the predicate c -> M0 halts from initCfg0 (pair (encode c) n) is not a computable predicate of the code c."
- scope: "Imports the halting problem from Mathlib." The non-computability is for this fixed machine and this start family, via turning a decider of the predicate into a decider of `(eval c n).Dom`.
- depends_on: parent `TFQ-1305`; admitted `Mathlib ComputablePred.halting_problem`. Lean: `halting_not_computable`, using `ComputablePred.of_eq` and `halts_iff_eval_dom`. See also `AUTHF-MATHLIB-HALTING-BRIDGE`.
- gap: The halting problem is imported, not re-derived. The file does not show undecidability of reach to one fixed target word, and it does not remove the dependence on Mathlib's computable-predicate class.

### experiments/z_jhc/dag_derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md

- path: `experiments/z_jhc/dag_derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md` pinned at [dag/derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md](https://github.com/dbccpage/omega_codex/blob/9a4cf3ec08b886775fef538e391a5ba0bdb8350e/dag/derivations/29_computation/tfq_1309_comp_c7_nf_reach_undecidable.md)
- statement: "For the fixed rewriting regime Rules M0 and its explicit family of start words, the predicate that the start word of the input reaches an irreducible word is not computable, as a predicate of the code or of the natural number input."
- scope: "The statement is about the family startWord; that the input-to-start-word map is computable is not proved (COMP-C7c)." Mathlib `ComputablePred.halting_problem` is admitted.
- depends_on: parent `TFQ-1308`; prerequisite `COMP-C5-CLOSURES-HALTING`. Lean: `reach_irreducible_iff`, `nfReach_iff`, combining `halts_iff` with the TM0 halting equivalence. The non-computability "follows from the halting problem as in COMP-C7a."
- gap: Computability of the map from an input to `startWord` is not proved (`COMP-C7c`). Without that, the undecidability stays on the explicit start family and does not transfer to an arbitrary encoded instance.

FILES 67

This slice holds exact finite floors and checks on declared terms: an injective letter code exists if and only if `N ≤ 2^w`; some truth tables lie outside a stated NAND-circuit count; a supplied sign-reversing involution turns a signed sum into a fixed-point count; a reach certificate checks in a cubic budget while a refusing blind search is exhaustive; bounded reach is decidable and a right-runner is closed at no bound; a fixed composite machine halts exactly when `Code.eval` is defined, on a finite mark set; pole-flip-invariant relations have strictly linear `×1` patches; and on one explicit expander, single-port reversal and read-once contraction are exponentially costly while the same equality assembly has model count `2` by components. Inside a declared repair recurrence, reliable finish is a threshold on net rate, overhead means, and fresh supply, not a self-referential no-go. It does not hold P versus NP, a Turing-machine time lower bound from those restricted costs, an endogenous supply of fresh marks, that Genesis `Step3` is a word step, that the TM0 tape reads the evaluated value, the identity convention, or that any physical device meets the four resource requirements.
