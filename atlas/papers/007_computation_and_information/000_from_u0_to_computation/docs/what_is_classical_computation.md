# What is Classical Computation?

AuthorityEffect: None.

The notes were read from the snapshots mapped by [`source_pin_manifest.json`](_encyclopedia_intake/source_pin_manifest.json) at commit `9a4cf3ec08b886775fef538e391a5ba0bdb8350e` (with the five `experiments/z_jhc/*.md` Reader E intake files pinned at `fa12cfefa81d5aaa00d358686b4e203f7fdab9dc`). The names `dag_derivations` and `owe_05_bundle` are intake names. Those trees are not directories in this pull request. `classical_computation_definitions.md` is in this tree, and its bytes match the textbook-audit receipt. This collation is not a certified definition and not a Lean proof.

The files do not install one definition. They hold two textbook descriptions, one shared wording that is not a checked theorem, and checked pieces that hold only on the terms the source names. The items in the last section stay open.

## Descriptions the textbook replies use

`classical_computation_definitions.md` records two model replies. They describe classical computation as a step-by-step transformation of bits, each a definite 0 or 1, by a finite instruction set on a deterministic Turing machine or a von Neumann machine, using Boolean gates and classical hardware. They set that stack against qubits.

The tape, the bit, Boolean gates, and the von Neumann organ are descriptions those replies use. The file does not choose between the replies, and it does not derive the stack. The Kimi section in that file is a separate reply about `U0`, not a second definition of that stack.

## A priced rewrite wording

`chatgpt_vs_jeremy_what_is_a_computation.md` and `gemini_carbon_high.md` use another wording, and they agree with each other on it. A computation is not a tape-and-head machine assumed at the start. It is a sequence of finite local rewrites whose resources and rules are priced on declared terms.

Both say that holding the carrier, the pairing, and the run charge fixed, and changing only the legal program grammar, can flip a `PEqualsNP` verdict. Both say a quantum computation is the same finite boundary sum except that the weights may carry signs or discrete phases, so two paths can sum to zero. Both say that Rule 90 has a linear shortcut and that Rule 30 and Rule 110 break that shortcut without proving that no shortcut exists.

Neither file is a checked theorem that this wording is the definition.

## What the checked notes hold

A declared rule relation on words has one-step replacement in a context, and `Reach` is its reflexive-transitive closure (`der_182_rewriting.md`, `tfq_1286_comp_c2_word_rewriting.md`). Genesis `Step3` is not shown to be one of those steps (`tfq_1290_comp_c2_step3_not_word_step.md`).

On a supplied two-slot carrier with decidable equality and a selected point `a`, reading `a` as false gives mutually inverse maps to `Bool` that send the involution to `not`. Difference-and-constant formulas do not express `and`. With a supplied NAND, every `n`-input Boolean function has a NAND formula of size at most `10·2^n − 7`. That bound is an upper bound for the construction, not a minimum (`der_183_boole_from_difference.md`).

For injective fixed-width coding of `N` letters into Bool strings, a code exists if and only if `N ≤ 2^w`, so at `N = 2^k` the exact width is `k`. The legacy width `clog N + 1` is one more than that letter-code floor (`der_184_binary_coding.md`). Separately, `tfq_1312_comp_c8_binary_coding.md` states that the letter-by-letter code of width `clog 2 |alphabet| + 1` is an injective monoid homomorphism with `decodeWord`, including when the target alphabet is the two separated marks. That code is not an isomorphism of free monoids, and the file claims no simulation of a machine over the original alphabet.

If the number of NAND straight-line circuits on `n` inputs with `s` gates is strictly less than `2^(2^n)`, some truth table of length `2^n` is computed by none of them (`der_185_circuit_counting.md`). The Shannon asymptotic and Lupanov's matching upper bound are cited, not carried.

`dag_derivations/08_spine/obligation_derivations/computation.md` records a discharged tableau. For a bounded-tap machine the CNF has a model exactly when a branch sequence accepts, with clause count at most `w + t·w·2^(k+1) + 1` and gate width at most `k+2`. The same note says standard TM class correspondence and fixed rewriting-system completeness have separate requirements. It also records that clean-tape P and NP agree in both directions with polynomially clocked machines in that output convention. The finite tables in that census do not place a language in P or NP.

A fixed composite TM0 halts from the stated start exactly when `Code.eval` is defined, and the reachable marks lie in a finite set that includes 1250 tape marks (`tfq_1305_comp_c6_tm0_halting_equivalence.md`, `tfq_1306_comp_c6_finite_marks.md`). The output form on that tape is a different claim and is open (`tfq_1307_comp_c6_tm0_output_form_open.md`).

`der_191_poly_time_classes.md` defines P and NP over a declared cost model; `PEqualsNP` holds in the degenerate `fnModel`, and that older note says it is not the Clay question and records the Turing-machine cost-model instance as owed. At this article's pinned commit `9a4cf3e`, that Turing-machine construction is already implemented (as summarized in `dag_derivations/08_spine/obligation_derivations/computation.md`): `TMSequencing.model` constructs a `CostModel` from clean-program runs, `TapeWitnessGuard.transport` and `machine_laws` supply pairing, projection, and transport, and `StandardTapeClasses.p_iff` and `np_iff` state the standard state-acceptance correspondences. P versus NP itself stays open.

`der_702_reach_certificate_checker.md` and `der_703_checker_inputs_are_words.md` give one reach checker, sound and complete for the supplied rule system and for encoded inputs. The node is not the Omega engine.

For prefix-free binary codewords of length at most `L`, the scaled Kraft sum is at most `2^L`, and a sum at most `2^L` returns such a code (`der_501_kraft_inequality.md`). For positive integer counts, a Kraft length vector meets `n^n ≤ 2^cost · ∏ n_i^{n_i}`, and Shannon lengths come strictly within one bit per symbol (`der_502_integer_source_coding_bound.md`). The exact minimum (Huffman), real-valued entropy, and codes that are uniquely decodable but not prefix-free are not claimed.

Inside declared repair recurrences, a backlog is bounded exactly when the net repair rate covers generation, and a concatenation `p_{k+1} = c p_k^2` tends to zero exactly when the start is below `1/c` (`tfq_1316_qcv_net_rate_backlog_dichotomy.md`, `tfq_1319_qcv_concatenation_threshold_dichotomy.md`, and `quantum_computation_self_obstruction.md`). That is a threshold on those recurrences, not a statement that a quantum computer is or is not physically viable.

## What is missing

### P versus NP

`tfq_2607_comp_p_vs_np_open.md` asks whether every language in NP is in P, or for an NP language outside P. It says the existing machine construction, finite checks, and exponential search enumeration settle neither. `der_191_poly_time_classes.md` says the same limit for its declared model. Neither a separation nor a collapse is claimed.

### Fresh-mark supply as an import

`tfq_1297_comp_c4_unbounded_supply_import.md` says a general-purpose regime needs words of unbounded length, that `stepE` permits unbounded admission, that every such event is a host event, and that no endogenous generator is derived. `chatgpt_vs_jeremy_what_is_a_computation.md` prices the same supply as `OWE-56` rather than taking it as free.

### TM0 output form

`tfq_1307_comp_c6_tm0_output_form_open.md` leaves open the claim that a value lies in `Code.eval` exactly when `M0` halts with that value on its output tape. `tfq_2601_comp_utm_conditional_route.md` says a halting-iff theorem is not an output-value theorem. `obligation_derivations/computation.md` routes the transfer through pinned Mathlib and says blank-padded `startWord`, built with `Classical.choose`, does not exhibit an algorithm.

### Physical viability

`tfq_1326_qcv_physical_satisfiability_open.md` says it is not established, in either direction, whether any physical system has noise obeying the recurrence, level-bounded overhead, a fresh ancilla supply at the stated rate, and fast classical control. `quantum_computation_self_obstruction.md` says the same: the four resource requirements are not derived.

### Also open

These stay open in the checked computation files, and they are not filled here.

- The identity convention (`tfq_1285_comp_c1_identity_convention_input.md`).
- An encoding under which Genesis `Step3` is a word step, or a proof that none exists (`tfq_1290_comp_c2_step3_not_word_step.md`).
- Fixed-target reach undecidability (`tfq_1311_comp_c7_fixed_target_open.md`).
- A smallest general-purpose machine (`tfq_1313_comp_c8_minimality_fence.md`).

## Coverage

307 source files were read in five slices (39, 39, 67, 67, 95). The toy file `tfq_1346_authf_self_receipt_toy.md` was not in the set.

This article and `u0_to_a_bit.md` keep the classical-computation chain and the path from the mark to a bit. They do not restate the Majorana grid computations, the Grade 5 campaign, the integration ledgers, or the OWE-200 fork reviews.

Further gaps named by the readers, and not already stated here:

- `OWE-200` remains open for the full permitted corrected Lean 4.33.1 calculus.
- DTM0 has no selected program carrier, so the global computability lift stays uninstantiated.
- NP versus BQP stays open.
- The Ising braid `TFQ-1171` stays an open obligation.
- The expander costs are not a Turing-machine time lower bound.
- `OWE-350` still lacks a native equality on the move lists.
