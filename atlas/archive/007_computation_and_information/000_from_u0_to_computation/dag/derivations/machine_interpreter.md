# From a tape step to a universal machine

AuthorityEffect None.

A program that takes a transition table as a host argument can run many machines. Universality inside the tape model asks for one fixed table. The program number and input must enter on the tape, and the same table must work for every pair. The local core, the pinned external comparison and the Rust implementation answer different parts of that question. [Binary tape](cmp-010.md) · [Universal interpreter](cmp-011.md) · [Diagonalization](cmp-012.md)

## What a rewrite step represents

In DER-187, the tape configuration supplies a state, scanned symbol and two lists of cells, nearest first. On a move beyond either end the model supplies a blank. The word representation adds a marker at each end and exactly one state marker. For a represented configuration, every machine transition is a single word rewrite and every rewrite is a machine transition. The converse needs the representation condition. The empty word is irreducible for the right-running machine even though that machine always has a next step. Counting one abstract rewrite per transition leaves rule lookup, scanning, copying and allocation to be priced on the implementation.

The Rust routine `run_both` takes a host-supplied table. A missing transition means halt. A continuing run that exhausts its budget returns `Ok(None)`. Its step check decodes and compares configurations up to trailing blanks. On the Lean binary clock the blank is `none`, separate from both bit values. A halted configuration costs zero further transitions. On any successful run its output has length at most the input length plus the number of transitions. Neither result supplies the simulation cost of a particular compiled universal program.

## Which interpreter has been constructed

| Source | Quantifiers and result | Terms still owed by the local reconstruction |
| --- | --- | --- |
| TFQM C6–C7 and TFQ-2601 | A single compiled TM0 halts on the paired code and input precisely when partial evaluation is defined. The source gives an output theorem at TM2. It counts 1,250 tape symbols plus two end markers and finitely many supported state markers. | Cite its evaluator, compilers, finite support, unbounded blank supply and source version. The 1,250 counts only the tape alphabet. |
| DER-16226–16228, core Lean | The eight-constructor Kleene language realizes each allowed total Boolean predicate as a halting domain. Negation and computable precomposition preserve the class. A Kleene program constructs the canonical start-word name. With the fixed machine law as a premise, `interpreter_bundle` obtains all four terms of the diagonal theorem. | The self-application theorem in core uses the concrete language and its representation of Booleans. It does not need the fixed TM to rule out a decider for that language’s own self-halting. |
| ExternalHosts, pinned Mathlib comparison | `machine_law` supplies the machine law for **every** code and natural input. `eval_agrees` preserves the evaluation graph, `translate_onto` covers every Mathlib program, and `no_mathlib_decider` ranges over **all finite words** of the supported machine alphabet. | Keep Lean 4.33.0, the TFQM source revision, Mathlib revision and classical dependencies attached. The selected external results use `propext`, `Classical.choice` and `Quot.sound`. The finite numbering is noncomputably chosen. |
| DER-16219 and the OWE-57 integration argument | `TerminalTrack.decode_terminal` returns the natural value on a reversed, marked singleton stack with any finite blank padding. The integration prose uses forward and reverse compiler relations to transfer the terminal state and projects its main track. | Bind the composed output equivalence at the exact compiler revision to a declaration and receipt. The reviewed external-host census records halting and the decider result. The terminal decoder has its own core receipt. |

The original TFQM reconstruction records Lean/Mathlib 4.35.0. Omega’s external comparison uses Lean 4.33.0, Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d` and three TFQM files from `fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`. The integration prose also cites individual compiler files at `56a005855ea17e0b0958f73ec801ae140b0a1679`. All three preserved TFQM sources match the census SHA-256 values in both the Omega checkout and its pinned Git objects. Those revisions belong to their respective comparisons. [TFQM sources](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d/lean4) · [Mathlib host](https://github.com/leanprover-community/mathlib4/tree/db584cd6d46c92f209a44c0f1c829460d327499d)

For a fixed rewriting system \(R\), write \(N_R(w) = \exists v,\; w\to_R^*v \land v\text{ is irreducible}\). In DER-188, the move from self-halting to \(N_R\) requires four facts. Each allowed predicate is realized by a program row, negation preserves the source class, self-halting is equivalent to \(N_R\) on the start word, and composing any allowed word decider with the start map gives an allowed code decider. The constant-decider fixture satisfies the bundle for its small class, yet the predicate on words is decidable by testing whether the word is empty. The computable-class and encoding terms determine which impossibility the result establishes.

The original [TFQM evaluator](../../../../../../lean4/GenesisCompUniv.lean) states the TM2 output and the TM0 halting results separately. The [core composition](../../../../../../fm/lean/Math/Computation/CanonicalStartWord.lean), [external fixed interpreter](../../../../../../lean4/ExternalHosts/FixedInterpreter.lean) and [terminal decoder](../../../../../../fm/lean/Math/Computation/TerminalTrack.lean) let the reader follow each change of model.

## A correction check anyone can trace

Give two machines the same two states and the same starting tape. In state zero, the first writes the symbol for false and the second writes the symbol for true. Each enters state one, where there is no transition. Both halt after exactly one transition for any initial word. Reading back the first marked cell distinguishes their results. Agreement on the domain and even on the exact clock leaves the returned value undetermined.

The [Rust controls](../../code/src/machine_boundary.rs) use the repository’s machine and word rewriter. They cover every bit string of length zero through four for the paired writers, an already halted empty output, the runner at three budgets, and an irreducible word that fails to decode as a configuration. The [verification record](machine_evidence.json) gives the compiler invocation, exact source hashes, actual test output, original Lean receipts and the source ranges for the comparison. The two interpreter modules were read against their archived external census. A fresh external build and a Rust implementation of its chosen table remain open.

## Next local obligations

1. Connect the stated binary framing, input orientation and blank convention to the fixed machine’s finite supported alphabet on a shared domain.
2. Give a single theorem and receipt for the decoded terminal value on the exact external machine. Compare a Rust implementation with it on common inputs, including zero, missing output and malformed tape.
3. Price the input translation, simulation and output decoding in elementary operations per input bit before using this machine for a P, NP or factoring time bound.
