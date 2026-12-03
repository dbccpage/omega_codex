# Which computation does the executable expose?

## Statement

Two specifications on one bit can name opposite accepted languages and produce byte-identical C. In the example below the executable returns its input, while a Lean proposition specifies acceptance. Both files contain checked proofs of one positive and one negative case. Changing the designated bit changes which words meet the specification. A client running the program sees the same two outputs. When the executable instead returns a Boolean proved to agree with the specification, the two executables give opposite answers. [Native control and implementation](../../code/claims/compiler_readout.py)

## Holds On (Terms)

The comparison fixes the module name, compiler, build configuration, input alphabet, observable output, and generated-file comparison. On the words `false` and `true` there are no hidden test inputs. A proposition describing a language, a function returning a Boolean, and a theorem connecting them play three different roles. On any carrier, if two total Boolean functions each return true exactly on their own language, their outputs agree on every word if and only if the two languages agree on every word. For the forward implication, substitute the common output in each correctness statement. For the reverse implication, compare the two possible Boolean values. A polynomial running-time claim also supplies an encoding, machine and cost bound. [P on declared terms](cmp-014.md) · [NP and verification](cmp-015.md)

## Discharges / Extends

| Acceptance in the source | Native output on (false, true) when returning the word | Native output on (false, true) when returning the verified decision |
| --- | --- | --- |
| The word equals false | (false, true) | (true, false) |
| The word equals true | (false, true) | (false, true) |

For a known finite domain of $n$ words, observe the correct decisions on $k$ distinct words. Each attained report is compatible with exactly $2^{n-k}$ languages. Restriction fixes those $k$ memberships. Any subset of the remaining $n-k$ words gives one extension, and taking that subset back from an extension gives the inverse. If the only reported function is the identity and has no correctness link to acceptance, even its complete truth table fixes zero membership bits. A Rust enumeration checks every language and every subset of observed words on domain sizes zero through six. [Enumeration](../../code/src/acceptance_reports.rs) · [Projection obstruction and its attribution](projection_obstruction.md)

The original compilation produced one aggregate initializer and eight subject files. The [earlier review](algebraic_queries.md) accounts for the initializer. For the other eight, the [receipt](compiler_readout.json) binds the whole original C file to its Lean source, module setup and pinned imports. It records every file’s regenerated digest and a digest of all defined function names. The eight files reproduce byte for byte across 29,197 lines. Clang identifies 1,127 function bodies. None has the direct symbol name returned by Lean for any of the 484 audited public theorem declarations. For each row below, a positive comparison uses an actual function body found by Clang and a symbol name determined by Lean from the loaded declaration.

| Subject file | Examples of computations present | Terms carried into the example |
| --- | --- | --- |
| AlgebrizationQueryEvasion | Find a pivot, build an evasion polynomial and evaluate an expression | A field, sample points and a suitable free column |
| AlgorithmicComplexity | Dispatch to a supplied family of prefix machines and search programs below a length | The machine family and the input program bound |
| BoundaryProjectionBridge | Build the two signed Bell vectors and evaluate joint parity | The given four-entry state and Gaussian-integer operations |
| CombinatorAndReversibleBasis | Toffoli, Fredkin and a finite reversible extension | A finite input encoding and storage for the fiber rank |
| CyclotomicQFT | Build a gate list and construct a Fourier matrix entry | Width, ring operations and the chosen phase convention |
| IrreducibilityAndHierarchy | Run a clocked program and use the Rule 90 shortcut | The specified program, clock or tape and queried cell |
| MultiwayCausalInvariance | Read path labels and attempt a collision or sequential step | A supplied path or labeled update on the named state |
| QuantumCircuitBridge | Check the Boolean promises and compute the small Grover circuit | The two-bit Boolean oracle and the supplied matrices |

## Counterexamples / Excluded Scope

The two identity executables exhaust both possible inputs yet fail to distinguish the two source languages. This is a collision of the *source-to-executable observation* in the four controlled builds. Identifying two executables by testing selected inputs is a different comparison. The eight subject files received whole-file regeneration and C frontend checks. The four small controls were linked and run. A matching C file establishes reproducibility on the pinned host. The earlier kernel replay accounts for the logical declarations and its 68 exclusions separately. [Lean object audit](compiled_objects.md) · [Source and axiom audit](quantum_package_evidence.json)

## Lean / Rust / Receipt Pointers

Run `python -B experiments/computation/code/review_corpus.py replay` to repeat the emission comparison, inspect C bodies, run the four native controls and enumerate finite language fibers. The checker verifies the two correctness propositions in Lean and links the controls with the toolchain’s C driver. Full-corpus validation checks the archived receipt against the frozen source hashes and the DAG routes. The source comparison covers the working-tree intake as identified in the [dated package comparison](computation_package_versions.md). AuthorityEffect None.
