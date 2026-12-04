# What the sparse compiler counts

AuthorityEffect None

## Statement

For a finite CNF formula, the compiler constructs triples of Boolean ports that must contain both colors. Each satisfying input assignment has exactly one coloring when the reference port is fixed to false, and exactly two when its color is free. The count uses **all declared ports**, including those occurring in zero triples. For a clocked local machine the input witness is a word of exactly one shared choice bit per step. Two different words count twice even when they reach the same accepting state. [Compiler proof](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L1793) · [Machine theorem](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L1962)

## Holds On (Terms)

The source supplies a type with decidable equality and an exhaustive variable list without duplicates. There are two choices of orientation, ordinary natural-number addition, and an explicit list of assignments supported on the stated carrier. A shadow that records only whether an extension exists loses its multiplicity. The host supplies functions, lists, finite types and equality. The direct project imports are `Computation.LinearMachineCompiler` and `Computation.ErasureCountingAndBarriers`. The kernel receipt identifies eleven transitive project inputs. [Source and imports](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean) · [Archived receipt](../../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json)

## Discharges / Extends

The three reference wires have a common value \(p\). At literal position \(j\) the corresponding flag is \(p\mathbin{\mathrm{xor}}\) the disjunction of the first \(j+1\) literal values. Each flag is determined. An empty clause gives a triple of references that cannot contain both colors. A ten-report block carries each signed wire to its next occurrence with a unique internal coloring. For \(s\) signed triples this gives \(30s\) block reports and \(s\) clause reports. If the input has \(m\) clauses and \(L\) literal occurrences, the final length is at most \(31(4+m+3L)\). The root of each declared input is also present when the input has no occurrences. [Clause translation](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L756) · [Port enumeration](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L1133) · [Exact report count](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L1536)

For the machine theorem, a choice word fills every branch variable and determines every tableau cell by the update rule. Reading the branch variables back recovers the word. The reverse direction uses induction from the supplied starting row. For width \(w\), clock \(t\) and at most \(k\) taps per cell, write \(B=w+tw2^{k+1}+1\). The number of emitted reports is at most \(31(4+B+3B(k+2))\). This measures output size. A uniform tape implementation still owes the time to enumerate occurrences, number the typed ports, encode the result and supply the complete carrier. [Finite-word proof](../../lean4/ReachWitness.lean#L251) · [Reduction obligation](cmp-016.md)

## Counterexamples / Excluded Scope

For the formula consisting of the unit clause \(x\), declare either just \(x\), or both \(x\) and an unused input \(y\). After numbering the incident ports consecutively, the **entire ordered lists of 248 triples agree**. Enumerating the declared ports gives the following counts. With two free inputs and no clauses, the discrepancy grows to a factor of four. [Executable comparison](../../code/check_sparse_carrier.py)

| Formula and declared inputs | Declared ports | Incident ports | Pinned | Unpinned | Unpinned on incident ports alone |
| --- | ---: | ---: | ---: | ---: | ---: |
| \(x\), on \(x\) | 197 | 197 | 1 | 2 | 2 |
| \(x\), on \(x,y\) | 198 | 197 | 2 | 4 | 2 |
| Empty conjunction, no inputs | 99 | 99 | 1 | 2 | 2 |
| Empty conjunction, two free inputs | 101 | 99 | 4 | 8 | 2 |
| \(x\lor y\), on \(x,y\) | 271 | 271 | 3 | 6 | 6 |

The compiler intentionally removes unused auxiliary flags. Those differ from declared source variables. On \((y\lor\neg x)\land x\), the older maximum-width translation leaves one auxiliary flag free, giving four signed assignments. The sparse compiler has one pinned coloring and two unpinned colorings. An empty clause has no colorings. [Formal controls](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L548)

The binary report encoder takes triples of natural-number port indices. Its length bound assumes each index plus one is strictly below \(2^d\). The array verifier charges one step per report and reads an out-of-range index as false. The binary clock lemma takes the numerical clock and the list of low-order bits as **separate arguments**. It carries through the supplied polynomial bound on the former and proves the latter represents a number at least \(2^{\text{number of low-order bits}}\) under the implicit leading one. Using the bit word as the actual clock needs an equality relating them. The local NP, counting and ETH obligations remain open. [Encoder and verifier](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L2111) · [Clock theorem](../../../../../../fm/lean/Math/Computation/SparseCountingCompiler.lean#L2229)

A second control compiles the two children of a proposed split on the same three declared variables. The parent \((x\lor y)\land(x\lor z)\) has five pinned colorings. The child \(x\) has four and the child \(\neg x\land y\land z\) has one. Dropping the latter child's \(\neg x\) guard counts \((1,1,1)\) twice. The replay checks each decoded assignment against its leaf membership. The external sparsifier proves its own rule assigns each satisfying assignment to one leaf position. [External proof and local controls](uniform_width_sparsification.md) · [Lean counting identity](../../lean4/LeafMultiplicity.lean) · [Rust overlap checks](../../code/src/leaf_multiplicity.rs)

## Lean / Rust / Receipt Pointers

The source matches the archived Lean 4.33.0 receipt, as do both direct imports and all eleven project inputs. The receipt checks 63 theorem declarations. It reports exactly `propext` and `Quot.sound` for the parity, padded-flag, sparse CNF, machine-count, verifier and clock theorems. The local Rust tableau test separately enumerates 2,048 assignments per machine variant. For a shared branch bit the XOR variant has zero accepting models and the XNOR variant has four. It also checks an inconsistent row made possible by assigning independent choices to two sites. [Kernel receipt](../../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_sparse_counting_compiler_verification.json) · [Rust tableau test](../../code/src/reach_witness.rs) · [Local native replay](native_replay.json)

From the repository root, run `python -B -m experiments.computation.code.check_sparse_carrier`. This uses the erasure project's compiler and raw-triple backtracker. For thirteen cases it independently evaluates each source assignment, checks the full multiset of decoded assignments and orientations, then counts the incident triples again and compares every fiber. An omission control that discarded models with a true isolated port failed on \(x\) with free \(y\). [Replay](../../code/check_sparse_carrier.py) · [Source compiler and backtracker](../../code/review_bridges_check.py)
