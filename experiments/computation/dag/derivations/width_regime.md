# Which width selects the counting algorithm?

AuthorityEffect None

## Statement

A formula with one singleton clause can be supplied as either a 3-CNF or a 4-CNF. Both spellings describe the same satisfying assignments on the same ambient variables. In the two counting arguments reviewed here, the algorithm first decodes the clauses. It uses their largest length, with a floor of three, to choose between the main solver and exhaustive enumeration. The declared width still enters the analysis of input length and running time.

## Holds On (Terms)

Let \(k\ge1\) be the declared width, \(n\ge4\) the ambient variable count, \(K_0\) the initial solver level, and \(w=\max(3,\max_{c\in\varphi}|c|)\), taking the inner maximum as zero for an empty formula. The source uses its duplicate-free k-CNF representation, padded binary encoding, and a count over **all n variables**, including unused ones. It supplies a main solver, a rewriting routine, an exhaustive machine and a machine that implements the branch choice with measured overhead. The test is

\[
K_0^{17}\le n \quad\land\quad 2^{w^4}\le n.
\]

The main branch re-encodes the same clauses and variable domain at width \(w\). The exhaustive branch takes the supplied word. Both produce the count in \(n+1\) low-bit-first digits. Reading and rewriting the input costs time. [Pinned front end](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/variables/PairsToBound/FrontEnd.lean) · [Pinned exhaustive solver](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/variables/PairsToBound/Exhaust.lean)

## Discharges / Extends

The fixed-width route gives one machine for every fixed \(k\), then permits a time constant \(C_k\). Its exponent is \(C_k n\log_2\log_2 n/(\log_2 n)^\alpha\) under the stated solver and numerical premises. For each fixed width only finitely many sizes require exhaustive fallback. Taking a maximum over those sizes is where dependence on \(k\) can enter. The uniform route instead supplies a single \(C\) before \(k\), with exponent \(C k^2 n\log_2\log_2 n/\sqrt{\log_2 n}\). Its proof separately charges the exhaustive cases when \(n<K_0^{17}\) or \(w^4>\log_2 n\). [Fixed-width conclusion](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/variables/FixedWidthSteps/Main.lean) · [Uniform conclusion](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/variables/PairsToBound/Main.lean)

The eight FixedWidthSteps files and seven PairsToBound files were read in full. In the pinned package, following local imports from `Solution` reaches the seven PairsToBound files. The other eight are reached from `FixedWidthSteps.Main`, which also reaches six PairsToBound files. Both are useful entry points for reading the formalization. A sixteenth full reading traces the encoded-length identity and its separate time estimate in ClauseBound.Alg.End. The exact length holds for any supplied clause list. Its quadratic upper estimate additionally needs positive width, at least one clause, and the domain bound n ≤ km. The [receipt](width_regime.json) records an attributed reading, declaration link, full source hash and direct imports per file, plus a concrete import path for each reachable target.

## Countermodel

Set \(K_0=2\), \(n=2^{81}\), and use one positive singleton clause. The main branch is selected with either legal header because \(w=3\) and \(3^4=81\). Substituting the header 4 into the test would demand \(n\ge2^{256}\) and send the same formula to the exhaustive solver. At \(n=2^{81}-1\), the actual-width test also chooses exhaustive search. A common satisfying-assignment count therefore establishes neither the branch used nor its time bound. The example evaluates the predicates symbolically. [Lean proof](../../lean/ComputationReview/WidthRegime.lean) · [Finite Rust checks](../../rust/src/width_regime.rs)

Fix the header itself at four. Compare \(A=x\land(x\lor y)\) with \(B=x\land(x\lor y\lor z\lor t)\) on the same domain. Every assignment gives the same answer to A and B. Their actual widths are three and four under the floor convention, so at the same \(K_0,n\) the specified chooser sends A to the main solver and B to exhaustive enumeration. Both words contain two clauses with four padded slots each, so even their encoded lengths agree. The upstream length identity gives \(k+n+2+mk(\lfloor\log_2(2n)\rfloor+1)=n+670\) bits for each. Giving a reader that length and the entire truth function still loses this implementation decision. [Pinned encoded-length theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/rates/ClauseBound/Alg/End.lean) The local no-decoder theorem proves this on the two displayed inputs. [Carroll’s observer question and other computation examples](projection_obstruction.md)

## Open obligations

The local Lean checks the width bounds, the integer threshold equivalence and the boundary example. The Rust replay checks the integer predicate on a bounded domain. Neither executes a counting machine on the symbolic instance. The upstream results still require their solver pieces, numerical bounds, finite-alphabet encodings and simulation costs. Reconstructing those terms from U0 and obtaining independent runtime evidence remain open. Credit for the external manuscript goes to Claude (Anthropic) as listed in the source, and the Lean development is from Anthropic’s formal-math release. [Package and credit](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth)
