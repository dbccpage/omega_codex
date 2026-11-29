# What two fair marginals forget

AuthorityEffect None

## Statement

Jeremy H. Carroll’s *Projection Obstruction for Factorized States*, §4.3.2, gives two classical states with the same one-bit marginals. In one, the pair is equally likely to be 00 or 11. In the other, all four outcomes are equally likely. Both marginal hierarchies are consistent under restriction. The difference is visible to the joint question “do these bits agree?” The answers are always and half the time, respectively. [Credited manuscript, version and exact source spans](pair_marginals_evidence.json)

## Holds On (Terms)

Supply an ordered pair of binary positions, nonnegative integer counts for 00, 01, 10 and 11, and a common sample size \(2d\). The retained report consists of the two row sums and the two column sums. Both positions are fair, so every marginal sum equals \(d\). Probability interpretations use \(d>0\). The formal result also covers the empty count table at \(d=0\). Position names, counts, their additive combination and joint observations are additional terms beyond a witnessed irreflexive relation.

## Discharges / Extends

Write \(k\) for the number of 00 observations. Fairness forces the table to be
\[
\begin{pmatrix} k & d-k \\ d-k & k \end{pmatrix},
\qquad 0\le k\le d .
\]
The row and column sums are the same for every \(k\). The joint count of equal bits is \(2k\). Hence at fixed \(d>0\) the report leaves exactly \(d+1\) possible tables. A supplied equality count singles out the table. To determine which table was used, any additional report must distinguish those \(d+1\) cases. This is a count of distinguishable answers on the specified class. It supplies no bound on the time to obtain the answer or on the class of all computations.

At \(d=2\) the correlated and independent tables have agreement counts four and two. With probabilities normalized by four, their entrywise difference is \((1,-1,-1,1)/4\), with raw trace norm one as diagonal density matrices. The paper gives a further quantitative result for evolving states. From a product initial state with the stated one- and two-site interactions it bounds the local raw defect below by \(\nu_e t-24g^2t^2\). Here \(\nu_e\) measures the velocity component out of the product states and \(g\) bounds the full incident interaction strength. A nonzero commutator can have zero normal component. The term \(24g^2\) comes from the integral remainder and the bound \(48g^2\) on the residual’s second derivative. This dynamical estimate is read from the source. The local Lean and Rust below establish the finite count-table results.

## Counterexamples / Excluded Scope

The perfectly anticorrelated and perfectly correlated tables give the same report and agreement counts zero and \(2d\). Every function of the marginals alone gives them the same answer. The counterexample is already classical. Entanglement and physical realizability have additional terms. For an example involving a later interaction, two successive quantum pulses reveal a difference hidden by the first local report. For an arithmetic example, a finite counter can preserve one coefficient even when other exponents coincide. [Two-pulse result](reader_sources.md#two-pulses-with-the-same-interaction) · [Coefficient threshold](coefficient_counter.md)

The same test finds a concrete failure in the computation catalog’s Fano patch. At boundary 000 the legal interior lifts 1111 and 0111 have opposite exchange signs under the probe’s chosen sign rule. Even a known function selecting one legal lift cannot tell you the sign of the lift that was actually used. After closing four terminals, the unsigned count is 1,250 and the signed sum is zero. The archived Python pilot reproduced all expected fields, including 8,192 assignment comparisons. Its Lean audit records 19 declarations and the three direct imports are bound to the revision used by the authors. [Omega Codex source basis](https://github.com/dbccpage/omega_codex/tree/759656e04e1d39041c62c7a1b85d7e614434380c) · [Fano file readings and replay](pair_marginals_evidence.json)

For a proposed step in the computation DAG, specify the input states, the report \(p\) and the required answer \(a\). If \(p(x)=p(y)\) while \(a(x)\ne a(y)\), record the pair and the exact inference it blocks. For a next-step claim under a specified transition \(T\), the answer to compare is \(p(Tx)\). For a complexity claim, also record the cost of producing the report and decoding it. Sufficiency on its own supplies no algorithmic cost.

## Lean / Rust / Receipt Pointers

The four local theorems characterize the fair tables, construct each table with the supplied marginals, prove that equality counts distinguish the family, and rule out a decoder from the marginals for positive \(d\). Rust exhausts every table with these marginals for \(0\le d\le12\) and checks Carroll’s classical example by integer arithmetic. The finite parameterization is the local reconstruction. Carroll supplies the source example and the two-site setting, CC-BY-4.0. [Lean proof](../../lean/ComputationReview/PairMarginals.lean) · [Rust controls](../../rust/src/pair_marginals.rs) · [Execution and manuscript receipt](pair_marginals_evidence.json)
