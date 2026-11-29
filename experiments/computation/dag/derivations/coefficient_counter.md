# Which coefficient survives a finite counter?

AuthorityEffect None

## Statement

A counter records each exponent modulo \(M\) and adds the signed weights in each bucket. Suppose all Laurent exponents lie in \([-B,B]\). The table determines the coefficient at exponent \(j\), for every allowed input, exactly when \(M>B+|j|\). Thus the constant coefficient needs \(M>B\). Reading *every* coefficient from the same table needs \(M>2B\).

Jeremy H. Carroll’s *Projection Obstruction for Factorized States* asks which correlations survive the product of local marginals, and which later measurements can distinguish states with the same report. This arithmetic example asks the same question of a different map. Given a representation \(p\) and a requested answer \(a\), a single pair \(p(x)=p(y)\), \(a(x)\ne a(y)\) rules out every decoder of that answer from that representation. For a next-step answer, substitute \(a=p\circ T\). [Carroll’s paper and source spans](two_pulse_evidence.json) · [Quantum two-pulse calculation](reader_sources.md#two-pulses-with-the-same-interaction)

## Holds On (Terms)

Supply the integer exponent bound \(B\), a positive modulus \(M\), the target \(j\) in range, and a finite list of integer weights with their exponents. Repeated and negative terms are allowed. The complete observation is the function taking each residue to its sum. The list representation, natural and integer arithmetic, exponent ordering, and addition of weights are terms supplied by the host. No exponent, clock or counter follows from witnessed irreflexivity alone.

Shift exponents by \(B\). This relabels the buckets by a fixed rotation. On the inclusive interval \([0,N]\), a target \(t\) has no competitor exactly when both \(t-M<0\) and \(t+M>N\), with the inequalities interpreted in the integers. Equivalently \(M>\max(t,N-t)\). In that case reading the target’s bucket recovers its coefficient by summing the matching terms. Otherwise place a unit monomial at the target in one world and at its congruent competitor in another. Their **entire** bucket tables agree but their target answers are one and zero. Taking \(N=2B,\ t=j+B\) gives the stated threshold.

## Discharges / Extends

With \(B=3\), a two-bit counter has four buckets. Only exponent zero reaches bucket zero, so that bucket recovers the constant coefficient, including for signed inputs. Exponents \(-3\) and \(1\) both reach bucket one. A query for either of their individual coefficients needs a richer report. At \(B=M\), even the constant term becomes ambiguous.

In the credited VP/VNP package, `NS1/ApproxExtract.lean`’s `coeff_wrap_zero` uses precisely the strict span condition to extract the constant term. The paper-level `prop_approx_acc_exact` also bounds the number of terms and charges for indexing and execution. The local converse above explains why its span condition suffices and where it is sharp for unrestricted inputs on the interval. A smaller support set can have fewer collisions. [Extraction source](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/NS1/ApproxExtract.lean#L118) · [Paper-level theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/ApproxRound.lean#L473)

The ETH proof runs two counting machines together. Its contract compares completed runs with agreeing postprocessed outputs. The minimum-bound construction first proves that both runs return the same binary word counting assignments to the occurring variables. A decision procedure may then read whether this word encodes a positive count. The step bound pays for simulation on the finite host by a polynomial in input length and the smaller run time. [Two-machine contract](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/machines/TwoMachines/Defs.lean#L96) · [Agreement of counts](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/maintheorem/MinOfBounds/Main.lean#L64)

## Counterexamples / Excluded Scope

On \((x_0\lor x_1)\land(x_2\lor x_3)\), each clause has three satisfying assignments independently. Counting on the four occurring variables gives nine. Including one unconstrained declared variable gives eighteen. Both decision bits say yes. Agreement after this projection cannot justify selecting a counting algorithm by its decision bit alone.

The catalog supplies related checks. DER-44986’s unused flags preserve satisfiability while changing counts. DER-44991 reports that pinning a reference pole gives three models for its encoding of \(x\lor y\), while leaving the pole free gives six. DER-44988 exhibits a second failure mode. Summing over an already eliminated port doubles six to twelve. An exact elimination rule tracks whether the port is still live. The dated external-search receipts in the inventory supply provenance for candidate proofs. Their dashboard counts and search hits do not settle a theorem. [Source-specific readings and hashes](coefficient_counter_evidence.json)

## Lean / Rust / Receipt Pointers

The local Lean proof covers arbitrary finite signed lists, arbitrary positive periods and arbitrary decoders of the complete table. Rust enumerates targets across 13 spans and seven widths, exhibits two different polynomials with the same whole table, and checks the 9-versus-18 formula. Both local checks use their host arithmetic. Fresh execution covers these local controls. The external ETH and VP/VNP proof bodies in the receipt were read against the pinned source. Their full dependency-closure replay, computational costs of constructing the VP/VNP data and any transfer to the program’s machine model remain open. External package credit belongs to Claude (Anthropic), with source distributed by Anthropic PBC under Apache-2.0. Carroll’s paper is version 6.9.26, CC-BY-4.0. [Lean proof](../../lean/ComputationReview/CoefficientCounter.lean) · [Rust controls](../../rust/src/coefficient_counter.rs) · [Source and execution receipt](coefficient_counter_evidence.json) · [External module import ledger](external_package_imports.jsonl)
