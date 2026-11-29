# Which verifier questions survive witness erasure?

AuthorityEffect None

## Statement

The ETH package's verifier receives one bit string containing a witness and a formula. It can discard the witness when the machine it calls already decides that formula. The same erasure loses information needed to price the input.

## Holds On (Terms)

Let $w$ be any finite Boolean witness and $x$ a formula word. Write $E(w,x)=1^{|w|}0wx$. The initial run of ones gives the witness length. After its terminating zero, skip exactly that many bits. On words of the form $E(w,x)$, this leaves $x$. The theorem concerns this specified input format. The wire length is $2|w|+1+|x|$.

## Discharges / Extends

For any function $q$ of the payload, stripping a valid frame and then applying $q$ returns $q(x)$. The source verifier applies a supplied SAT decision and negates the bit. A list of lists of literals can be read as k-DNF or k-CNF. An assignment falsifies the disjunction of conjunctions exactly when its bitwise complement satisfies the conjunction of disjunctions on the very same literals. This accounts for the change of meaning even though the word passed to the SAT decider is unchanged. [Anthropic's semantic and parsing lemmas](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/Cor/NSETH.lean)

The source's stepped verifier receives a decider at exponent $δ/2$ with polynomial-time steps. The Turing-machine simulation accounts for both variable count and witness length. For a tautology, the empty witness suffices to meet the advertised bound in the variable count alone. In the reverse direction, determinism makes the value of any timely accepting output agree with the value the simulation eventually computes for that same witness. This is a statement about time on accepting witnesses. Transferring it to a model that clocks every branch is a separate obligation. [Machine proof](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/ViaGrouping/CorNSETH.lean) · [Definition of recognition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/networks/Eight/Cor/NSETHDefs.lean)

## Counterexamples / Excluded Scope

The empty formula payload can be framed with an empty witness as `0` or a one-bit witness as `101`. Both yield the empty payload. Their wire lengths are 1 and 3. No function of the recovered payload can return the frame length on all valid inputs. A supplied deterministic decider can make the witness irrelevant to its answer. General NP verification still permits the answer to depend on the witness. This slice leaves the existence and running time of the assumed family of SAT deciders open in the local DAG.

## Lean / Rust / Receipt Pointers

Lean proves exact stripping on every valid frame, preservation of every payload readout, the wire-length formula and the failure of any payload-only wire-length decoder. Rust checks 961 framed word pairs and all 463 ordered formulas with at most two clauses of length at most two over two variables, including empty formulas, empty clauses and repeated literals. The receipt credits the five upstream modules, records each import and distinguishes the local controls from the original machine theorems. [Lean](../../lean/ComputationReview/WitnessPayload.lean) · [Rust](../../rust/src/witness_payload.rs) · [Five source readings and native results](witness_payload.json)
