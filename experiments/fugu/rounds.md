# Ten finite tests for One and Aleph

**AuthorityEffect: None.** These are host-authored responses to [the ten prompts](prompts.txt) using the [source packet](prompt.md) and Aleph sources at `395c1de8d751958fd5c16469ba780f7f1ac3b0d3`. The dry run assembled all ten packets. Live dispatch stopped during configuration before the first request. No Fugu candidate or verification receipt was produced.

**Verification.** The seven groups in [check_rounds.py](check_rounds.py) passed with exact integer arithmetic. Lean elaboration and the printed axiom dependencies remain unverified. The statements below distinguish Lean source, executable witnesses and open interpretations.

## Lower than Mark

[PreMark](../../fm/lean/Aleph/0.0.0.0.0.PreMark.lean) and [Mark](../../fm/lean/Aleph/0.0.0.0.0.Mark.lean) share the existing address. The header import orders them. Section IDs for this shared leaf use the existing module suffix convention. No numeric path moved.

For a supplied shape $S$, consider a reader $r_X:(S\to X)\to X$ natural in the result type. Set $i=r_S(\mathrm{id})$. Naturality along $a:S\to X$ gives $r_X(a)=a(i)$. Conversely any supplied slot defines a natural reader. Empty input admits no reader, and two exchangeable inputs admit no swap-invariant natural choice. At Unit the unique slot gives Mark's evaluation law. This is a conditional classification on host types. The shape, maps, equality and naturality are explicit costs. It supplies no first occurrence.

## Round record

The paper modules are under [One](../../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/One).

|Round|Lean source and result|Limit or control|
|---|---|---|
|1|LocalCuts uses an explicit finite port signature, ordered cut list and table. MEET reduces the first match, HOLD tests the scan, BIND records a nonempty quiet fragment, MARK is a context projection and FORGET drops the retained head.|The allowed decoder and the policy permitting it are separate terms. A positive recurring cost forces growth only under non-erasure.|
|2|LocalCuts separates an empty scan, successful deletion and a self-loop. A loop remains pending at every finite fuel. The existing SymbolGame refusal theorem splits two reports after one permitted action.|No termination oracle. Core's empty-source example has no collision and no total decoder. Quiescence makes no prediction about later contexts.|
|3|LocalCuts compares totals on parallel paths. Endpoint shifts cancel. Two flat segments with displacements +4 and −4 reunite after coordinate time 10, with proper counts 6 versus 10.|The one-leg example in the transcript ends at different positions. A reunion discrepancy does not diagnose curvature. AlephBridge connects the triangle criterion to RelativeClocks and CyclePeriod.|
|4|FiniteTests uses correlations (15,20,20,−15)/25. Each cell is (25 ± numerator)/100. Marginals are 1/2. The sum of winning probabilities is 340/100 against a classical ceiling of 3. The PR control reaches 4.|The weighted-list theorem is rational. The same pointwise ceiling integrates against any positive normalized joint law. Equal-norm integer probes yield 14/5. The squared bound uses supplied Cauchy and parallelogram terms. LpBell has the same score but a different first cell, 17/40 versus 40/100.|
|5|FiniteTests.Process gives eight two-dimensional Gram blocks, an integer Pauli contraction with arbitrary scaled trace-preserving local matrices, an order-mixture ceiling and the game table. Python checks the full matrix and strategy independently.|See the process argument below. Lifting the matrix contraction to a general complex CPTP library in Lean remains open.|
|6|Transport uses Aleph.Algebra.signedCycle. Odd parity obstructs gauge removal. Two invariant clock histories have identical marginals. The antisymmetric sheet pair has ordinary projection zero and signed projection twice its amplitude.|The frustrated scalar equations force zero. Adding a quarter-turn at each step allows (1,0) and (0,1). Transport is supplied. Sign cancellation implies no complexity lower bound or physical spin law.|
|7|Transport gives a four-bit inverse and a bijection of each two-bit exterior fiber with the four hidden pairs. Python enumerates all prefix fibers with sizes 16, 8, 4, 2, 1 and recovery of zero, zero, zero, two and four individual bits.|For uniform input the residual log size is 4−t. At the same two slots a point preparation has entropy zero, a uniform preparation has two bits, and identity reveals a bit hidden by the scrambler. Cut size alone cannot fix the entropy or the decoded observables.|
|8|TOEV0 couples the tick discrepancy 4 and CHSH excess 20 as shears and applies the triangle sign to the commutator. The first coordinate is −80, zero when either shear vanishes and +80 when the sign flips.|The coupling is chosen. XZ and ZX already differ in fixed-order circuits. Coherent order interference requires extra operations. No inference of causal nonseparability follows from noncommutation.|
|9|TOEV0.audit records collision, missing decoder, erasure, lost phase and hidden suffix. The Python controls test the process, sign convention and finite countermodels.|A fixed input never forces a nonempty encounter. Neither the clock nor the horizon model answers a question about the beginning of the universe.|
|10|TOEV0 imports the finite branches and exposes the supplied trace adapter. AlephBridge ties the standalone package to the larger repository only for cross-checking.|The typed obligations for GR, QM, gravity dynamics, continuum, cosmology and consciousness have no default solution.|

## Matrix and tomography checks

Write $W=5I+3IZZI+4ZIXZ$ in input/output order for Alice then Bob. The process is $W/20$. The replay checks $W^T W=10W$ and symmetry, hence positivity even on complex vectors by the real Gram factorization. For each local Choi matrix the four partial-trace equations fix four entries. The twelve free directions and one scale direction span every scaled trace-preserving matrix over the complex numbers. Testing the bilinear contraction on the 169 basis pairs gives $20s_A s_B$. This extends by bilinearity, including nonpositive directions. Positive local instruments give nonnegative probabilities by positivity of the tensor product and trace pairing. The concrete Choi factors use $I$, $I±X$ and $I±Z$, all positive. The replay checks all 32 weights, total 320 per input, and 2176/2560 = 17/20 against 3/4. The positive diagonal control $5(I+ZZZZ)$ gives zero with copy and NOT.

For real two-level systems take $J$ skew with off-diagonal entries 1 and −1. The two states $(I±J⊗J)/4$ are positive and have trace one. Real symmetric product effects cannot distinguish them since each local contraction with $J$ vanishes. Complex Hermitian probes can use $iJ$ on both sides. The example depends on restricting the local effects to real symmetric matrices.

## Replay

Use the pinned Lean 4.33.0 toolchain. From the repository root in Bash run

```bash
python experiments/fugu/check_rounds.py
root="$PWD"
paper="$root/atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4"
(cd "$paper" && lake build One && lake env lean One/TOEV0.lean)
cd fm/lean
lake build 'Aleph.«0.0.0.0.3.Obstruction»' 'Aleph.«0.4.1.2.0.RelativeClocks»' \
  'Aleph.«0.4.4.0.9.Bridge»' 'Aleph.«0.6.4.2.1.LpBell»' \
  'Aleph.«1.2.0.0.55.CoherentPreparations»'
LEAN_PATH="$paper/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean "$root/experiments/fugu/AlephBridge.lean"
```
