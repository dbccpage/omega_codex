# From a halting run to P and NP

AuthorityEffect None

**Statement**

A machine that halts on one input supplies a run. To place a language in P, the same finite machine, start state, readout and two natural constants must work on every input. In the one-head binary tape model, the repository proves that reading the final state and reading a clean output word define the same class. Its analogous result for NP uses a polynomial-time verifier and a bounded certificate.

**Holds On (Terms)**

Write `x` for the input word and `y` for the certificate. Tape cells hold blank, zero or one. The head starts on the blank immediately before the input. An enabled transition costs one. Acceptance by state permits arbitrary final tape and head position. Acceptance by clean output requires exactly the word `[true]` on a contiguous output tape, with the head on the blank before it.

For P there must be a single deterministic program and constants \(a,b\) whose run terminates within \(a(|x|+1)^b\) transitions and decides membership for every \(x\). For NP there must be constants \(c,d\) and one verifier language \(V\in P\) such that

\[
x\in L\quad\Longleftrightarrow\quad
\exists y,\ |y|\le c(|x|+1)^d\ \land\ V(\operatorname{tpair}(x,y)).
\]

The encoder doubles each bit of `x`, appends `10`, then copies `y`. Its length is \(2|x|+2+|y|\). The verifier's clock uses that entire length. The witness bound uses the original input length. Neither bound prices the search for a witness.

**Discharges / Extends**

- **Cost to compose.** A clean program returns its word ready for the next program, for any amount of blank padding. The composed program changes control with one transition. Its exact count is \(k_1+1+k_2\), where the second run takes the first run's output. A timed decider's proof of termination within the clock rules out the default value used internally for timeout.
- **Two acceptance conventions.** A clean decider can inspect its output and decide by state with at most three further transitions. Conversely the construction simulates the state decider, clears four stacks and writes the answer. Its intermediate bound is \(|x|+8t+6\) stack instructions for a tape run of length \(t\). Compiling that routine back to the tape supplies a polynomial bound. This establishes `StandardTapeClasses.p_iff` and transports the verifier in `np_iff`.
- **Why P enters NP.** A P decider can ignore the witness after first projecting the paired word onto its input. The clean tape projector costs at most \(320(|w|+1)^2\) transitions on any word. On a valid pair its output is exactly `x`. Choosing an empty witness gives the inclusion. The new edge from [P](cmp-014.md) to [NP](cmp-015.md) also identifies the class to which the verifier must belong.
- **Changing a verifier's input.** The pair map transforms the first component and preserves the witness. The guard computes the translated input's witness allowance, compares the witness length, and runs the verifier on the reconstructed pair if it fits. Its polynomial bound includes this work for each fixed pair of constants. The parsing bound \(7|w|+5\) counts stack instructions. The compiled pair writer in `TapePairMap.pair_run` has a separate bound of \(1200(|x|+|y|+1)^2\) tape transitions on its prescribed initial layout.

**Counterexamples / Excluded Scope**

The word `1` cannot encode a pair. The eight-state projector erases the unpaired bit and returns the empty word in three transitions. The thirty-state clean projector appends a trailer `101` before scanning. It sees `11 01`, retains the first bit, and returns `1` in 37 transitions. Both machines satisfy their pair-projection claims. Substituting one for the other on arbitrary bit strings would change a verifier that tests for `[true]`. A second boundary is `01` versus `10`. The pair decoder reads both as two empty components, while the encoder produces only `10` for that pair.

The cost-model laws also have a counterexample to a stronger inference. In `fnModel`, a program is any word function and the charged work is its output length. In `oModel diagOracle`, each finite program has its own bound on adaptive oracle queries. Both models satisfy the cost, pair-length, projection and transport structures. The former satisfies its internal NP-subset-P statement, the latter refutes it. This leaves the ordinary tape P-versus-NP question open.

The finite-branching choice replay in DER-191 requires a branching bound. Connecting it to tape NP still requires an encoding of the choices and a polynomial cost for guessing, replay and verification on the specified machine. The statement of `StandardNP` alone supplies the verifier formulation.

**Lean / Rust / Receipt Pointers**

The [class evidence](tape_class_evidence.json) identifies the source bytes, archived theorem checks, exact declaration locations, imports, recorded axiom dependencies and local projection controls. The [source inventory](../source_inventory.jsonl) distinguishes the sections read from files reviewed in full. DER-191 credits the budget construction to `19L57G1@217130a61a1c591d42f746f7508ffa27b6f7b03b` and the rewriting base to TFQM. The input conventions and quantitative costs above follow the Omega Codex modules listed in the evidence.


## What the six-specification spot-check counted

The historical spot-check compared six external challenge descriptions with the tape classes. Its package scan visits the eight modules under `lean4/FromU0ToComputation/`, totaling 440,516 bytes. The sibling import file adds 405 bytes. Counting that file gives the nine files and 440,921 bytes reported in the prose. Its eight imports lead to separate obligations for multiway histories, irreducibility, algorithmic complexity, combinators, quantum circuits, algebrization, cyclotomic QFT and boundary projection.

The script searches source text and reads comparator settings. Its directory scan on an absent directory can yield zero files and zero markers. Its baseline gate tests marker counts without requiring a positive file count. The recorded receipt does contain eight files. It offers no kernel comparison for the six external solutions. Read-only input heads and work tape space, rational RAM operand sizes, length-uniform circuit generation and finite-word RAM instructions each need their own cost correspondence before importing a result into the ordinary tape class. [Original spot-check note](../sources/snapshot_recovery/tier1_lean_spec_spotcheck_2026-11-26.md) · [Original scanner](../sources/snapshot_recovery/tier1_lean_spec_spotcheck.py)


<a id="projection-and-the-next-readout"></a>

## Projection and the next readout

Jeremy H. Carroll’s *Projection Obstruction for Factorized States* (v6.9.26, CC-BY-4.0) supplies a concrete way to test a proposed record. Write down what it retains, \(q(s)\), and the answer a later observer wants, \(F(s)\). If two allowed states have the same record and different answers, no deterministic reader of that record can give both answers. Constructing an effective reader and bounding its cost are further obligations. [Paper, §7.8 and Theorem 7.12](../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md)

On the Ising ring with at least five sites at the graph-state time, the evolved state and the maximally mixed product state give the same two-site density matrix on every pair. They disagree on the three-site observable \(Z_{j-1}X_jZ_{j+1}\). The paper goes further. If a product state matches the zero single-site \(X,Z\) expectations to error \(r\), its absolute three-site expectation is at most \(r^3\). Matching the true value of magnitude one within the same error requires \(1-r^3\le r\). Theorem 7.12 gives the attainable ring minimax value, the positive root of \(r^3+r=1\). For five spins we independently summed the integer amplitudes \((-1)^{m/2}\), with \(m\) the number of unequal neighboring bits and common normalization \(1/\sqrt{32}\). All ten two-site reductions were \(I_4/4\) and all five stabilizer expectations were \(-1\).

On the tape take \(q=\mathtt{dec}\). The raw words `1` and `10` both decode to the empty pair. The clean tape machine returns `1` on the former and the empty word on the latter. The new Lean theorem `clean_output_does_not_factor_through_dec` rules out a reader of the decoded pair that reproduces this machine on **all raw words**. Restricting the task to canonical pairs changes the answer. The first decoded component then suffices by `CleanProjection.output_pair` and `dec_tpair`. [Local proof](../lean/ComputationReview/TapeProjectionCases.lean) · [Replay record](tape_class_evidence.json)

The existing quantum bridge contains a separate two-qubit example. The plus and minus Bell vectors give the same reduced matrices, while a joint Hadamard and parity readout gives opposite results. Its integer weights use unnormalized vectors and cleared gates. A sum, count, or existential test over a fiber asks a different question from recovering an individual member’s value. Even exact recovery as a function of a record leaves the time needed to compute it open. [Bell collision in the computation package](../../../experiments/computation/from_u0_to_computation/lean4/FromU0ToComputation/BoundaryProjectionBridge.lean)
