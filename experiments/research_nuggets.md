# Research Nuggets

Unintegrated mathematical results, operational principles and research questions.

Destination assignments are provisional. Check existing implementations before introducing new definitions or theorems.

## Mathematical and operational ledger

| ID | Destination | Mathematical content / principle | Status |
|---|---|---|---|
| RN-001 | One | \(O_{\pi,d}(a,b)\iff\pi(a)=\pi(b)\land d(a)\ne d(b)\). An obstruction is a distinction required by a demand but erased by a report. | Established |
| RN-002 | One / Aleph | Wiring identity and observational indistinguishability are different relations. Neither should silently replace the other. | Established distinction |
| RN-003 | One | An inscription does not independently determine its interpretation, carrier or relational structure. | Formalized |
| RN-004 | Aleph IR | \(\Theta_D=\bigcap_{d,C}\ker(d\circ C)\). The largest demand-preserving congruence determines the coarsest adequate compositional representation. | Established mathematics |
| RN-005 | Aleph IR | \(\Theta_{D_1\cup D_2}=\Theta_{D_1}\cap\Theta_{D_2}\), for fixed contexts. Additional demands can only refine the semantic quotient. | Proved |
| RN-006 | Aleph IR | Kernel equivalence does not preserve every structural property of a report. Equal factorization behavior need not imply equal images or additive structure. | Formalized |
| RN-007 | Aleph IR / Normal Forms | A canonical semantic normal form need not be computationally efficient. Semantic minimality and computational minimality are separate obligations. | Established distinction |
| RN-008 | Aleph IR | Minimal joint representation need not equal minimal independently composable representation. | Verified finite witness |
| RN-009 | Aleph IR / Woland | An optimal compression of a completed computation need not adequately represent its independently evolving components. | Established principle |
| RN-010 | Aleph IR | Reconstructive Lift exists iff identical retained receipts and evidence determine isomorphic required refinements. | Established factorization |
| RN-011 | Woland | An obstruction certificate need not be a repair certificate. Detecting inadequacy does not establish how to repair it. | Proved |
| RN-012 | Woland / Immune System | Internal reducedness does not establish external adequacy. A representation can be internally irreducible while omitting necessary distinctions. | Proved |
| RN-013 | Woland | Separate Forget, Refine and Lift. Refining an equivalence relation on an available carrier is not reconstructing destroyed information. | Operational requirement |
| RN-014 | Woland / Immune System | Every result should expose its verified content, dependencies, unresolved obligations, provenance and localized failures. | Proposed implementation |
| RN-015 | Woland / Immune System | Never conceal an unresolved obligation behind a successful computation. | Acceptance criterion |
| RN-016 | Operads / Aleph | Composition must preserve shared witness bindings. Ordinary endpoint relational composition can erase equality between repeated occurrences of a variable. | Proved |
| RN-017 | Operads / LGGR | \(W(A\star B)=W(A)\bowtie W(B)\). Support-indexed witness relations compose through natural join. | Established mathematics |
| RN-018 | LGGR | Global incompatibility does not require positive cycle rank. A four-vertex tree supplies a counterexample to closed-walk sufficiency. | Verified witness |
| RN-019 | LGGR / Aleph IR | Required witness memory can grow without bound across comparison networks. Investigate correspondence with CSP consistency hierarchies. | Qualified theorem; novelty unresolved |
| RN-020 | Symbol Game | Every prompt-response template should identify its actual operation, input, output, preserved distinctions, erased distinctions and verification demand. | Proposed audit |
| RN-021 | Prompt Civilization / PFP | Validity and novelty are independent evaluation dimensions. A verified result can be entirely established mathematics. | Evaluation requirement |
| RN-022 | Prompt Civilization / PFP | Distinguish imported, represented, independently reconstructed and independently verified mathematics. | Proposed evaluation ledger |
| RN-023 | Atlas / DAG | A theorem-dependency graph is not necessarily an adequate representation of the research that produced it. Failed arguments, counterexamples and scope restrictions may be essential future receipts. | Operational observation |
| RN-024 | Atlas / DAG | A paper should be dissolvable into the DAG only relative to explicit reconstruction demands. Preserve the original until those demands are verified. | Proposed preservation rule |
| RN-025 | Two Ships / TFQM | Proper-time records and restricted spin-transport records induce incomparable equivalence relations on physical histories. Neither determines the other. | Verified abstract witness; established physics |
| RN-026 | Two Ships / TFQM | \(e^{iP}=e^{-imc^2\Delta T/\hbar}\Xi(W_1,W_2)\), conditional on the specified semiclassical propagator factorization. | Conditional result |
| RN-027 | Two Ships / Aleph IR | The projection \(Q_8\to Q_8/\{\pm1\}\) preserves ordinary rotation information but can erase a distinction required by coherent interference. | Verified mathematical witness |
| RN-028 | Two Ships / Aleph IR | Quaternion comparison requires 3, 5 or 8 joint classes depending on future controls, while each independent participant requires 8 messages against unrestricted partner histories. | Lean and Python verification reported |
| RN-029 | Two Ships / Aleph IR | Determine sufficient retention without assuming a complete externally supplied description of all future comparison demands. | Open research problem |
| RN-030 | Omega Engine | Introduce new structure only when a concrete obstruction demonstrates the inadequacy of existing structure. | Governing design principle |

## Exact witnesses worth preserving

### RN-018 — Global obstruction on a tree

Central state set:

\[
X=\{1,2,3\}.
\]

Three singleton leaves impose central-state supports:

\[
D_1=\{1,2\},\qquad
D_2=\{2,3\},\qquad
D_3=\{3,1\}.
\]

Every pair intersects:

\[
D_i\cap D_j\ne\varnothing.
\]

But:

\[
D_1\cap D_2\cap D_3=\varnothing.
\]

Every ordinary closed walk based at a fixed leaf admits a returning witness, yet no global section exists.

Cycle rank is zero.

**Destination:** LGGR, Operads, Aleph comparison networks.

### RN-028 — Independent versus joint memory

Let \(A,B\in Q_8\), with comparison:

\[
C(A,B)=\operatorname{Re}(A^{-1}B).
\]

There are 64 joint input pairs but only three immediate comparison values.

Nevertheless, an independent exact encoder for either participant must distinguish all eight elements.

If \(q(A)=q(A')\) for \(A\ne A'\), choose \(B=A\). Then:

\[
C(A,A)=1,\qquad C(A',A)\ne1.
\]

The compressed messages cannot determine the correct comparison.

**Consequence:** joint compression does not establish independently composable compression.

**Destination:** Aleph IR, Woland, Two Ships.

### RN-029 — Open-world retention

For a fixed demand family \(D\), safe forgetting is characterized by:

\[
\ker q\subseteq\Theta_D.
\]

But future demands may not yet be available.

Determine operational conditions under which participants can discover sufficient retention requirements without possessing a complete description of the future semantic universe.

Unrestricted future recovery cannot generally be guaranteed under a fixed finite retention budget.

**Destination:** Aleph IR, Woland, Omega Engine.

**Status:** Open research target, not a discovery claim.

## Integration rules

1. Search for an existing mathematical owner before implementing a nugget.
2. Merge equivalent results rather than creating parallel definitions.
3. Preserve counterexamples alongside positive theorems.
4. Record exact Lean declarations when integration occurs.
5. Keep mathematical validity, implementation status and originality separate.
6. Mark integrated nuggets with their destination and commit reference.
7. Never discard an unresolved nugget merely because its original conversation has been archived.
# Research nuggets

## A CHSH score loses realizability information

| Sample | Correlators at scale 25 | Score at scale 25 | Checked evidence |
| --- | --- | ---: | --- |
| Broken TOE sample | `(20, 20, 20, -10)` | 70 | Excluded by the tilted inequality for `QuantumCHSH` in a `GramSpace`. The sum-of-squares bound would require `0 ≤ -15`. |
| Pythagorean sample | `(15, 20, 20, -15)` | 70 | The Bell-state matrix traces compute the four correlators and zero marginal biases. |

Both samples report (S = 14/5). `score_collision` shows that the
joint correlators cannot factor through that score. The positive witness
uses explicit matrices. The exclusion has the terms of
`GramRealizesScaled`; a reduction from general quantum observables to
those terms remains open in this development.
[Historical Lean module](../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/Historical/MinusOneToToe.lean)

## Three small tests for a proposed quotient

- **Extraction needs evidence.** A supplied section turns fiber constancy
  into a decoder. Failed factorization gives a double-negated collision under
  the stated decidability terms. For the enumerated report and demand maps in
  `Target1Factoring`, `markov_iff_extract` identifies the additional principle
  needed to extract a witness uniformly.
- **Maximal repairs can be incomparable.** The quotients from
  (\mathbb{Z}/6) to (\mathbb{Z}/2) and (\mathbb{Z}/3) each preserve the
  demand in `z6_maximal_quotients_incomparable`. Joining their kernel
  subgroups identifies the protected pair. Separately,
  `three_node_sym_bisim_nonconfluent` gives a finite counterexample to
  confluence for the specified symmetric bisimulation process.
- **Count the extra face.** `wedge_counts` enumerates 729 cochains, with
  243 passing the closure test and 81 passing the additional filling test.
  The example makes the surviving distinction measurable before and after
  the extra equation.

[Historical factoring, confluence, and cochain checks](../atlas/papers/000_anomalon_cosmos/ANA-666-ONE-AND-ALEPH/lean4/Historical/MinusOneToToe.lean)

## Reusing checked constructions

The Aleph IR campaign checked 117 reconstructions from 9,007 theorem
rows. Later shards supplied 83 successful reuses of a checked
construction. The four additive and multiplicative exchange proofs
share two construction rules with associativity and commutativity as
explicit terms. All four passed with empty axiom sets.

The next experiment is to find an eleventh construction among the 8,890
unresolved theorem rows from that campaign. A candidate earns retention
after reconstructing an original statement in clean Lean replay.
[Campaign receipt](../omega_engine_one_aleph_ir/receipts/convergence_v1.json)
