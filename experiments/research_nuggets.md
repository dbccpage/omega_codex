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
