# DER-9114: LGGR Volume I E10 defect moment reconstruction

For every finite list of supplied Boolean verdict triples, write E for its EGD count, D for its signed defect sum, N/P for NGD/PGD counts and Z for ZDR count. E10 retains both identities:

- E + D = 2P.
- E - D = 2N.

Hence P = (E + D)/2 and N = (E - D)/2. Two lists with equal E and D have equal N and P. With equal lengths they also have equal Z, since Z = length - E. All four source leaf statements and the complete root delegation are retained, including occurrence multiplicity and empty input. The signed sum is an integer; truncating a negative sum to a natural number would change the claim. In the paper's normalized notation, the count E here is sample size times the EGD rate when sample size is positive. Empty-list statements concern counts; no zero-denominator rate is introduced.

## Source preservation and current Omega correspondence

The source is pinned at LGGR commit `5a132051a6ca5f44eed0d3e72c964d524b04208f`; current remote Omega main is `0fe1da579f0bb67baf650fe6ee79447f995c61bc`. This slice is stacked on E9 PR #147 at `dbb3de44e10a7f222ae2a6e6297e0e21ad9e7da4`. The [custody record](der_9114/evidence/source_custody.json) binds the original leaf, both root editions, manuscript, ledger, current adapters and executable inputs. The published archive is unchanged.

The [active module](../../../lean4/WitnessedDifference/LggrIDefectMoments.lean) preserves all four original leaf proof terms and the complete root statement/delegation after LF normalization. Their names resolve to the constructive E7/E8 dependencies established in earlier slices. A second bridge explicitly reuses current Omega's `egd_add_sumDelta` and `egd_sub_sumDelta` through the exact E1/E2/E6 source maps. The source import context through E9 is retained. No E10 source proof term is replaced.

The nine active declarations comprise those five source declarations, the Omega bridge, exact half recovery, source bounds/parity and a guarded reconstruction theorem. Their [full types](der_9114/evidence/theorem_types.txt) and [source-bound receipt](der_9114/evidence/lean.json) record only `propext` and `Quot.sound`. The [historical replay](../../../lean4/DerivationSources/N09Information/Der9114/Evidence/LegacyProofAudit.lean) separately retains the original E7/E8 prerequisites and exact E10 leaf/root; its [log](der_9114/evidence/legacy_proof_audit.txt) records `Classical.choice` transitively on those five historical declarations. It is not part of the active registry.

## Executable recovery and admission

The [Rust kernel](../../../code/rust/math/information_theory/information/lggr_defect_moments.rs) exposes two-moment recovery of N/P separately from length-dependent recovery of the full partition. It rejects E greater than length, D outside [-E,E], and odd E+D or E-D before division. Signed values and checked arithmetic are retained. The Lean guard theorem states the nonnegative recovered counts, their sum E, their difference D and the guarded ZDR complement. The source admissibility theorem establishes these bounds and parity for every source list.

An independent enumeration of possible (N,P,Z) partitions checks all 822 integer packets for lengths zero through eight, E from zero through length plus one, and D from minus length minus two through length plus two. Tests also check machine extrema, empty inputs, positive/negative singletons, cancellation and duplicate occurrences. They explicitly distinguish equal E/D with differing lengths (ZDR can differ), equal E with opposite signs, and equal signed sum with different EGD counts.

Actual Lean execution checks all 37,449 ordered Boolean lists through length five against the unchanged [E6 table](der_9110/evidence/comparison.tsv). Rust freshly regenerates it and compares independent Boolean class counts with moment recovery before Lean recalculates the source and Omega counts, moments, halves, bounds, parity and occurrence flags. Grouping these lists yields 21 distinct (E,D) classes and 56 (length,E,D) classes; every matching class has the corresponding unique counts. These finite checks supplement the arbitrary-list uniqueness proofs. No duplicate megabyte fixture is added.

Fourteen corrupted tables test moment signs, class counts, parity, length/range bounds, ZDR, occurrence identity, coverage and ordering. Sixteen [Lean mutations](../../../code/rust/checks/checks_g09/tests/test_lggr_defect_moments.rs) test all four source statements, both root/bridge identities, both half formulas and the recovery guards. Every false variant is rejected; the original compiles. [Numerical execution](der_9114/evidence/numerical_execution.json), [raw log](der_9114/evidence/numerical_execution.txt), [validation](der_9114/evidence/validation.json) and [author review](der_9114/evidence/author_review.md) retain the performed checks and limits.

## Boundary

The graph admits the Lean host, supplied Boolean verdicts and finite-list carrier through OWE-01. Derivation parents are DER-162, DER-9105, DER-9106, DER-9110, DER-9111, DER-9112 and DER-9113. Numeric replay is bounded; the Lean identities quantify over arbitrary finite lists. Rust arithmetic is limited by its machine representations and returns explicit refusals. Neither theorem nor replay establishes empirical evaluator adequacy or a nonbinary generalization. Remote-main integration and complete publication migration remain separate. The PR stays unmerged and LGGR deletion is disabled.
