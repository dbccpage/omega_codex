# DER-9112: LGGR Volume I E8 signed defect balance

For every finite list of Boolean evaluation triples, the exact published claim is

`deltaSum = (PGD count : Int) - (NGD count : Int)`.

The empty list, repeated occurrences, negative totals and cancellation are included. Zero signed sum means the two defect counts balance; it does not require both counts to vanish. The full source leaf also supplies the pass-count gap identity and its equal-count iff corollaries.

## Source and proof correspondence

The read-only source pin is `5a132051a6ca5f44eed0d3e72c964d524b04208f`; current remote Omega main is `0fe1da579f0bb67baf650fe6ee79447f995c61bc`, and the E7 parent PR is pinned at `b2f00ca8bce665b0116305321fb3af04b53b2b38`. [Custody](der_9112/evidence/source_custody.json) binds the manuscript, claim ledger, exact LGGR root edition, older Omega root edition, source leaves, adapters and both shared fixtures. All remain preserved.

The [active module](../../../lean4/WitnessedDifference/LggrISignedBalance.lean) retains eight of the source leaf's ten proof terms and the complete E8 root statement/delegation after LF normalization. The original signed-balance and pass-gap inductions use `Classical.choice`. Their statements stay identical; only their active proof terms are replaced. The signed-balance adapter reuses current Omega `sumDelta_eq_pgd_minus_ngd` through E2's exact signed-sum transport and E1's NGD/PGD count transport. The pass-gap proof reuses the already checked E2 source theorem. A second adapter explicitly reuses Omega `sumDelta_zero_iff_balance`.

All ten original proofs remain in the [historical replay](../../../lean4/DerivationSources/N09Information/Der9112/Evidence/LegacyProofAudit.lean). Its [actual dependency audit](der_9112/evidence/legacy_proof_audit.txt) has five axiom-free declarations and five depending directly or transitively on `propext`, `Classical.choice`, `Quot.sound`. This replay is outside the active registry. Three retained corollary proof terms lose their transitive classical dependency when the two active inductions are replaced.

The active [source-bound receipt](der_9112/evidence/lean.json) covers thirteen declarations: five axiom-free and eight using only `propext` and `Quot.sound`. [Full types](der_9112/evidence/theorem_types.txt) include the arbitrary-list balance, signed pass gap and both zero/equal-count iff statements. Source Boolean definitions, integer casts and occurrence multiplicity are preserved.

## Independent Rust and paired execution

The [Rust kernel](../../../code/rust/math/information_theory/information/lggr_signed_balance.rs) counts NGD and PGD from Boolean verdict patterns. It separately calls E2's pointwise integer-defect summation, then compares the signed difference of class counts and the pass-count gap. It uses checked conversion and subtraction. Validation of supplied counts checks equations only; it does not identify the underlying traces or assert that arbitrary counts came from a list.

The real-Lean comparison freshly generates the existing [E6 fixture](der_9110/evidence/comparison.tsv) and [E2 fixture](der_9106/evidence/comparison.tsv). Both must match their preserved bytes. E8 independently recomputes every list and compares its Boolean class counts, local/global counts and signed sum with both tables. The [Lean oracle](../../../lean4/DerivationSources/N09Information/Der9112/Evidence/E8Oracle.lean) then checks common identity/order, complete coverage, source/Omega counts, signed equations, zero-balance iff and all per-occurrence defect values and flags.

All 37,449 ordered lists through length five agree, including empty input. Tests also check manual singletons, both signs, cancellation, duplicates, every split concatenation, reversal and doubling through length four. Fourteen corrupt paired tables are rejected: sign reversal, unsigned saturation, absolute cancellation, omitted defect classes, balanced false class counts, wrong occurrence flags, wrong pass gap, inconsistent cross-table sum, balanced false pass counts, pointwise sign, deduplication, missing coverage and changed identity/order. Thirteen [false Lean statements](../../../code/rust/checks/checks_g09/tests/test_lggr_signed_balance.rs) fail while the original compiles.

[Execution](der_9112/evidence/numerical_execution.json), [raw log](der_9112/evidence/numerical_execution.txt), [validation](der_9112/evidence/validation.json), [author review](der_9112/evidence/author_review.md) and [custody](der_9112/evidence/source_custody.json) retain the evidence. No duplicate comparison table is added. The bounded census does not replace the arbitrary-list theorem.

## Dependency and migration boundary

OWE-01 supplies the Lean/Boolean/list host. DER-162 supplies current Omega signed proofs; DER-9105 and DER-9106 supply the exact count/sum adapters. DER-9111 retains the original leaf import context and the E6 fixture lineage; the signed-balance calculation itself uses E1/E2. The Rust oracle relies on supplied verdicts, not an empirical claim about evaluator adequacy. Nonbinary evaluators, weighted kernels, complete publication migration and remote-main integration remain outside this slice. The separate PR stays unmerged; no LGGR deletion is eligible.
