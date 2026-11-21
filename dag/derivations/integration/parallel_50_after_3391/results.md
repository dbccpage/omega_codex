# Tree, cochain and quotient derivations

All 50 assigned obligations were open at `ef216de58`. They now have discharge edges. Seven reuse three existing quotient results. The other 43 use 37 new results, DER-16470 through DER-16506. Six native Lean receipts cover 99 declarations. The registered theorems use only dependencies drawn from `propext` and `Quot.sound`. Each receipt lists the exact dependencies of each declaration. [Dated assignment and source links](README.md) · [Source hashes and theorem mapping](proofs.tsv)

For OWE-3421, the archived inequality bounds the cost of adding two chosen residuals. The new proof computes the minimum over all integer potentials on the oriented three-cycle. Coboundaries preserve the circulation. Concentrating it on a least-weight edge attains the lower bound, including when that weight is zero. The triangle inequality for absolute circulation gives subadditivity of the quotient cost. [Cycle gauge receipt](CycleGaugeBounds.json)

For OWE-3425 and OWE-3426 the native calculation uses exact rational arithmetic on all nine entries of the archived projection. Its first two columns agree, and their basis vectors have distinct first coordinates. [Flat projection receipt](FlatProjection.json)

| Target | Result | Statement on the checked terms | Receipt |
| --- | --- | --- | --- |
| OWE-3392 | DER-16470 | A concrete hint step preserves source identity, field values and observations, and changes the graph by exactly the declared hint insertion. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3393 | DER-16471 | Splicing with the identity at either unit slot recovers the original permutation after transporting the arity. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3394 | DER-16472 | Two ordered, distinct input occurrences in the same planar tree or forest admit the common branching fork described by the occurrence decomposition. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3395 | DER-16473 | Reindexing the external inputs satisfies the identity, composition and inverse laws. The underlying tree is preserved and the external colours follow the permutation. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3396 | DER-16474 | Flattening and unflattening the replacement coordinates are mutual inverses on the finite input positions of cardinality n + m - 1. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3397 | DER-16475 | Given compatible input and output colours, explicit graft preserves well-typedness and has the specified external boundary and output colour. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3398 | DER-16476 | Splice respects the identity and composition of permutations and the separate outer and inner reindexings. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3399 | DER-16477 | Every seed enters the generated substitution ideal. Any substitution ideal containing all seeds contains every generated failure, by induction on generation. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3400 | DER-16478 | The concrete generated occurrence ideal contains a failure and excludes the identity. Generated failures persist and substituting a failed child preserves its rejection. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3401 | DER-16479 | In the concrete occurrence system a final-output failure predicate can cease to hold under postcomposition, violating the required closure. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3402 | DER-16480 | The ideal Rees relation is reflexive, symmetric and transitive. Substitution of related outer and inner operations produces related composites. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3405 | DER-16481 | Planar context composition is associative, has left and right hole identities, and respects filling. The nested index is the sum of the two indices. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3406 | DER-16482 | Filling a context inserts the tree inputs between its prefix and suffix. Matching the input colour to the output of a well-typed replacement preserves well-typedness and gives the stated substitution profile. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3407 | DER-16483 | For two distinct holes represented by a common fork, filling them in either order gives the same tree. The earlier hole precedes the later one, whose position shifts by the inserted arity minus one. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3408 | DER-16484 | The checked, boundary-preserving branch from a to b and c terminates. Both targets are normal, the peak admits no join, and both local confluence and confluence fail. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3409 | DER-16485 | Confluence makes two reachable normal forms from a common source equal. For admitted steps a decreasing natural rank and local joins suffice, and the normal form retains the protected boundary. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3410 | DER-16486 | Contexts with the same skeleton and numerical input index coincide. Tree selection recovers the unique context at a supplied in-range occurrence. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3411 | DER-16487 | A successful tree selection returns a context with the original skeleton and specified index. Every in-range position is selected and selection is absent exactly at out-of-range indices. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3412 | DER-16488 | Composition fills the context selected numerically from the outer typed tree. Bound-label rejection is the rejected predicate of a substitution ideal on this system. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3413 | DER-16489 | For a compatible typed slot, projection of the composite equals quotient substitution of the projected outer and inner trees. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3414 | DER-16490 | Profile reindexings have associative composition, identities and inverses. Their action on typed external trees respects these operations and preserves and reflects occurrence rejection. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3415 | DER-16491 | A graft is rejected exactly when its outer or inner tree is rejected. Typed composition has the same closure, and failure at any indexed gate of the 22-gate family sends the tree to the quotient bottom. | [TreeSubstitutionLaws](TreeSubstitutionLaws.json) |
| OWE-3416 | DER-16492 | On the finite prefix of n states, the LGGR Boolean check supplies related in-range indices with equal local colours and distinct verdicts. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3417 | DER-16493 | Zero squared L2 energy of the coboundary difference forces equality of two root-fixed integer potentials. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3418 | DER-16493 | For any natural exponent p ≥ 1, zero Lp power energy of the coboundary difference forces equality of the two root-fixed potentials. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3419 | DER-16494 | A potential with zero root value and zero differences on the first two oriented edges is zero at all three vertices. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3420 | DER-16495 | For a potential zero at the root, a common lower bound on the first two edge weights times the absolute first or second vertex value is bounded by one or two times the weighted L1 coboundary norm, respectively. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3421 | DER-16496 | For nonnegative integer weights the minimum residual cost over integer potentials equals the least edge weight times the absolute oriented circulation. A gauge-fixed potential attains it, coboundary shifts preserve it, and it is subadditive under cochain addition. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3425 | DER-16497 | The first two basis vectors differ by one in their first coordinate. The rational idempotent maps them to the same vector. | [FlatProjection](FlatProjection.json) |
| OWE-3426 | DER-16497 | All nine entries of the squared rational averaging matrix equal the corresponding entries of the matrix. | [FlatProjection](FlatProjection.json) |
| OWE-3442 | DER-16494 | In the second cochain edition, zero coboundary and the zero-root gauge again give the zero potential. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3443 | DER-16493 | The second edition has the same gauge-fixed L2 uniqueness statement as OWE-3417. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3444 | DER-16493 | The second edition has the same gauge-fixed Lp uniqueness statement for p ≥ 1 as OWE-3418. | [CycleGaugeBounds](CycleGaugeBounds.json) |
| OWE-3445 | DER-16498 | The graph-only cycle and the cycle with the declared two-cell have identical degree-one residual costs and minimum one. Their degree-two readings are absent and one, respectively. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3446 | DER-16499 | Two concrete degree-two residuals have the same squared aggregate and distinct signed values. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3447 | DER-16500 | For every finite list of the source steps, erasing the operator names preserves its Boolean path acceptance. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3448 | DER-16501 | Two signed residual triples both have readout one. Translating them produces readouts two and zero. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3449 | DER-16501 | The word consisting of the single translation distinguishes this equal-readout pair under the source continuation relation. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3450 | DER-16502 | For the specified coboundary test, a truthful delta guard turns a passing delta bit into a coboundary witness. A non-coboundary therefore cannot pass all seven guards. | [FiniteReadoutLaws](FiniteReadoutLaws.json) |
| OWE-3451 | DER-16503 | If every S-related output pair is T-related, delta congruence modulo S implies delta congruence modulo T. | [SetoidTransfers](SetoidTransfers.json) |
| OWE-3452 | DER-16400 | The difference map descends from two residual classes to the output quotient exactly when it respects the output setoid. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3453 | DER-16504 | If the output relation S implies T, existence of a delta factor into the S quotient implies existence of a factor into the T quotient. | [SetoidTransfers](SetoidTransfers.json) |
| OWE-3454 | DER-16401 | A reading descends from residual classes to its output quotient exactly when it respects the output setoid. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3455 | DER-16401 | A pair of readings descends to the quotient by the product setoid exactly when each reading respects its own output setoid. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3456 | DER-16402 | A pair of readings factors through the residual quotient exactly when each reading factors through it. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3457 | DER-16505 | If the local reading is congruent modulo S and the second reading fails congruence modulo T, the first factors and the pair has no factor modulo the product setoid. | [SetoidTransfers](SetoidTransfers.json) |
| OWE-3458 | DER-16401 | A locally congruent reading descends to its quotient. A pair of residual-equivalent inputs whose second readings differ modulo their setoid prevents the joint descent. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3459 | DER-16506 | For every binary natural-number evaluator with Boolean outputs, no row agrees at all inputs with the negated diagonal. Substitution of the row index yields the disagreement. | [BooleanDiagonal](BooleanDiagonal.json) |
| OWE-3460 | DER-16400 | The legacy edition gives the same criterion for the difference map to descend from two residual classes as OWE-3452. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |
| OWE-3461 | DER-16401 | The legacy edition gives the same criterion for a reading to descend from residual classes as OWE-3454. | [QuotientFactors](../shortlist_44/evidence/QuotientFactors.json) |

## Replay

From the repository root with the pinned toolchain, run

```sh
for module in TreeSubstitutionLaws CycleGaugeBounds FiniteReadoutLaws SetoidTransfers FlatProjection BooleanDiagonal QuotientFactors; do
  cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module "Reasoning.$module" --verify-receipt || exit 1
done
cargo run --locked --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin validate_derivation_dag
```
