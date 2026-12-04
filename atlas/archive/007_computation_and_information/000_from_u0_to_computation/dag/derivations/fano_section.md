# Can a chosen completion tell us which completion occurred?

AuthorityEffect None

## Statement

Keep the pole bit \(a\) of the punctured Fano patch from DER-44983 and hide its four ports \(u,v,w,z\). Each of the six tests asks for three bits to be *not all equal*. With all three visible boundary bits equal to \(a\), the tests compare \(a\) with each of the six pairs of hidden ports. A completion passes exactly when at most one hidden port equals \(a\). This leaves five completions at each pole.

The source defines the exchange sign as negative when both \(u\) and \(v\) differ from \(a\). The table applies at either pole. It reconstructs the whole completion by recording which port, if any, equals the pole.

| Hidden port equal to the pole | None | \(u\) | \(v\) | \(w\) | \(z\) |
| --- | ---: | ---: | ---: | ---: | ---: |
| Exchange sign | −1 | +1 | +1 | −1 | −1 |

Choosing the “none” column is a section: it supplies a legal completion for either pole. The same recorded pole also admits the \(u\) column, with the opposite sign. Thus a replay that chooses the canonical completion can answer existence correctly and return the wrong sign for the original run. The unweighted sum of the five signs is \(-1\). Predicting that sum, predicting one hidden sign, and recovering all four hidden bits are three different tasks. [Source definitions](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean) · [Lean calculation](../../lean4/FanoSection.lean) · [Rust enumeration](../../code/src/fano_section.rs)

## Holds On (Terms)

The parties stipulate the six report triples, equality of the three visible bits, a named order of hidden ports, and this particular sign function. A global flip of all bits preserves the sign. That symmetry still permits opposite signs among completions of the same pole. Jeremy H. Carroll's *Projection Obstruction for Factorized States*, §§7.5–7.6, similarly fixes a retained record and asks what a requested readout can do over its allowed completions. The Fano calculation uses Boolean reports and integer signs. The paper's phase and dynamics calculations supply their own state spaces and observables. [Carroll’s manuscript](../../../../003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Computation applications](projection_obstruction.md)

## Discharges / Extends

Given the pole, a one-bit sign annotation suffices to recover the original sign, and having no annotation fails on the first two columns. For exact recovery of all hidden ports, a fixed-width binary annotation needs three bits: there are five attainable completions at either pole, two bits have only four spellings, and the five column indices fit in three bits. If predicting a scalar sign under worst-case absolute error, the two endpoints force error at least one and the predictor zero attains it. These are costs in extra fixed-width bits or in scalar prediction error. They use neither probability weights nor a running-time model.

The source changes the interface in its surviving-line result. Revealing \((a,u,v)\) gives a legal lift precisely for nonconstant triples. A legal triple has three lifts if \(u=v\), and one otherwise. Multiplying the counts for all three rotations gives exactly three for each legal triple and zero for each illegal triple. For a list of \(m\) rows, independent hidden ports for the rotated copies therefore multiply the number of accepted readouts by \(3^m\), with readouts counted as listed. [Formal statements, lines 104–171](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean#L104)

## Counterexamples / Excluded Scope

- A binary-affine cover of all legal readouts on an \(m\)-link loose chain needs at least \((3/2)^m\) sectors, because the legal set has \(2\cdot3^m\) listed readouts and one contained affine sector covers at most \(2\cdot2^m\). At every link one can write the same legal pair as a witness. The lower bound prices an explicit cover in this representation. The decision problem for this promised family still has an immediate positive answer. The fixed-target P versus NP equivalence elsewhere in the module assumes a polynomial reader, a polynomial writer and the supplied cost model. [Cover theorem](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean#L760) · [Fixed target](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean#L88)
- Equal support of ordinary and fermionic crossings does not determine their signed closure. In the weight-five convention the two closed totals are 1,250 and zero. Two consecutive crossings on the same carried pair do cancel in every external closure. With two disjoint crossings the four signed contributions can instead be individually nonzero. The unpinned sum of the two pinned fan terms can also have nonzero quadratic Pfaffian residual. General planar matching evaluation remains an external input. [Crossing source](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean#L269)
- The source comment above its chord-crossing predicate includes shared endpoints. The definition tests strict interlacing only. Chords \((1,3)\) and \((1,2)\) share an endpoint and satisfy neither disjunct. In the constructed fan each left endpoint \(1+i\) and each right endpoint \(2k+1-i\) is distinct for distinct indices, and the two ranges are disjoint. This preserves the intended fan example and identifies the precise limitation when reusing the predicate. [Definition and fan proof](../../../../../../fm/lean/Math/Computation/FanoRetractionAndMatchgates.lean#L349)

## Lean / Rust / Receipt Pointers

The 824-line source imports the witnessed-difference gadget, the polynomial-time cost model and the primitive difference quotient. Its archived kernel receipt names 39 declarations, including five private lemmas. The explicit section together with failed congruence has an empty axiom list. The conclusion about factorization on quotient classes uses Quot.sound. The local Lean replay imports the exact source module and checks the four statements about legality, sign counts, reconstruction and attainment of all five codes. Rust enumerates all 128 assignments on seven named vertices directly from the six triples, then compares two possible sections at both poles. [Archive](../../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_fano_retraction_and_matchgates_verification.json) · [Local source and check receipt](fano_section.json)
