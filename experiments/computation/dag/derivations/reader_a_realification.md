# What can real coordinates tell us about a phase?

## Statement

Reader A connects two different operations in the computation program. Encoding a complex number as a real matrix preserves both coordinates. Keeping only its real part discards information that a later rotation can make visible. This distinction gives a small exact instance of Jeremy H. Carroll’s question about prediction after projection. [Projection paper and computation examples](projection_obstruction.md) · [Reader A and its 39 historical sources](reader_source_evidence.json)

## Holds On (Terms)

Allow the Gaussian integers $i$ and $-i$, report the real part, and allow multiplication by $i$ as the next operation. For block encoding, supply a matrix index type, pairs of coefficients and coefficient negation. For claims about matrix multiplication supply the arithmetic as well. The TFQ-1027 atlas packet at revision `bf95a156dba2ba3562804493cdadbfbf789a7317` names the Lean core host and warns that the registered historical Rust check lacks a current execution receipt. The two local Lean statements and one Rust test for this example have their own record. AuthorityEffect None. [Source and replay record](recomposition.json)

## Discharges / Extends

| Input | Real part now | Real part after multiplication by $i$ |
| --- | ---: | ---: |
| $i$ | 0 | −1 |
| $-i$ | 0 | +1 |

Anyone given only the middle column must give the same prediction on both rows. If the report instead retains the pair $(a,b)$ for $a+bi$, the next real part is exactly $-b$. The same recovery works entry by entry for the block encoding of a matrix $A=P+iQ$ as $R(A)=\left(\begin{smallmatrix}P&-Q\\Q&P\end{smallmatrix}\right)$. Reading the upper-left and lower-left blocks recovers $P,Q$. The local Lean theorem establishes this left inverse for any index type and any coefficient type with negation. Its recovery proof uses no field or dimension theorem. [Lean](../../lean/ComputationReview/ReviewTerms.lean) · [Rust](../../rust/src/review_terms.rs)

**Correction to entry 37, lines 291–297.** Reader A accurately reports what the historical TFQ-1027 card says about $M_2(\mathbb Q(i))\to M_4(\mathbb Q)$. The cited declarations have a smaller domain. At the reader’s revision, `GCoord` is `Int × Int`, and `realify2x2` sends **one Gaussian integer** to a 2×2 integer matrix. The first theorem preserves Gaussian multiplication and sends conjugation to transpose. The second gives twice the real coordinate as the trace and checks symmetry on the real axis. The proposed rational matrix extension has $\mathbb Q$ as its scalar field. An implementation claiming the full result should exhibit multiplication over the specified matrix shape and its rational coefficient operations. [Historical module, declarations beginning at lines 194 and 215](../../../../lean4/WitnessedDifference/WdpBatch8.lean) · [Pinned bytes and dependencies](recomposition.json)

**Correction to the argument in entry 36, lines 283–289.** For the phase $u=(3+4i)/5$, the denominator matters. The equality $u^n=1$ would imply $(3+4i)^n=5^n$. For every positive $n$, the cited Lean theorem gives the numerator’s coordinate residues $(3,4)$ modulo five. Its imaginary coordinate is therefore nonzero, whereas $5^n$ has imaginary coordinate zero. This proves the claimed obstruction with the missing comparison made explicit. The proof concerns the supplied rational phase. A preparation that realizes it is a separate task. [Historical module, declarations beginning at lines 206 and 217](../../../../lean4/WitnessedDifference/WdpBatch4.lean)

## Counterexamples / Excluded Scope

The rest of Reader A separates receipt of a byte frame, binding it to a complete two-row report, and supplying equality links across incidences. The same local “distinct” report fits both shared and fresh occupants. Its fork-model entries concern particular formation and computation rules. Its phase, graph, recoupling and discrete Fisher examples each carry their own carriers and bounds. In particular, agreeing on 1,098 graphs on up to five sites establishes a census on those graphs. Reading this digest checks its claims and boundaries. The two signature comparisons above also check the original module and its historical receipt at the reader’s revision. [Reader A](../../../z_jhc/_encyclopedia_intake/reader_A.md) · [Original source mapping](reader_source_evidence.json)

## Unresolved Questions

Which future transformations can the program actually perform, and what does the observer receive after each one? In a quantum interpretation, identifying preparations that differ only by a common phase changes the task. The scalar example uses signed real coordinates as observable answers. A physical readout requires its own terms. [Quantum states and gates](cmp-023.md) · [Physical realization](cmp-026.md)
