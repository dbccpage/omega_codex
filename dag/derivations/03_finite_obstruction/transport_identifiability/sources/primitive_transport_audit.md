# Primitive assumptions: path discrepancy, transport, and readout

**Result.** The records force the integer discrepancy `3 - 2 = 1`. With shared endpoints and a well-defined edge-label map they also obstruct an endpoint potential. Within the supplied representation class they force the relative transport to be `F(1)`. They do not select `F(1)`, an overlap, a numerical phase, or an interference signal. The nonuniqueness is exact and persists after quotienting by orthogonal changes of frame.

Everything below is derived from the stated premises and explicitly identified additions. No repositories, external results, continuum limit, or physical unification claim are used. “Phase” below means an algebraic rotation datum, not a presupposed real-valued angle.

## 1. The four objects must remain distinct

**Records.** Let the paths carry the integer lists `p=(1,1)` and `q=(1,2)`. Their sums are `s(p)=2`, `s(q)=3`, and the ordered discrepancy is `delta=s(q)-s(p)=1`. No vector space, transport, norm, or detector is needed for this arithmetic.

**Potential question.** A potential is a function `phi:V -> Z` satisfying `w(e)=phi(target(e))-phi(source(e))` for every edge. To formulate this, edge identities must support a single label map `w:E -> Z`; two event-dependent records on one edge are not automatically one cochain. To infer an obstruction from the two totals, the paths must have the same boundary, in particular the same source and target. Neither endpoint identification nor the potential equation follows merely from the two integer lists.

For an explicit witness, take the directed diamond with edges

| Edge | Increment |
|---|---:|
| s -> u | 1 |
| u -> t | 1 |
| s -> v | 1 |
| v -> t | 2 |

The potential equations imply both `phi(t)-phi(s)=2` and `phi(t)-phi(s)=3`, a contradiction. The same proof works for rational potentials. If free integer chain groups are admitted, let `z=q-p`. Then `boundary(z)=0` but the evaluation `w(z)=1`, so `w` is not in the image of the potential-difference map `d:Z^V -> Z^E`. Thus `[w] != 0` in `coker(d)`. The evaluation is a chain/cochain pairing, not a physical inner product. Negative chain coefficients do not require reverse-directed edges or physically reversible motion.

Countermodel without shared endpoints: use a directed tree with branches `s -> u -> t1` and `s -> v -> t2`, assign potentials `(0,1,2,1,3)` on `(s,u,t1,v,t2)`. The same records are exact potential differences. Consequently a total difference by itself is not a potential obstruction.

**Transport.** The candidate admits the carrier `Q^2`, its standard bilinear inner product, determinant-one orthogonal linear maps, and a map from the additive integer group into their multiplicative group. Treating the transport on a path as `F(sum of increments)` is a supplied factorization rule. It identifies equally labelled increments and discards any path information not retained by the sum. The graph does not derive this rule. Without it, different edges with the same increment can have different transports.

**Observation.** A matrix and the formal vector `e0=(1,0)` are mathematical data. An observed scalar requires a preparation procedure associated with that vector, a comparator or detector associated with a stated functional, and calibration associating the device's output with the scalar. An intensity signal requires a further readout rule. None of these observational identifications is a theorem about a graph.

The graph is finite. The admitted sets `Z`, `Q`, and `Q^2` are infinite; dimension two is not cardinality two. The constructions have finite descriptions and every check uses finitely many exact rational operations. No claim is made that an infinite scalar carrier follows from a finite distinction.

## 2. Exact theorem: the generator remains completely free

Write

`R(a,b) = [[a,-b],[b,a]],   a,b in Q,   a*a+b*b=1`.

**Theorem (generator freedom and calibrated determination).**

1. Every supplied `F` is uniquely determined by `A=F(1)` and satisfies `F(n)=A^n` for every integer `n`.
2. Conversely, every `A` in `SO(2,Q)` gives such a map by `F_A(n)=A^n`.
3. For all integers `r,s`, `F(r)^T F(s)=F(s-r)`. In particular `F(2)^T F(3)=A`.
4. Every `A` in `SO(2,Q)` has a unique form `R(a,b)`. Thus the possible relative transports in this problem are exactly all of `SO(2,Q)`, and the possible reference overlaps are exactly
   `{a in Q : there exists b in Q with a*a+b*b=1}`.
5. A calibrated pair of component values `(a,b)` for `A e0` determines a unique member of this supplied representation class if `a*a+b*b=1`; otherwise there is no such member.

**Proof.** Induction using the addition law gives the nonnegative powers of `A`. The addition law at `n+(-n)=0` gives inverses, hence the negative powers. Conversely, integer powers of any group element satisfy all the stated laws; orthogonality makes the inverse equal to the transpose. Therefore

`F(r)^T F(s) = F(-r)F(s) = F(-r+s) = F(s-r)`.

For classification, write `A=[[x,y],[z,t]]`. The inverse formula for a determinant-one matrix gives `A^{-1}=[[t,-y],[-z,x]]`; orthogonality makes this equal to `A^T`. Thus `t=x`, `y=-z`, and `x*x+z*z=1`. Set `a=x`, `b=z`. The first column determines the entire proper orthogonal 2-by-2 matrix. This proves all five assertions.

The zero and reverse axioms are redundant once the addition law and the group-valued codomain are fixed: `F(0)=F(0)^2` gives `F(0)=I` by cancellation, and the inverse identity follows. Removing only an explicitly written reverse axiom therefore does not remove algebraic reversibility. No physical inverse operation is established by this algebra.

Rationality restricts possible exact overlaps: they are not all rationals in `[-1,1]`. For example `a=1/2` would require a rational `b` with `b*b=3/4`; writing `b` in lowest terms gives the usual prime-divisibility contradiction. The chosen `a=3/5` is admissible. One finite-description family of admissible pairs is

`a=(1-t*t)/(1+t*t), b=2*t/(1+t*t), t in Q`,

with the remaining point `(-1,0)` added separately. This parametrization is not a selection principle.

## 3. Inequivalent realizations on exactly the same diamond

Use `F(n)=A^n` in every row. All path labels, endpoints, and the potential obstruction are unchanged.

| Generator A | Relative overlap a | Second component b | Conditional quadratic sum readout 2+2a |
|---|---:|---:|---:|
| I = R(1,0) | 1 | 0 | 4 |
| -I = R(-1,0) | -1 | 0 | 0 |
| R(3/5,4/5) | 3/5 | 4/5 | 16/5 |
| R(3/5,-4/5) | 3/5 | -4/5 | 16/5 |
| R(5/13,12/13) | 5/13 | 12/13 | 36/13 |

The last column is conditional on the additional recombination/readout rule in section 7; it is not an observed consequence of the records.

**Equivalence convention.** Fix the recorded integer labels and their sign. A change of frame `Q` acts by `A -> Q A Q^T` and sends every reference/preparation vector `v` to `Qv`. If a marked reference must remain at the coordinate vector `e0`, restrict to changes fixing `e0`. Do not silently include the source-group automorphism `n -> -n`: it reverses the meaning of the recorded positive increment.

Under `SO(2,Q)` frame changes, all rotations commute, so conjugation leaves `A` unchanged. Distinct `(a,b)` are inequivalent. This follows directly by multiplying two matrices `R(a,b)` and `R(c,d)` and using commutativity of rational multiplication.

Under `O(2,Q)` frame changes, the only new identification is `(a,b) ~ (a,-b)`. Indeed let `S=diag(1,-1)`. Then `S R(a,b) S=R(a,-b)`. Every orthogonal matrix has determinant `+1` or `-1`; a determinant-minus-one matrix is a proper rotation times `S`. This proves that these are all the identifications. The same reflection fixes `e0`.

Generators with different `a` remain inequivalent even when reflections are allowed: their traces `2a` differ. Thus `R(3/5,4/5)` and `R(5/13,12/13)` are exact nontrivial countermodels, not just a comparison of a trivial and a nontrivial representation.

## 4. The earliest comparison that constrains F

There are two different missing comparisons.

* For the potential claim: a finite receipt identifying the two path boundaries, together with consistent edge identities, makes the telescoping contradiction available.
* For the representation: at least one calibrated observation sensitive to the unknown generator is needed. The smallest useful outcome can be a single equality/difference bit: compare `F(1)e0` with `e0`, or compare `F(2)e0` with `F(3)e0`. In this supplied `SO(2,Q)` model, equality implies `A e0=e0`, hence `A=I`; observed difference excludes `I`. No numerical component is needed to obtain that first constraint. An exact equality comparator is itself an operational addition.

A numerical generator comparison can use a recorded `+1` operation against the `0` reference, or compare the original total-2 and total-3 path transports in a common calibrated carrier. A signed reference component `y0=e0^T F(1)e0` then constrains `a=y0`.

In the path comparison, let `u=F(2)e0`, `v=F(3)e0`. A comparator calibrated to return `u^T v` returns `e0^T F(1)e0`. This need not physically implement the inverse transport: a calibrated pairing of the two outputs suffices. The existence and behavior of that comparator are additions.

This is a one-scalar comparison, not necessarily a complete identification. At `a=1` or `a=-1` it happens to identify the generator; at `a=3/5` it leaves two branches in an oriented frame. A full calibrated vector-output comparison against an ordered orthonormal reference pair identifies both components at once.

A zero-discrepancy comparison returns `I` throughout the candidate family and does not distinguish its generators. An output-norm measurement always returns `1` and likewise does not distinguish them. A conflicting result in either case can reject the whole supplied model. A non-generator comparison can alias generators: `I^2=(-I)^2`. Additional path increments without any transport-sensitive observation leave every candidate `F_A` admissible.

Declaring `F(1)=R(3/5,4/5)`, choosing a special rational-circle parameter, declaring the discrepancy to be a particular angle, or defining a detector to print the desired number are model assumptions. They are not independently recorded comparisons. A valid bridge must identify the preparation, the recorded operation, the measured component, and its calibration independently enough for the proposed law to fail a test.

## 5. What observing 3/5 leaves, and what a second component means

Suppose the calibrated equality `e0^T F(1)e0=3/5` is accepted as exact. Then

`b*b = 1-9/25 = 16/25`,

and `(b-4/5)(b+4/5)=0`. Since `Q` is a field, exactly two coordinate matrices remain:

`A_plus = R(3/5,4/5)`, `A_minus = R(3/5,-4/5)=A_plus^{-1}`.

Each determines its entire integer representation. There are no additional unconstrained generators inside this fixed two-dimensional proper-orthogonal model.

The same reference channel never resolves the sign, even if observed at every integer:

`e0^T A_plus^n e0 = e0^T A_minus^n e0`,

because `A_minus^n=(A_plus^n)^T` and the two expressions are scalar transposes. More records from this channel cannot solve a limitation of the readout.

**Orientation-preserving changes only.** If an orientation is part of the admitted comparison structure, the two rotations are different equivalence classes. A second *signed*, calibrated component against an identified perpendicular unit reference `e1` gives `y1=e1^T A e0=b`. A reading `+4/5` selects `A_plus`, and a reading `-4/5` selects `A_minus`, relative to that reference. If the detector only reports `b*b`, both remain possible.

**Reflections permitted, only e0 marked.** The two matrices represent the same equivalence class of `(A,e0)` under `S`. The first reading already fixes that class. An additional claim of absolute handedness is not missing observable information in this model.

**A second reference is physically calibrated.** Now the object includes `(A,e0,e1)` and the scalar `y1=e1^T A e0`. Under a passive reflection all three transform:

`(A,e0,e1) -> (S A S^T, S e0, S e1)`.

The value `y1` is unchanged. In particular `(A_plus,e0,e1)` and `(A_minus,e0,-e1)` are coordinate descriptions of the same calibrated data. But `(A_plus,e0,e1)` and `(A_minus,e0,e1)` have opposite signed readings; the latter comparison holds the detector fixed and is not a simultaneous coordinate change. Equivalence must carry every admitted reference, not only the matrix.

Thus the second component determines direction *relative to an identified reference*. It does not supply an absolute orientation. If `e1` is only an uncalibrated coordinate choice, choosing its sign supplies no additional empirical information.

The exact equalities here idealize the observation record. A finite-precision interval would ordinarily leave a set of rational candidates, not exactly two matrices. This distinction does not alter the algebraic nonidentifiability theorem.

## 6. Dependency ledger

Each row is `premise -> permitted construction -> theorem -> countermodel if weakened`. “Not needed” and “redundant” are substantive entries: an assumption should not be counted as primitive merely because it appears in notation.

| Premise or admission | Permitted construction | Theorem or conclusion | Countermodel or effect of weakening |
|---|---|---|---|
| Integer labels and integer addition | Path sums and ordered subtraction | `3-2=1` | Arbitrary marks without arithmetic do not define these sums. No carrier metric or dimension is needed. |
| One edge-label map, common path boundary, potential equation in Z or Q | Telescoping; optionally `d` and `coker(d)` | No endpoint potential for the diamond | Distinct endpoints admit the explicit tree potential `(0,1,2,1,3)`. Inconsistent event indexing may not define a cochain at all. |
| Supplied carrier `Q^2` and linear action | Vectors, matrices, vector sums | Candidate transport states can be constructed | A graph or pair of bare distinctions supplies none of these. For example a set-valued permutation action is another possible carrier choice. |
| Transport is represented by `T(path)=F(sum)` | Factor through recorded totals | Representation predictions concern the given paths | Assign different matrices to different edges carrying increment `1`; no common `F(1)` need describe them. |
| Group-valued addition law | Integer powers of one generator | `F(n)=A^n`, and inverse-relative transport is `F(s-r)` | The function equal to `R(3/5,4/5)` at `3`, its transpose at `-3`, and `I` elsewhere obeys zero/reverse/orthogonality but has `F(2)^T F(3) != F(1)`. |
| Reversibility | Inverse-relative comparison | Cancellation of common transport | In the supplied group-valued integer model it follows already; deleting only the reverse axiom has no countermodel. A one-sided semigroup transport using the idempotent `diag(1,0)` lacks an inverse. Physical reversal needs a separate operational bridge. |
| Standard inner product and orthogonality | Transpose as inverse; preserved norm; overlap | `u^T v=e0^T F(s-r)e0` and unit transported norms | With `A=diag(2,1/2)`, true inverse comparison is `A`, but `(A^2)^T A^3=A^5`. This countermodel weakens orthogonality AND the explicit transpose-reversal rule; keeping that rule plus composition would restore orthogonality. |
| Dimension exactly two | Recover remaining column using proper orthogonality | Full first column determines A | In dimension three, `A=diag(R(3/5,4/5),1)` and `B=A diag(1,-1,-1)` are distinct members of `SO(3,Q)` with the same full first column. |
| Determinant `+1` for transport | Choose the proper completion of the first column | `(a,b)` determines `R(a,b)` | In `O(2,Q)`, `[[a,-b],[b,a]]` and `[[a,b],[b,-a]]` have the same first column but determinants `+1` and `-1`. |
| Rational field arithmetic | Exact powers, factorization, rational test receipts | `b=+4/5` or `b=-4/5` at `a=3/5` | Rationality is sufficient, not necessary: the same algebra holds over other ordered fields containing Q. Arbitrary labels lack the operations; rounded arithmetic does not certify exact equality. Some rational scalar observations have no rational-circle completion. |
| Calibrated preparation, units, functional, and association with the recorded operation | Interpret an observed scalar as `e0^T A e0` | The reading constrains a | Unknown gain permits `A=I, gain=3/5` and `A=R(3/5,4/5), gain=1` to give the same reading. |
| Specified equivalence and all marked references carried together | Quotient representations by admissible frame changes | Proper frames preserve b; improper frames can reverse coordinate b | Ignoring an admitted `e1` falsely identifies opposite readings. Conversely, requiring absolute handedness when only e0 is marked invents information absent from the model. |
| Second independent signed calibrated component | Recover b relative to the second reference | Unique F in the calibrated frame | Only the first component at any integer power, or only the square of the second component, leaves the two signs indistinguishable. |
| Coherent vector-addition rule and specified quadratic detector | `I=||u+v||^2` | `I=2+2a` | The equally explicit separate-channel rule `I=||u||^2+||v||^2=2` has the same individual transports and no cross term. |

The abstract relative-group identity needs no inner product, dimension, or rational arithmetic. Those enter when the group element is instantiated as this particular matrix and interrogated by this particular readout. A scalar overlap can alternatively be specified by a bilinear pairing; interpreting it as an inner product and normalized overlap adds structure.

## 7. Relative phase is not yet physical interference

Let `u=F(2)e0`, `v=F(3)e0`. The supplied vector representation permits the mathematical identities

`<u,v>=a`, `||u||^2=||v||^2=1`, `||u+v||^2=2+2a`.

The last equality follows by expanding the bilinear form. To use it as an interference prediction, additionally supply an operational rule that the prepared outputs combine as the vector sum with stated relative weights, and that the calibrated detector reports that quadratic norm (with specified gain/normalization). Calling this rule “coherent recombination” does not derive it. Addition in `Q^2` alone does not say that a physical apparatus adds amplitudes this way.

With `a=3/5`, that rule predicts `16/5` for the unnormalized sum readout. A separate-channel sum of squared norms predicts `2`. A detector of only the norm of either transported vector reports `1`. All three are compatible with the same supplied `F` until the readout and recombination are fixed. Neither a Born rule nor a probability interpretation has been derived.

## 8. A finite falsification experiment

**Test of “the discrepancy alone fixes the result.”** Use the same diamond records and the same calibrated preparation/comparator for two transport modules. Supply module A with generator `R(3/5,4/5)` and module B with generator `R(5/13,12/13)`. Both have discrepancy `1` and the same potential obstruction. The model predicts reference overlaps `3/5` and `5/13`. If corresponding calibrated device measurements differ, a universal rule `overlap=h(discrepancy)` independent of transport-module information is falsified. In exact Rust arithmetic these are already finite mathematical countermodels to derivability from the original premises. They are not a report of a completed physical experiment.

The assertion “a phase is determined” must specify what outcome/equivalence is meant to be empirically falsifiable. Once it names a proposed value at discrepancy `1`, the table supplies a contrary admissible realization. Merely renaming the unknown `F(1)` as “the phase of one tick” is not a prediction.

**Held-out test of the supplied bridge.** Calibrate the two signed components of one unit operation as `(3/5,4/5)`. Under the representation law, independently recorded total-2 and total-3 operations must have first columns

`F(2)e0=(-7/25,24/25)`,

`F(3)e0=(-117/125,44/125)`.

Compare a directly recorded increment-2 operation with two successive calibrated increment-1 operations. Under the claimed factorization/composition/readout rules they must agree with the first prediction. The reverse operation, if operationally implemented, must give `(3/5,-4/5)`. Under the separately supplied quadratic-sum readout, a relative-discrepancy-2 comparison predicts `2+2*(-7/25)=36/25`.

An exact mismatching component falsifies the conjunction of the proposed representation, label-to-operation association, preparation, calibration, and readout for that trial. It does not by itself identify which part failed, and it does not change the integer discrepancy. In a physical implementation, use stated uncertainty bounds rather than demand exact rational equality from noisy measurements. Passing finitely many comparisons establishes those instances, not the universal addition law for all integers.

**First forced step located.** Records force arithmetic. Matched boundaries plus a potential equation force a potential obstruction. The supplied group representation forces the identity “relative transport equals the generator.” A calibrated observation first constrains the generator's value. No earlier step selects a phase or an interference signal.

## 9. Machine-oriented deliverables and validation limits

`TransportStatements.lean` contains typed Lean/Mathlib statements and short proof scripts for the relative-transport identity, the diamond contradiction, and the two calibration branches. Proposition declarations whose names end in `Statement` are specifications, not proved theorems. No `sorry` or added axiom is used. Lean and Mathlib were unavailable here, so the file is **not kernel checked**.

`transport_audit.rs` supplies 12 standalone exact tests using reduced rational `i128` arithmetic, explicit matrices, checked arithmetic, and no external crates or floating point. It includes every displayed numerical countermodel and the held-out predictions. Its intended command is:

```sh
rustc --edition=2021 --test transport_audit.rs -o transport_audit_tests
./transport_audit_tests
```

A Rust compiler was unavailable in this environment; therefore the Rust source is **not reported as compiled or executed**. A separate exact `BigInt` rational evaluation checked 1,005 finite assertions, including the representation instances, conjugacies, ambiguity, weakened-assumption countermodels, and square/cube predictions. Its output is `verification.json`. That evaluation is a numerical receipt, not a substitute for either compilation or the general proofs above.
