**The first forced transport statement is**
\[
F(2)^TF(3)=F(1).
\]
**Its value is not forced.** Every element of \(SO(2,\mathbb Q)\) can occur as \(F(1)\) with the same path records.

1. **The records and the potential obstruction are different claims.**

The recorded lists give
\[
s(p)=2,\qquad s(q)=3,\qquad s(q)-s(p)=1.
\]

To infer a potential obstruction, additionally require:

- consistent edge-indexed increments \(w:E\to\mathbb Z\);
- the same source and target for both paths;
- the reconstruction equation \(w(e)=\phi(t(e))-\phi(s(e))\).

Then telescoping would give
\[
2=\phi(t)-\phi(s)=3,
\]
so no such potential exists.

An exact witness is the directed diamond with paths \(s\to u\to t\) and \(s\to v\to t\), carrying the stated increments. Admitting integer chains, \(z=q-p\) satisfies
\[
\partial z=0,\qquad w(z)=1,
\]
hence \(w\notin\operatorname{im}d\).

Without shared endpoints, the same increment lists admit potentials \(0,1,2\) along one branch and \(0,1,3\) along the other. **The lists alone therefore establish no potential obstruction.**

2. **A small exact theorem identifies the remaining freedom.**

Put
\[
R(a,b)=
\begin{pmatrix}a&-b\\ b&a\end{pmatrix}.
\]

**Generator theorem.** The supplied representations correspond bijectively to
\[
(a,b)\in\mathbb Q^2,\qquad a^2+b^2=1,
\]
through
\[
F(n)=R(a,b)^n.
\]
For every pair of integers \(r,s\),
\[
F(r)^TF(s)=F(s-r).
\]

**Proof.** Composition determines the nonnegative powers of \(A=F(1)\); inverses determine the negative powers. Conversely, integer powers of any \(A\in SO(2,\mathbb Q)\) satisfy all supplied laws. Finally, equating the transpose and determinant-one inverse of a \(2\times2\) matrix gives the unique form \(R(a,b)\). ∎

Consequently,
\[
e_0^TF(2)^TF(3)e_0=a.
\]

These are exact realizations on the identical labelled diamond:

| Generator \(F(1)\) | Relative overlap |
|---|---:|
| \(I=R(1,0)\) | \(1\) |
| \(-I=R(-1,0)\) | \(-1\) |
| \(R(3/5,4/5)\) | \(3/5\) |
| \(R(5/13,12/13)\) | \(5/13\) |

The possible overlaps are exactly
\[
\{a\in\mathbb Q:\exists b\in\mathbb Q,\ a^2+b^2=1\}.
\]

**Equivalence:** keep the recorded integer labels fixed and conjugate by an allowed orthogonal frame change, carrying all marked references along:
\[
(A,e_0,\ldots)\mapsto(QAQ^T,Qe_0,\ldots).
\]

For proper frame changes, rotations commute, so distinct \((a,b)\) remain inequivalent. Permitting reflections identifies \((a,b)\) with \((a,-b)\). Different \(a\)'s remain inequivalent under either convention because their traces \(2a\) differ.

No real angle parameter is necessary: the exact algebraic phase datum is \(R(a,b)\). Calling the discrepancy “one unit of phase” does not select that datum.

3. **The earliest additional comparison can be just one bit.**

A calibrated equality comparison
\[
F(2)e_0\stackrel{?}=F(3)e_0
\]
already constrains the representation.

Within this supplied model, equality implies \(F(1)e_0=e_0\), hence \(F(1)=I\). Observed difference excludes \(I\).

A numerical comparison can instead report
\[
\langle F(2)e_0,F(3)e_0\rangle
=e_0^TF(1)e_0.
\]

The additional bridge is a preparation and comparator whose outputs are identified with these mathematical objects. Physical inverse transport need not be implemented if the comparator directly measures the pairing of the two outputs.

Declaring a preferred generator, angle, or rational-circle parameter is a **selection assumption**. It becomes an observational constraint only through an independently calibrated comparison capable of disagreeing with it.

4. **Observing \(3/5\) leaves precisely two coordinate matrices.**

From
\[
e_0^TF(1)e_0=\frac35
\]
we obtain
\[
b^2=\frac{16}{25},
\qquad
A_\pm=R\!\left(\frac35,\pm\frac45\right).
\]

Each determines its entire representation, conditional on the supplied composition law.

Moreover,
\[
e_0^TA_+^ne_0=e_0^TA_-^ne_0
\quad\text{for every }n\in\mathbb Z,
\]
because \(A_-^n=(A_+^n)^T\). Repeating the same reference-component observation cannot distinguish the signs.

A second **signed, calibrated** component against an identified perpendicular reference gives
\[
e_1^TF(1)e_0=b.
\]

| Comparison structure | Remaining ambiguity after the first observation |
|---|---|
| Orientation fixed; proper frame changes only | Two inequivalent transports |
| Reflections permitted; only \(e_0\) marked | One equivalence class |
| Second reference \(e_1\) calibrated and marked | Its signed reading distinguishes direction relative to that reference |

The last distinction is relational. With \(S=\operatorname{diag}(1,-1)\),
\[
(A_+,e_0,e_1)\mapsto(A_-,e_0,-e_1)
\]
preserves the second-component reading. Replacing \(A_+\) by \(A_-\) **while keeping the detector reference fixed** changes that reading.

Thus a second calibrated component determines direction relative to a reference; it does not reveal an absolute handedness. Merely choosing the coordinate sign of \(e_1\) supplies no new observation.

5. **The dependency ledger is as follows.**

| Premise | Permitted construction | Theorem | Countermodel or effect of weakening |
|---|---|---|---|
| Integer arithmetic on recorded increments | Sums and discrepancy | \(3-2=1\) | Bare marks supply no specified addition |
| Consistent edge labels, common boundary, potential equation | Telescoping; optionally \(\operatorname{coker}d\) | No endpoint potential | Different terminal vertices admit the branch potentials above |
| Supplied carrier \(\mathbb Q^2\) | Vectors and linear maps | Matrix transport is meaningful | The graph equally permits a trivial one-point action; it selects no vector carrier |
| Transport factors through recorded totals | \(T(p)=F(s(p))\) | Predictions apply to these paths | Equally labelled edges can otherwise carry different transports |
| Group composition | Powers of one generator | Relative transport is \(F(s-r)\) | Set \(F(3)=A,\ F(-3)=A^T\), all other values \(I\): zero and reversal hold, but the relative identity fails |
| Reversibility | Inverse comparison | Common transport cancels | Already follows from group-valued composition on \(\mathbb Z\); removing only the written reversal axiom changes nothing |
| Inner product and orthogonality | Transpose as inverse; overlap | \(\langle F(r)e_0,F(s)e_0\rangle=e_0^TF(s-r)e_0\) | With \(A=\operatorname{diag}(2,1/2)\), inverse comparison gives \(A\), but \((A^2)^TA^3=A^5\). This weakens both orthogonality and transpose-reversal |
| Dimension two and determinant \(+1\) | Complete a unit first column uniquely | Two components determine \(A\) | In \(O(2,\mathbb Q)\), proper and improper matrices can share the first column; in dimension three, rotations can differ on its complement |
| Rational field arithmetic | Exact algebra and receipts | \(b^2=16/25\Rightarrow b=\pm4/5\) | Rationality is sufficient, not necessary; the argument also works over other ordered fields containing \(\mathbb Q\) |
| Calibrated preparation and readout | Identify an observed number with a component | A reading constrains \(A\) | \(A=I\) with gain \(3/5\) and \(A=A_+\) with gain \(1\) give the same output |
| Second independent signed component | Recover \(b\) relative to a reference | Unique representation in the calibrated frame | First-component observations at every integer leave the sign unresolved |
| Specified recombination and detector | Convert transports into a signal | Conditional interference prediction | Separate-channel and vector-sum readouts give different signals for identical transports |

The abstract group identity requires neither an inner product nor rational arithmetic nor dimension two. Those enter the particular representation and its readout.

Also, \(\mathbb Q^2\) is **not a finite set**. Here the graph, descriptions, and checks are finite; the scalar and vector carriers are explicitly admitted.

6. **Interference requires a further rule, with a finite test.**

For \(u=F(2)e_0\), \(v=F(3)e_0\), algebra gives
\[
\langle u,v\rangle=a,\qquad
\|u+v\|^2=2+2a.
\]

Using the second expression as an interference signal additionally requires a preparation-combination rule producing \(u+v\), and a detector calibrated to its squared norm. At \(a=3/5\), it predicts \(16/5\). A separate-channel readout instead gives
\[
\|u\|^2+\|v\|^2=2.
\]
The transport premises select neither detector rule.

Two finite experiments separate the claims:

- **Discrepancy-only claim:** retain identical records and calibrated comparison, but use the two admissible generators \(R(3/5,4/5)\) and \(R(5/13,12/13)\). Their overlaps differ despite identical discrepancy. These are already mathematical countermodels; corresponding device observations would falsify a universal discrepancy-only prediction.
- **Supplied-rule claim:** after calibrating \(F(1)e_0=(3/5,4/5)\), independently test
  \[
  F(2)e_0=\left(-\frac7{25},\frac{24}{25}\right),\qquad
  F(3)e_0=\left(-\frac{117}{125},\frac{44}{125}\right).
  \]
  Compare a recorded increment-\(2\) operation with two successive increment-\(1\) operations. A mismatch rejects the conjunction of composition, operation identification, preparation, calibration, and readout. Passing verifies those instances.

The Lean-compatible central statements are:
```lean
(F.map r).transpose * F.map s = F.map (s - r)

(3 / 5 : ℚ) * (3 / 5) + b * b = 1 →
  b = 4 / 5 ∨ b = -(4 / 5)
```

[primitive_transport_audit.zip](https://chatgpt.com/library?file_id=libfile_b85976c9fb108191b718c621713267be&account_id=personal) contains the complete definitions, proofs, dependency ledger, and 12 exact Rust tests. The numerical examples passed 1,005 independent exact rational checks; the Rust and Lean files were not compiled.