# Why the expander proof needs the field operations

AuthorityEffect None

## Statement

In the affine graph on pairs over a finite field \(F\) of size \(Q\), each point \((x,y)\) has a port for every slope \(a\). The port leads to \((a,ax-y)\) and carries \(x\) as its return label. For an integer-valued signal \(f\) on the points with total sum zero, the adjacency operator \(Af(x,y)=\sum_a f(a,ax-y)\) satisfies \(\|Af\|^2\le Q\|f\|^2\). Here \(\|f\|^2\) sums the squared signal over all \(Q^2\) points. The source uses this bound to start an explicit family with a lower bound on one type of table contraction. [Lean source](../../../../../../fm/lean/Math/Computation/ExplicitExpanderFamily.lean) · [Cost statement on CMP-017](cmp-017.md)

## Holds On (Terms)

The Lean source supplies finite index types, integer sums, explicit bijections, and a rotation that is its own inverse on vertex-port pairs. Its field interface supplies operations, distributivity and an inverse for every nonzero element. The two fields used in the infinite family have 37 and \(37^2\) elements. The larger uses a checked nonzero norm \(a^2-2b^2\) to invert a nonzero pair. The direct import is `Computation.CountDerivLowerBounds`. The archived receipt identifies all nine project modules in its transitive import closure by digest. The local computation inventory gives a separate reading status to each one. [Archived kernel receipt](../../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_explicit_expander_family_verification.json) · [Source inventory](../../source_inventory.jsonl)

## Discharges / Extends

Write \(S_a=\sum_u f(a,u)\). Expanding the square gives one sum for every pair of slopes. For \(a=b\), the contribution is \(Q\sum_u f(a,u)^2\). For \(a\ne b\), each pair of values \(u=ax-y,\ v=bx-y\) comes from exactly one point. Its coordinates are \(x=(a-b)^{-1}(u-v)\) and \(y=ax-u\). Hence the contribution is \(S_aS_b\), and the exact identity is

\[
   \|Af\|^2=Q\|f\|^2+\Big(\sum_a S_a\Big)^2-\sum_a S_a^2 .
\]

For a zero-sum input the middle term vanishes. The source proves the resulting inequality using integer arithmetic. Its zig-zag product separates sums within each group of ports from fluctuations with zero sum in that group. The rotation preserves squared norm, and weighted Cauchy–Schwarz combines the two estimates. Squaring the outer graph and taking the zig-zag product gives the uniform ratio \(3/5\) used by the family. The file also proves a cubing bound. The family recurrence uses squaring. [Full construction](../../../../../../fm/lean/Math/Computation/ExplicitExpanderFamily.lean)

The cut calculation uses the centered integer function \(N\mathbf{1}_S-k\), where \(k=|S|\). The edge list has one entry per port. Its cut counts crossings with multiplicity in both directions. With positive vertex count \(N\), positive degree \(D\), and spectral ratio \(p/q\) with \(0\le p\le q\) and \(q>0\), the source obtains \(qN\,\mathrm{cut}\ge2(q-p)Dk(N-k)\). The cost conclusion additionally needs the source's single-port walk or complete read-once contraction rules. [Graph and cost terms](cmp-017.md)

## Counterexamples / Excluded Scope

The contraction theorem measures the largest live-port list and the total number of dense Boolean table entries in a derivation. Each leaf absorbs one report occurrence. A combination joins disjoint sets of occurrences. A projection can sum over a port only while it is live and every report mentioning it has already been absorbed. For a complete derivation on at least two reports, the binary tree contains a subtree with between one third and two thirds of the reports. Every port shared across that cut is still live. If every such cut has at least \(b\) distinct shared ports, the derivation reaches arity at least \(b\) and charges at least \(2^b\) entries. [Contraction rules and separator proof](../../../../../../fm/lean/Math/Computation/CountDerivLowerBounds.lean)

The liveness term has an exact counting consequence. A single Boolean “not all equal” report on three ports has six satisfying assignments. Summing over its third port gives the boundary table \((1,2,2,1)\). Allowing a second projection of that same port doubles the table to \((2,4,4,2)\) and changes the total to twelve. The source proves all eight entries and both totals in `double_projection_guard_and_overcount_witness`. [Projection witness](../../../../../../fm/lean/Math/Computation/CountDerivLowerBounds.lean#L520)

On the labels \(0,1,2,3\), compare \(\mathbb F_4=\mathbb F_2[t]/(t^2+t+1)\) in the order \(0,1,t,t+1\) with \(\mathbb Z/4\mathbb Z\) in residue order. Both affine rotations reverse at their return port. With slopes 0 and 2 over the ring, the two points \((0,0)\) and \((2,0)\) give the same pair \((u,v)=(0,0)\). Division by their slope difference is unavailable.

Use row \((1,-1,1,-1)\) at labels 0 and 2 and the zero row at labels 1 and 3. The input has total zero and squared norm 8.

| Arithmetic of the rotation | \(\|Af\|^2\) | \(4\|f\|^2\) |
| --- | ---: | ---: |
| Field of four elements | 32 | 32 |
| Residues modulo four | 64 | 32 |

This input rules out deriving the field estimate from cardinality and reversibility alone. At the other end of the proof, the infinite graph assemblies have exactly two models. Their cost for a complete read-once contraction gives a concrete example of why the class of allowed algorithms matters. [Connectedness and model count](../../../../../../fm/lean/Math/Computation/ShortcutsAndQuantitativeErasure.lean)

## Lean / Rust / Receipt Pointers

The local Lean control checks both reversals, the two-point collision and both exact energies. Rust implements field multiplication by polynomial reduction, counts the common incidences for every ordered pair of slopes and labels, and computes both norms directly. These controls exercise the first step of the spectral proof on 16 vertices. For the infinite family, the source-matched archived kernel receipt reports `propext` and `Quot.sound` for the affine bound, zig-zag theorem, cut estimate and contraction lower bound. [Local Lean](../../lean4/AffineRotation.lean) · [Local Rust](../../code/src/affine_rotation.rs) · [Local replay](native_replay.json) · [Archived family proof](../../../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_explicit_expander_family_verification.json)

Lean reports exactly `Quot.sound` and `propext` for each of `rotations_reverse`, `slope_collision` and `field_and_ring_energy`. [Local theorem-by-theorem replay](native_replay.json)
