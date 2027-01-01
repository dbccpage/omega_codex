### RW-016: exact finite calculations

Let the split-loop cochain values be \(v=(12,18,30)\), with \(x(a_i)=v_i\) and \(x(b_i)=0\). Before a break, a face occurrence on axis \(i\) has paired coefficients \((m,m)\) on \((a_i,b_i)\). Reversing one occurrence gives:

- flip \(a_i\): \(D_i=-2m\), and \(\Delta E=-2m\,v_i=D_i v_i\);
- flip \(b_i\): \(D_i=+2m\), and \(\Delta E=0\).

Thus single-occurrence break generators are even and have magnitudes \(2|m|\). In the recorded \(c_1,\ldots,c_8\) occurrence range, \(|m|\le 4\), so the available generator magnitudes are \(2,4,6,8\). For several breaks, \(D\) is the signed sum by axis.

#### 1. Strict seven-break avoidance

Write \(h=\gcd(D_1,D_2,D_3)\), with nonzero coordinates understood, and require that \(h\) differ from:

1. the coordinate gcd of every proper restricted subset-sum;
2. the gcd of every proper subset of the individual break magnitudes.

The strict two-axis class is attained. Take seven generators
\[
(8,8,8,6\mid -8,-6,-6\mid 0),
\]
whose axis sums are
\[
D=(30,-20,0),\qquad h=10.
\]
It uses two axes and both signs. Checking subsets:

- Axis 1 partial sums from \(8,8,8,6\) are \(0,6,8,14,16,22,24,30\); only the full sum \(30\) is divisible by \(10\).
- Axis 2 magnitudes \(8,6,6\) have partial sums \(0,6,8,12,14,20\); only the full magnitude \(20\) is divisible by \(10\).
- No nonempty proper subset therefore has all nonzero coordinates divisible by \(10\).
- Any subset-generator gcd made from \(8\)'s and \(6\)'s is \(2,6,\) or \(8\), never \(10\).
- Coordinate-axis subsets alone have gcd \(30\) or \(20\), not \(10\).

Hence this class is strictly avoiding. The required all-three-axis nonzero variant does not exist with seven breaks under the recorded \(|m|\le4\) bound: if all three coordinates are nonzero multiples of \(h\), strict avoidance of a one-axis subset forces every coordinate magnitude to be at least \(2h\); hence \(7\cdot8=56\ge\sum_j2|m_j|\ge 2|D_1|+2|D_2|+2|D_3|\ge 6h\), giving \(h\le9\), already excluded by the parity/modular cases below. A zero third coordinate coming from a canceling pair is excluded because deleting that pair is a proper subset with the same gcd.

The remaining even \(h\) cases give the obstruction classification:

- \(h=2\): generator \(2\) is forbidden. To obtain a coordinate congruent to \(2\pmod4\) one needs a \(6\); mixing a \(6\) with a \(4\) or \(8\) gives a proper pair with generator gcd \(2\).
- \(h=4\): generator \(4\) is forbidden. Only \(2,6,8\) remain. Every contribution of \(2\) or \(6\) is \(2\pmod4\), so each axis must receive an even number of them. With seven total terms there must be an odd number of \(8\)'s. Removing the fixed \(8\)-contributions shows that any axis with a \(2\)-or-\(6\) pair must have sum \(0\) or \(\pm8\), since \(\pm4\) itself is a forbidden subset-sum; a zero sum gives a removable canceling pair. Case-counting \(7=6+1,\ 4+3,\ 2+5\) then either produces an unevidenced \(8\), a \(12\)-coordinate combinable with a proper \(8\) to yield gcd \(4\), or makes every coordinate divisible by \(8\).
- \(h=6\): generator \(6\) is forbidden. Each of \(2,4,8\) is \(\pm2\pmod6\); an axis sum divisible by \(6\) requires a multiple of three terms on that axis, impossible for a total of seven across axes.
- \(h=8\): generator \(8\) is forbidden. Modulo \(8\), a single contribution is nonzero; a two-term axis sum divisible by \(8\) is \(0\) (removable pair) or \(\pm8\) (forbidden singleton-axis subset). Partitions of seven into positive axis counts contain either a \(1\) or a \(2\), so no admissible arrangement exists.
- \(h=10\): besides the two-axis class above, a three-nonzero-coordinate realization is impossible by the \(56<6h\) bound. A proper coordinate equal to \(30\) together with one equal to \(20\) is exactly the exhibited solution and has no proper \(10\)-divisible subset.
- \(h=12,14\): strict avoidance forces at least two coordinates of magnitude at least \(2h\), requiring at least \(48\) or \(56\); for \(h=14\) equality would force all seven generators to have magnitude \(8\), whose axis sums are multiples of \(8\), not \(14\).
- \(h\ge16\) is impossible since at least two nonzero coordinates of size at least \(2h\) would exceed the total generator budget \(56\).

Thus a strict seven-break escape exists only in the two-axis \(h=10\) class described above; there is no strict all-three-axis seven-break class with nonzero axis sums.

The exact integer \(E\) of a realization depends on which of the recorded \(c_1,\ldots,c_8\) occurrences carry the multiset \(4,4,4,3\mid4,3,3\), on their signs, and on whether the \(a\)- or \(b\)-occurrence is flipped. From the compact ledger those incidence details are not reconstructible, so the exact \(E\) is left UNRESOLVED. Nevertheless every possible \(E\) here is a multiple of \(2\) (indeed of \(6\)). With the whole-path break orbit convention \(E+2\mathbb Z\), the reduced orbit modulo \(m\) depends only on parity:

- for even \(m\) in \(\{2,4,6,8,10,12,14,18,30,36\}\), the reduced coset consists of the even residues and has size \(m/2\);
- for odd \(m\) in \(\{3,5,7,9,15,21,25,45\}\), reduction by \(2\) is invertible, so the reduced coset is all of \(\mathbb Z_m\), of size \(m\).

#### 2. Repeated axis occurrence versus a seventh break

Flipping both \((a_i,b_i)\) occurrences of one face, both having coefficient \(m\), changes
\[
(m,m)\longrightarrow(-m,-m),
\]
so its contribution to \(D\) is \((-2m)+(+2m)=0\), while \(\Delta E=-2m v_i\). Deleting this two-edge operation leaves the same total \(D\), and therefore the same \(h\). It can never create strict gcd avoidance: the reduced record is a proper subset-sum with equal gcd. Such an operation is the old configuration plus a canceling pair and an \(E\)-shift, not a seventh escape.

#### 3. Subdivision tests

For whole-path positive integer lifts, an original path value \(w\) split into \(k\) strictly positive integer segments is feasible exactly when \(w\ge k\).

- For single subdivision by the listed counts, using the smallest loop value \(12\): \(k=6,8,9,10,12\) are feasible; \(k=15,18\) fail because \(12<k\). The loops of values \(18,30\) remain feasible for all listed counts except that the simultaneous three-loop lift already fails at \(15,18\) due to the first loop.
- Repeated subdivision by \(3\) three times gives segment counts \(3,9,27\). Counts \(3\) and \(9\) are feasible for all three loops (e.g. for \(12\), balanced positive lifts can be refined so every final segment is positive); count \(27\) fails for loop totals \(12\) and \(18\), while \(30\) alone could support \(27\).
- If equal subdivision rather than arbitrary positive composition is required, feasibility requires \(k\mid\gcd(12,18,30)=6\). Then among the listed single factors only \(6\) succeeds; \(8,9,10,12,15,18\) fail, and repeated \(3,9\) succeeds only at \(3\), while \(9,27\) fail because \(9\nmid12,18,30\).

#### 4. Appended-column torsion test

The recorded six-column construction with Smith invariants \((1,1,g)\) has cyclic cokernel detected by the coordinate-sum map. Adding a column \(z\) whose coordinate sum \(S=\sum z_i\) is coprime to \(g\) makes the augmented image equal to all of \(\mathbb Z^3\): for every \(x\), choose \(n\) with \(nS\equiv\sum x_i\pmod g\), and then \(x-nz\) has zero sum modulo \(g\) and lies in the original lattice. Therefore for each \(g\in\{14,15,21,25\}\),

\[
\operatorname{SNF}_{\rm aug}=(1,1,1),\qquad H_1=0,
\]
whereas before adding the column \(H_1=\mathbb Z_g\). The rational rank stays \(3\), so the number of appended columns increases by one and the kernel rank \(H_2\) increases by exactly one. No formal 3-cell is needed; no \(H_2/H_1\) fusion appears.

#### 5. R1/R2 and scope

The strict seven-break construction is an existence/checking result for a finite record; the impossibility cases, subdivision refusals, and added-column test are diagnostic. The added column is a local algebraic comparison operation but does not repair any witnessed obstruction. No genuine counterexample to R1/R2 distinct from certification/refusal was found in this round. Because diagnostic refusal and local comparison coexist, the round is classified ambiguous.

```json
{
  "round": "RW-016",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "strict seven-break gcd avoidance",
    "two-axis h=10 escape class",
    "canceling-pair reduction",
    "positive whole-path subdivision lift",
    "cyclic-sum torsion column"
  ],
  "claims": [
    {
      "id": "RW016-C1",
      "status": "PROVED",
      "text": "A single occurrence flip gives D_i=-2m and E-shift D_i*v_i for an a-edge flip, or D_i=+2m and zero E-shift for a b-edge flip; available break magnitudes in the recorded |m|<=4 range are 2,4,6,8."
    },
    {
      "id": "RW016-C2",
      "status": "CHECKED",
      "text": "Seven single-occurrence breaks attain strict gcd avoidance in the two-axis class D=(30,-20,0), generated by magnitudes (8,8,8,6 | -8,-6,-6 | 0), with h=10; both signs are used and no proper subset-sum or subset-generator gcd equals 10."
    },
    {
      "id": "RW016-C3",
      "status": "CHECKED",
      "text": "No strict seven-break class with three nonzero coordinate sums exists under the recorded magnitude bound; a canceling pair is removable and therefore cannot satisfy strictness."
    },
    {
      "id": "RW016-C4",
      "status": "PROVED",
      "text": "Flipping both paired occurrences (a_i,b_i) of one face contributes zero to D and -2m*v_i to E, so deleting it leaves h unchanged."
    },
    {
      "id": "RW016-C5",
      "status": "UNRESOLVED",
      "text": "The exact integer E for the strict h=10 class depends on the recorded c1..c8 incidence and sign realization, which are not recoverable from the compact ledger; E is known only to be even, in fact a multiple of 6."
    },
    {
      "id": "RW016-C6",
      "status": "CHECKED",
      "text": "For the orbit E+2Z with even E, reduction modulo even m gives the even-residue coset of size m/2, while reduction modulo odd m gives all of Z_m."
    },
    {
      "id": "RW016-C7",
      "status": "CHECKED",
      "text": "Positive integer whole-path subdivision is feasible for listed counts 6,8,9,10,12 and fails at 15,18 due to the value-12 loop; repeated tripling reaches 3 and 9 but fails at 27 for loops 12 and 18."
    },
    {
      "id": "RW016-C8",
      "status": "CHECKED",
      "text": "If equal subdivision is imposed, only factors dividing gcd(12,18,30)=6 work; among the listed counts only 6 succeeds."
    },
    {
      "id": "RW016-C9",
      "status": "PROVED",
      "text": "Adding a column whose coordinate sum is coprime to g to an image lattice with SNF(1,1,g) and cyclic sum-detected cokernel produces SNF(1,1,1), trivial H1, and increases H2 kernel rank by one, for g=14,15,21,25."
    },
    {
      "id": "RW016-C10",
      "status": "CHECKED",
      "text": "Within this round no genuine R1/R2 counterexample distinct from certification/refusal was found."
    }
  ],
  "countermodels": [
    "A double flip on the paired edges of one face has D-contribution zero; deleting it preserves h, so it is a countermodel to any claim that a same-face repeated coefficient gives a strict seventh-break escape.",
    "A two-axis h=10 strict class shows that seven breaks do escape the six-break obstruction, but a three-axis nonzero-coordinate strict realization is excluded by the magnitude and modular bounds."
  ],
  "operads": [
    {
      "name": "SevenBreakStrictGcdAvoidance",
      "scope": "Finite six-edge split rank-3 bouquet records with single-occurrence break magnitudes in {2,4,6,8}, coordinate-sum defects D, and comparison of full gcd against proper restricted subset sums and generator gcds.",
      "evidence": "RW-016 exhaustive case classification: strict two-axis class D=(30,-20,0), h=10; no strict all-three-nonzero-axis class; h=2,4,6,8 and h>=12 obstructions exhibited.",
      "open_obligations": "Map the magnitude multiset to explicit c1..c8 occurrences and compute exact E; extend the classification to larger coefficients, more axes, and repeated occurrences."
    }
  ],
  "antibodies": [
    {
      "name": "CancelPair-Retains-Proper-GCD",
      "scope": "Records where two breaks reverse both paired edge occurrences of the same face and axis.",
      "evidence": "Their net D-contribution is zero, so deleting both gives a proper subset with the same gcd h; they can alter E or the face orientation but cannot establish strict gcd avoidance.",
      "open_obligations": "Check whether cancellation pairs can affect higher-cell relations or H2 multiplicities without altering H1/gcd invariants."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Existence checking, obstruction classification, subdivision refusal, and an algebraic torsion-column test are mixed; none is a single unambiguous R1 removal or R2 construction, and no distinct R1/R2 counterexample was found.",
  "ledger_line": "RW-016 [ambiguous]: seven-break strict two-axis escape D=(30,-20,0), h=10; no three-axis nonzero escape; cancel pairs fail; positive lifts k<=12, triple3 fails at27; extra coprime-sum column kills Z_g; E exact unresolved.",
  "open_obligations": [
    "Resolve the exact E value of the h=10 strict class against the explicit c1..c8 incidence and signs.",
    "Extend strict seven-break avoidance beyond magnitude 8, beyond three axes, and with repeated occurrences that are not mere canceling pairs.",
    "Determine whether any future record produces an H2/H1 fusion requiring a formal 3-cell.",
    "Resolve generally whether diagnostic refusals remain outside R1/R2 while counting as legitimate progress.",
    "Test whether unequal or weighted subdivision can narrow the reduced orbit beyond parity/coset calculations."
  ],
  "next_prompt": "RW-017: RESOLVE THE h=10 REALIZATION AND TEST HIGHER ESTATE. (1) Using the explicit recorded boundaries c1..c8, list every realization of seven single-occurrence breaks with multiset (8,8,8,6 | -8,-6,-6 | 0), including face index, axis, face coefficient sign, and a-versus-b occurrence; compute exact E=sum x(e) and verify the orbit E+2Z. (2) If no realization exists, revise the strict seven-break conclusion and search multisets obtainable from c1..c8 for the least cardinality strict class. (3) Test eight breaks for a strict class with all three D-coordinates nonzero, keeping |m| bounded by recorded face coefficients, and separate genuine three-axis classes from those containing removable canceling pairs. (4) Repeat whole-path subdivision tests for nonuniform positive lifts and determine whether any weighted lift changes the reduced orbit beyond gcd(2,m). (5) For the augmented six-column lattice with SNF(1,1,g), classify all added-column residue vectors by gcd of their coordinate sum with g, including cases where the extra column does not kill torsion. (6) Continue searching for a genuine R1/R2 counterexample distinct from certification/refusal; do not add a 3-cell unless an H2/H1 fusion is concretely witnessed. Return at most one operad and one antibody."
}
```