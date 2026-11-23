# The Holographic Retraction Gambit, tested on Omega Codex

Tested against [omega_codex PR 526 at 759656e0](https://github.com/dbccpage/omega_codex/tree/759656e04e1d39041c62c7a1b85d7e614434380c). The checked declarations are in `FanoRetractionProbe.lean`. The integer replay is in `check_gambit.py`.

## The same Fano gadget has two interfaces

Write the six surviving triples as `auv, awz, buw, bvz, cuz, cvw`. A report accepts when its three bits are not all equal.

| Retained ports | Boundary support | Number of interior completions |
|---|---|---|
| Deleted line `a,b,c` | The three bits agree | 5 on either legal tuple |
| Surviving line `a,u,v` | The three bits are mixed | 3 when `u=v≠a`, 1 when `u≠v`, 0 otherwise |

With the second interface, set `b=c=a` and `w=z=!a`. Substitution gives exactly `mixedBit a u v` for all eight inputs. Replace every report of any finite monotone NAE instance by one such patch. Four private occurrences per report suffice. Six reports replace each original report. The shared visible bits are the original variables. Lean proves the equivalence for every visible readout, including reports that reuse ports. For a strict three-distinct-port input each copy has seven distinct ports. Wiring that reuses a terminal can identify occurrences.

For a uniform counting factor, put three copies in parallel, with the anchor at each of the three input positions in turn. Every legal tuple has one minority bit. The minority-anchor copy has three completions, and each other copy has one. Every legal tuple therefore has 3 completions and every illegal tuple has 0. With disjoint private occurrences across copies, the covered model count is exactly `3^m` times the original for `m` reports. The proof sums over any finite list of visible readouts. The symmetric construction uses `18m` reports and `12m` fresh private occurrences.

This proves that a uniform, linear-size cover with known local sections can encode the original compatibility problem intact. If the cover rule allows only deleted-line ports to meet, every interface imposes equality. The single-instance reduction to one fixed Fano boundary is stronger than either cover rule.

## What universality costs

A valid lift of the deleted line exists exactly at `000` and `111`. The all-complement interior `(!a,!a,!a,!a)` gives a constant-size section on the legal boundary. For either fixed boundary there are five completions. Choosing one independently for each boundary gives 25 ordinary sections. Requiring equivariance under simultaneous pole reversal gives five.

The fixed-target theorem uses the repository's `CostModel`, `PolyProg`, `NP`, and `PEqualsNP`. It explicitly assumes that this model can decide the fixed boundary language in polynomial time and can map an acceptance word to `000` and every rejection word to `001` in polynomial time. In an ordinary Turing model these are elementary finite tests and recodings. No particular tape machine for these routines is constructed in this file. Under the two hypotheses, Lean proves for each language that a polynomial-time reduction to this fixed Fano target is equivalent to membership in P. Quantifying over NP gives exactly `PEqualsNP`. Returning a witness for the original instance additionally requires a witness lift or a search-to-decision argument.

The source `forget_marks` constructs its mark vector from a satisfying readout. The selected disequalities can then be checked as graph parity constraints. In cochain language a fixed marked graph asks whether its edge parity is a coboundary. Identifying a class in a fixed Fano complex with fermionic sign cancellation would require a specified complex, boundary map, weights, and a vanishing theorem. [Omega Codex source](https://github.com/dbccpage/omega_codex/blob/759656e04e1d39041c62c7a1b85d7e614434380c/lean4/Computation/WitnessedDifferenceErasure.lean#L59) · [Troyer and Wiese](https://doi.org/10.1103/PhysRevLett.94.170201)

## A section can coexist with failed sign descent

As a test hypothesis, take the exchange sign `(-1)^((u xor a)(v xor a))`. The two occupations are relative to the carried pole, so a simultaneous complement preserves the sign. Over boundary `000`, the interiors `1111` and `0111` are both legal and have opposite signs. The same holds in the complementary fibre. Each legal fibre has two positive and three negative lifts. More generally, any five unit signs have a nonzero sum. Sums over several legal fibres can cancel.

The Lean probe instantiates `OmegaCore.PrimitiveDifference` on legal lifts. Its residual records the boundary-pole difference and the exchange-sign difference. Its zero predicate compares the boundary poles. An explicit section exists and the actual repository predicate `DeltaCongruent` fails. Using the repository's factorization theorem then rules out a binary residual on the quotient that recovers this chosen residual. The choice of exchange sign is a declared mathematical assumption. [Quotient definition](https://github.com/dbccpage/omega_codex/blob/759656e04e1d39041c62c7a1b85d7e614434380c/lean4/LGGR/PrimitiveDifference.lean#L67)

The seven-qubit Steane code has three independent X checks and three Z checks, all of weight four. Its CSS check matrices come from the Hamming code. A binary affine syndrome fibre has cardinality a power of two. The five completions of an NAE patch therefore cannot be one such fibre. Its projected equality relation and its explicit canonical section are simple. [Steane stabilizer tableau](https://errorcorrectionzoo.org/c/steane)

## Four real terminals detect the fermionic obstruction

Summing the third deleted-line port gives a weighted equality wire `W(a,b)=5[a=b]`.
Order four terminals cyclically as `a,b,c,d`. Two crossing equality wires give `X=W(a,c)W(b,d)`. The adjacent closure uses `C=W(a,b)W(c,d)`. The standard fermionic crossing uses `F=(-1)^(ab) X`. It preserves the four nonzero boundary tuples.

Only `0000` and `1111` survive the closure. Each contributes 625 to the unsigned count. The signed version contributes +625 and −625. The change sends 1,250 satisfying completions to a signed sum of zero.

For an even four-terminal planar matchgate tensor in this order the Pfaffian identity is
`f0000 f1111 - f1100 f0011 + f1010 f0101 - f1001 f0110 = 0`.
The exact residual is 1,250 for X and 0 for F, C and the pin P supported at 1111. The checked repair is `X=F+50P`, or `X_normalized=F_normalized+2P` for unit equality wires. The pin is itself a planar matchgate, realized for example by four isolated external vertices in the deletion convention. Thus the normalized ordinary crossing has exactly two planar matchgate summands at minimum in this basis and terminal order, over the rationals. This obstruction concerns equality of tensors, which permits replacement in arbitrary linear contexts. A different global encoding or restricted family of contexts needs its own test. [Cai and Gorenstein, especially §§2 and 5](https://theoryofcomputing.org/articles/v010a007/)

The unnormalized Walsh transform of one NAE report, grouped by Hamming weight, is `[6,0,-2,0]`. If H is the Walsh matrix on each clause end and its inverse transpose is placed on the variable ends, the contraction is unchanged. The variable equality signature of positive arity d becomes `2^(1-d)` on every even tuple and zero on odd tuples. Both transformed local signatures obey the symmetric matchgate criterion. A supplied planar incidence layout therefore permits polynomial-time exact counting by planar matchgate contraction. A supplied polynomial-size drawing with k ordinary wire crossings yields at most `2^k` such contractions by the repair identity. Charge the construction of the representation, the cost of evaluating its terms, and exact recombination. The bound becomes polynomial for `k=O(log n)`. The general planar contraction theorem is an external result. The included Lean code checks the finite Walsh table, residuals, closure and repair. [Symmetric matchgates](https://theoryofcomputing.org/articles/v010a007/) · [Planar Boolean counting CSP](https://doi.org/10.1137/17M1131672)

## Seeded test and a scaling control

The Python replay uses seed 526 for 128 random 3-SAT formulas, each with six variables and 28 clauses. It samples three distinct variable indices per clause and an independent sign for each literal. With the reference fixed to zero, replace a clause `a or b or c` by `exists t, NAE(a,b,t) and NAE(!t,c,0)`. The replay checks each of the eight local cases. Literals and their complements are evaluated directly on the original assignment. The clause auxiliaries are private. It compares the original visible truth table to the Fano-covered split on all 8,192 assignments. All comparisons passed, with 88 satisfiable formulas and 40 unsatisfiable formulas. The counting multiplier applies at the NAE stage because different 3-SAT readouts can have different numbers of split-variable witnesses.

This pilot uses exhaustive evaluation of the original variables and a direct cover construction. It measures preservation of witnesses and counts. Neither the pilot nor a convergence curve for greedy replacement establishes a worst-case decision-time bound.

For a separate exact control, use a loose chain of m reports `NAE(x[i-1],y[i],x[i])`. Every prescribed mark word is forced by some readout. At each link make precisely the selected occurrence differ from its anchor. The replay checks all 4,096 words for m=12. A linear construction sets every x to a carried pole and every y to its complement.

There is also a lower bound for an explicit union of affine sectors that preserves every readout. Recode each link by `(y[i] xor x[i-1], x[i] xor x[i-1])`, retaining the first pole. This is an invertible binary linear change of coordinates. Each pair may be 01, 10 or 11. A binary affine subspace lying in this support projects on each pair to an affine set of at most two points. Each affine sector covers at most `2 * 2^m` of the `2 * 3^m` legal readouts. Such a cover needs at least `ceil((3/2)^m)` sectors, even on this easy chain. This counting argument concerns global explicit affine covers and is supplied as prose.

## Research comparison

Option B supplies exact boundary signatures and basis changes. Option C charges the representation, including the work of finding and evaluating any correction sectors. The chain–star experiment asks for the cost of moving between legal readouts under specified edits. The holographic gambit asks when a signed quantity can detect the existence of a legal readout after gluing.

A next target is to recognize when several crossings have a shared correction term or cancel after an admissible Fano replacement. Start with two consecutive exchanges of the same carried pair, whose signs multiply to one, and compare with crossings on distinct pairs. Require correctness after external closure, give the recognized family and the construction cost, and compare term counts to the `2^k` expansion.

## Replay

From the Omega Codex root at the reviewed revision, build the imported modules and run the file with an absolute path to the extracted copy.

```sh
lake build Computation.WitnessedDifferenceErasure Computation.PolyTimeClasses LGGR.PrimitiveDifference
lake env lean /path/to/FanoRetractionProbe.lean
python /path/to/check_gambit.py
```

The probe compiled with Lean 4.33.0. Its 19 printed public theorems use only `propext` and `Quot.sound` where an axiom is needed. The independent Python output is recorded in `expected.json`.
