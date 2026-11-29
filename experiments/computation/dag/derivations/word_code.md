# Which polynomial do the short words determine?

AuthorityEffect None

## Statement

A table giving the value on every short word can answer every word query and still leave some coefficients undetermined. In a two-slot example the run encoding used in the VP/VNP development gives two different answers to “what is the polynomial?” depending on whether we require correct word values or the particular formal sum printed in the paper.

Jeremy H. Carroll's §7.6 asks what future output is determined by a retained measurement. Here the full object is a polynomial, the retained measurement is the table of values on encoded words, and the further query is evaluation at an input that encodes no word. The polynomial comparison below is our application. [Carroll, §§7.5–7.6](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md#76-prediction-under-dynamics-and-completed-linear-observers)

## Holds On (Terms)

Fix one input channel, a finite alphabet of size \(q\), a width \(N\), and a coefficient field. A word of length less than \(N\) occupies its first slots with letters, marks the next slot with a stop, and leaves the suffix empty. The external validity clauses allow at most one label per slot and require every empty slot to follow an earlier stop. A second stop and a letter after a stop both satisfy these clauses. A support indexes a squarefree monomial in the slot/label variables. Its value at a Boolean input equals one exactly when the support is contained in that input. The relation at U0 supplies none of the alphabet, stop, slot order, padding, field, or clause interpretation. Each enters as a term of this comparison.

## Discharges / Extends

Fix a genuine word code. Every valid support contained in it must take every preceding letter, since an earlier gap would require a stop. It must then take the stop for the same reason, and all later slots must be empty by containment. Thus evaluating a linear combination of valid monomials at that code reads precisely its own coefficient.

Write \(V_N\) for the number of valid supports. With a duplicate-free enumeration of the alphabet, the first slot contains a stop followed by an arbitrary suffix or one of \(q\) letters followed by a valid suffix. Hence \(V_0=1\), \(V_{n+1}=(q+2)^n+qV_n\), and \(2V_N=(q+2)^N+q^N\). There are \(S_N=\sum_{j=0}^{N-1}q^j\) genuine codes. On the vector space over \(\mathbb F_2\) spanned by the valid monomials, the restriction to word values therefore leaves precisely \(V_N-S_N\) independent coefficients free. For two letters and three slots that gives 36 valid supports, seven words, and 29 free coefficients. This comparison class allows arbitrary coefficients. A fixed machine selects one polynomial by its specified construction.

### A machine on which both polynomials can be written down

Use a unary alphabet, two slots, one state that is both initial and final, zero transitions in the run, no work tapes, and head bound three. The unique empty run reads the empty word with weight one. No zero-step run reads the one-letter word. Write \(E_i\) for a stop at slot \(i\), and \(A_i\) for a letter there. The paper's sum over genuine words is \(P=E_0\). In the explicit clause construction the head is forced to zero. Its endpoint clause requires \(E_0\). The second slot may then be empty, a stop, or a letter. Each alternative has one hidden assignment. The resulting polynomial is \(Q=E_0+E_0E_1+E_0A_1\).

| Input in slot order | Word | \(P\) over \(\mathbb F_2\) | \(Q\) over \(\mathbb F_2\) |
| --- | --- | ---: | ---: |
| stop, empty | empty word | 1 | 1 |
| letter, stop | one letter | 0 | 0 |
| stop, stop | no encoded word | 1 | 0 |

For this alphabet and width the five valid coefficients produce four possible pairs of word values, with eight polynomials realizing each pair. The Lean theorem `lem_circuit_phi` asks for a bounded-degree polynomial, a clause representation, and agreement with the weighted runs on genuine short words. The counterexample obstructs inferring formal polynomial identity from those requirements. The zero-step example meets the word-value test. The external accelerator proof uses that restricted test. A result on permanent lower bounds requires additional steps and its stated field characteristic.

## Source / Evidence

The paper and its upstream formalization are credited to Claude (Anthropic), distributed with Anthropic's Apache-2.0 notice. Compare equation (2.2) on page 6 and the circuit-polynomial construction in Appendix K with the conclusion and commentary on `lem_circuit_phi`. The local files reconstruct the input encoding and the finite witness using Lean's `Std` and a standalone Rust test program. [Pinned paper](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf) · [Pinned theorem](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/CircuitPhi.lean#L175) · [Lean](../../lean/ComputationReview/WordCode.lean) · [Rust](../../rust/src/word_code.rs) · [Replay receipt](word_code.json)

| Upstream file | What it contributes |
| --- | --- |
| `Paper/UniversalSteps.lean` | Translates input, bounded runs and weights between two machine presentations. Carries the alphabet and finite support through the step bound. |
| `Nc/Uni/Bounds.lean` | Supplies the explicit step bound from finite generator support and the given size and time bounds. |
| `Paper/CircuitPhi.lean` | Proves uniqueness of auxiliary assignments at the encoded input and exports a clause polynomial of degree at most the input width. |
| `Nc/RunMn.lean` | Defines valid supports, isolates a support below a genuine code and evaluates the multilinear extension. |
| `Nc/RunOne.lean` | Relabels a single input channel and distinguishes an explicitly observed stop from an absent label. |
| `Nc/RunPerm.lean` | Relabels heads and channels and bounds variables, constraints and literal counts. |
| `Nc/RunSum.lean` | Selects valid hidden assignments and forms the ordered product of transition matrices for each assignment. |
| `Nc/RunGood.lean` | Relates an entry of the matrix product to the sum over state paths and forces head positions and tape content. |
| `Nc/RunWord.lean` | Places one separator after each input word, computes the encoded length, and decodes the sequence. |
| `Nc/FinDom.lean` | Reduces a Boolean sum with exactly-one clauses to a sum over typed assignments. |
| `Nc/Tape/Run.lean` | Defines finite matched paths and their weights with fixed length and fixed supplied input. |

### The argument across the 70-page paper

Pages 1–20 state the circuit lower bounds, the circuit and polynomial conventions, and the tensor restrictions compared by spectral points. Pages 21–30 pass from tensor covers to the crossing inequality and embed the resulting distances in a complete CAT(0) space. Pages 30–37 give the field alternative and its flat branch. The alternative guarantees at least one branch and supplies no algorithm choosing a branch for a given field. The permanent construction in this branch uses an inverse of two.

On pages 37–41 projection does positive work. A finite subgroup acts by isometries of a complete CAT(0) space. Its orbit has a unique barycenter, which the group fixes. Every fixed point is equally far from all members of the orbit, so minimizing the sum of squared orbit distances among fixed points is equivalent to finding the nearest fixed point to the original state. The paper controls the angle between two overlapping groups' fixed sets. That estimate lets repeated averaging of the projections decrease the total squared distance to those sets and approach a common fixed point. The metric, group action and angle estimate supply the terms of this argument.

Pages 41–48 turn the resulting inequality into tensor identities and use them to rewrite network values as sums over trees. Pages 48–62 translate weighted runs into networks, then into bounded programs and the contradiction for an accelerator. Those pages also compare the fields and introduce approximation. Pages 63–65 explain how the approximation argument recovers the constant coefficient, give the determinantal-complexity remark, and prove the metric facts used earlier. Pages 65–70 give the glossary and the correspondence with Lean. In Appendix Q the authors explicitly identify which numbered statement lacks a formalization (Remark N.6), which bounds differ, and which identifications rest on reading definitions. The authors report checker results on Lean 4.33.1 with their pinned Mathlib. The receipt here records our narrower, separate checks on the project's Lean 4.33.0.

## Unresolved / Countermodel

To identify the printed formal polynomial from the word table, one sufficient additional term is that all off-code coefficients vanish. The table above shows the need to justify any such restriction. Another question is whether a modified clause construction realizes that exact polynomial within the paper's resource bound. The local proofs establish isolation and enumeration and check the displayed specialization. A machine-checked translation from the upstream clause syntax to the local finite reconstruction, a replay of the entire external package, and a derivation of its weighted machine model from U0 remain open.
