# G39 — statement, hypotheses, countermodel

AuthorityEffect: None. Kill of an identification. Not a formula for `g(m)`, and not a theorem that the item-cost minimum is 2 on any comparison class wider than the one already stated in the pass inventory.

## Statement

Let five counters be integers

\[
(c_{\mathrm{item}}, c_{\mathrm{glyph}}, c_{\mathrm{carrier}}, c_{\mathrm{demand}}, c_{\mathrm{degree}})
= (2, 4, 6, 1, 0).
\]

They are not one sequence: the five components are pairwise distinct, so there is no single integer \(s\) with all five equal to \(s\).

They are also not the two recorded lists that a merge would have to swallow. Write

\[
\begin{align*}
K &= (0,1,2,2,4,5,6), \\
D &= (0,1,1,1,0,1,1).
\end{align*}
\]

Then \(K \neq D\), and neither list equals \((2,4,6,1,0)\).

The kill is that inequality of slots. It obstructs the inference “these five names denote one sequence, so a theorem about one of them is a theorem about the others.”

## Hypotheses

1. `c_item = 2` is stored as the item-cost minimum named for the declared item grammar in `grok_passes_0-4_results.md`, lines 105–106. The comparison class and the cost measure stay that grammar’s. This packet adds no new minimum.
2. `c_glyph = 4` is a stored integer in the glyph slot. It is not a value of `g(m)`. The pass marks the fresh-glyph formula open (lines 105). Using 4 only separates the slot from 2.
3. `c_carrier = 6` is the last entry of the declared table \(K\), not a claim that every carrier has six elements.
4. `c_demand = 1` is the last entry of the ledger example \(D\). The pass says that sequence is not a law (line 107).
5. `c_degree = 0` is one degree index, not a stage index, not a Betti number, and not a Postnikov count. The pass says the indices differ and that an automatic Postnikov claim stays withdrawn (line 109).
6. No hypothesis equates any slot with `TFQ-0566`’s cut, with a face count on `{0,1,2}`, or with the triangle costs 0, 6, and 4.

The Terms are the five labels plus the two lists. Parties who drop a label are not disagreeing about the remaining integer; they are off these terms.

## Countermodel where the stronger reading fails

Stronger reading: there is one sequence \(S\) such that item cost, glyph tally, carrier cardinality, demand, and homological degree are successive readings of \(S\), so in particular they agree whenever they are each collapsed to one integer, and \(K\) is the same object as \(D\).

Countermodel: the stored 5-tuple \((2,4,6,1,0)\) together with \(K \neq D\).

- Collapse fails because \(2 \neq 4\), \(4 \neq 6\), \(6 \neq 1\), and \(1 \neq 0\).
- The list identification fails at 0-based index 2: the carrier prefix has \(2\) there and the demand example has \(1\).
- Identifying the glyph slot with item cost fails because the glyph formula is open and the stored filler was chosen different from 2. If a later proof sets `g(m) = 2` on some other terms, that proof is not this tuple, and it still would not set the degree slot.
- Identifying degree 0 with “the homology of the filled triangle” fails because no face, boundary matrix, or rank is a component of the 5-tuple. That story is the upgrade G34’s opposition refuses.

A variant that picks five equal numbers, for example \((2,2,2,2,2)\), is not a countermodel to the kill. It would be the forbidden sequence rewritten with a constant. The developer’s assertion is the inequality, not a new constant law.

## Obstructed inference

From “item cost is 2 on the declared grammar” one may not infer a value of `g(m)`, a carrier cardinality, a demand, or a homological degree. From “two of the source lists both contain the integer 1” one may not infer that the lists are the same sequence. \(K\) and \(D\) both contain 1 and are still unequal.
