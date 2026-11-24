# DER-16040: Visible traces, six-slot overlap, the ten-slot floor and the Heyting chain

- **Statement** The sheet and trivial lifts have identical visible traces for every initial state and horizon, so no trace predicate classifies hidden two-step irreflexivity. Three overlapping three-slot probes and a separate anchor fit in six slots. Independent Boolean writes to the nine probe positions and anchor are equivalent to slot injectivity and require at least ten slots. Endogenous terms forcing the hidden distinction and independent allocation remain open. For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted. The census below reads only the two named lifts on four states for horizons 0 through 8, one six-slot board, the carriers shorter than ten slots, one injective ten-slot board, and the three-element chain.
- **Holds On (Terms)** `S0_lean_core_host`.
- **Discharges / Extends** OWE-08 and OWE-28 are the historical obligations discharged on their stated terms by the Lean module. DER-56, DER-361 and DER-14851 supply the bridge, holonomy, and demand imports. This note records the finite census below. It does not replace the trace comparison at every horizon, the equivalence of independent writes with injectivity for every slot map, or the gluing theorems. Endogenous terms forcing the hidden distinction and the independent allocation remain open. No equivalence between unrestricted gluing and excluded middle is asserted.
- **Counterexamples / Excluded Scope** countermodel: a horizon above 8, and any lift other than the sheet and the trivial lift. obstructs: reading the 36 visible agreements as every horizon and every lift, and `no_trace_classifier` as a host-wide trace predicate. countermodel: the shared cell `window(0, 1) = window(1, 0) = 1` on the six-slot board. obstructs: independent Boolean writes of the nine probe positions and the anchor on those six slots. countermodel: each carrier `0..n` for `n` below ten, whose listed ids number `n`. obstructs: an injection of ten labels into fewer than ten slots. The census does not list the maps. countermodel: the middle element of the three-element chain, where the maximum of 1 and its negation is 1 rather than 2, while weak excluded middle holds at every element. obstructs: reading the chain as excluded middle, and reading the separation as an equivalence between unrestricted gluing and excluded middle. countermodel: a choice operation and an arbitrary family are not rows of this census. obstructs: `unrestricted_gluing_of_choice`, `forget_transport`, `classFamily_local`, `gluing_selects_classes`, and `unrestricted_gluing_implies_em`.
- **Lean / Rust / Receipt Pointers** [Lean](../../../lean4/WitnessedDifference/TraceAndGluing.lean) · [Rust census](../../../code/rust/src/spine/succession/trace_and_gluing.rs) · [test target](../../../code/rust/tests/spine/succession.rs) · [receipt](evidence/lean_receipts/trace_and_gluing_verification.json)

## Census

Let a state be a pair \((b, s)\) in \(\mathrm{Bool} \times \mathrm{Bool}\). The two named lifts are

\[
\mathrm{step4Triv}(b,s) = (\neg b,\ s), \qquad
\mathrm{step4Sheet}(b,s) = (\neg b,\ \text{if } b \text{ then } \neg s \text{ else } s).
\]

The visible trace is the first coordinate after \(n\) iterations. The census reads \(n\) from 0 through 8 and the four states \((\bot,\bot)\), \((\bot,\top)\), \((\top,\bot)\), and \((\top,\top)\). Both lifts flip the first coordinate, so the visible bit at horizon \(n\) is \(b\) when \(n\) is even and \(\neg b\) when \(n\) is odd. The two traces therefore agree at all \(4 \times 9 = 36\) pairs. The cost is two reads per pair, 72 visible reads, plus one two-step read per lift and state.

The sheet lift composed with itself differs from the state on all four states. The trivial lift composed with itself returns all four states. At horizon 2 the hidden coordinates differ on all four states. From \((\bot,\bot)\) the sheet state is \((\bot,\top)\) and the trivial state is \((\bot,\bot)\). A horizon above 8 is not read. The other base-intertwining lifts are not rows. This does not list every lift, and it does not close the endogenous terms that would force the hidden distinction.

The six-slot windows are \(\mathrm{window}(p,t) = p + t\) for \(p,t \in \{0,1,2\}\):

\[
\begin{align*}
p = 0 &: 0,\ 1,\ 2, \\
p = 1 &: 1,\ 2,\ 3, \\
p = 2 &: 2,\ 3,\ 4.
\end{align*}
\]

Each row is injective, the starts \(0,1,2\) are distinct, and none of the nine sums is the anchor slot \(5\). The shared cell is

\[
\mathrm{window}(0,1) = \mathrm{window}(1,0) = 1.
\]

The cost is one sum per pair and one anchor read. The ten logical addresses, nine windows and the anchor, land on

\[
[0,1,2,1,2,3,2,3,4,5].
\]

Addresses 1 and 3 share slot 1, so the labeling that is true only at address 3 does not write. A fourth probe is not a row.

For each carrier size \(n\) from 0 through 9, listing the ids \(0,\ldots,n-1\) yields \(n\) ids. An injection of ten labels would need ten distinct ids, so no such injection lands in that carrier. The census counts those ids and does not list the maps. The one injective board is the identity \(i \mapsto i\) on ten slots. Each of the \(2^{10} = 1024\) Boolean labelings writes by storing the label at that slot. The cost is one pass per short carrier and 1024 writes. A codomain larger than ten is not scanned. The count does not supply the endogenous terms for independent allocation.

On the chain \(\{0,1,2\}\), negation is \(\neg 0 = 2\) and \(\neg 1 = \neg 2 = 0\). Weak excluded middle at \(v\) is \(\max(\neg v, \neg\neg v) = 2\), which holds at all three elements. Excluded middle at the middle element is \(\max(1, \neg 1) = \max(1, 0) = 1 \ne 2\). The cost is one negation and one double negation per element, plus that pair. An element outside the chain is not a row. The separation does not assert an equivalence between unrestricted gluing and excluded middle.

Choice, transport of tagged representatives, local loop pairs, selection of class representatives, and the implication from unrestricted gluing to excluded middle stay with the Lean proofs. The receipt `trace_and_gluing_verification.json` records Lean 4.33.0 and allows `propext` and `Quot.sound`. It lists `Quot.sound` on `no_trace_classifier`, `propext` on `chain_separates_wlem_em`, and both on the other eight theorems. This note does not add a theorem.
