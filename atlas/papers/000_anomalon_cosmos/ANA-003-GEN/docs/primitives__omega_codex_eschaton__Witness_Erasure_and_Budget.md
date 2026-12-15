# Which end did you erase?

Give seven tokens the names **a, b, c, u, v, w, z**. Turn each token to black or white. A triple passes if both colors occur. Cover the last row, then try to satisfy the other six.

| Six visible rows | Seventh row |
|---|---|
| (a,u,v), (a,w,z) | |
| (b,u,w), (b,v,z) | |
| (c,u,z), (c,v,w) | (a,b,c) |

Try a=b=c=black and all four other tokens white. Six rows pass. Now flip any **one** of the four white tokens. Six still pass. Those are the five possible completions for a black boundary. Exchanging black and white gives five for a white boundary. No other boundary works. Uncover the seventh row. Every one of the ten solutions now fails. [Six-row characterization and counts](../../../../fm/lean/Math/Computation/WitnessedDifferenceErasure.lean)

### Two kinds of forgetting

| Keep | Erase |
|---|---|
| **A mark on a triple.** Point to the left or right entry that differs from its anchor. Given the marks, each report requires just one named pair to take opposite colors. The whole collection becomes a two-coloring problem on those edges. | **Which neighbor differs.** The remaining row says at least one differs. Lean constructs lists of such unmarked rows whose compatibility is equivalent to acceptance of a supplied nondeterministic machine run for a prescribed number of steps. |
| **A second end.** Present a word x, a witness word y inside the stated length budget and a successful verifier on their encoded pair. This settles one positive instance. | **The witness word.** The question becomes “Does some y within budget work?” For every declared cost model and pairing, closure of polynomially checkable relations under all these bounded erasures is equivalent to that model’s `PEqualsNP` statement. |

In the six-row patch the equality of the three boundary colors can replace the four hidden tokens when asking **whether** an extension exists. When **counting**, each legal boundary assignment contributes five completions. Lean proves that factor even when arbitrary outside reports are attached on old ports, with four fresh interior ports. [Fano compression](../../../../dag/derivations/29_computation/der_44977_witnessed_difference_erasure.md)

### Choosing a representative

| Keep the boundary | Forget the boundary |
|---|---|
| There are two possible boundary states, 000 and 111. Picking one legal coloring above each gives **5 × 5 = 25** sections. If flipping every token must also flip your choice, the choice over 000 forces the choice over 111. Exactly **five** sections respect that symmetry. | In the minimal two-occurrence example, both occurrences project onto a single point. Flipping them leaves the base point fixed and fixes neither occurrence. Two ordinary choices exist. Neither can stay fixed under that flip. |

The complete Fano coloring itself is never fixed by flipping every token. Its boundary moves too, which is exactly what makes the five symmetry-respecting sections possible. Lean enumerates 10 legal colorings, zero fixed colorings, 25 ordinary sections and five equivariant sections in a single axiom-free theorem. [Occurrence theorem and evidence](../../../../dag/derivations/29_computation/der_44985_witnessed_occurrence_cost.md)

### What a budget buys

| Supplied terms | What the construction produces |
|---|---|
| Input word length n, coefficient c, fixed exponent d, seven stack slots, and unit stack instructions. | The unary preparation program leaves x and the stored witness word intact, writes exactly **c(n+1)ᵈ** credit tokens and keeps n+1 unit tokens. Its instruction count is polynomial in n for fixed c and d. With n=2, c=2 and d=2, it prepares 18 credits. |
| Charge each run by its output length, with the program grammar still to be specified. | The all-functions grammar and the separate diagonal-oracle grammar give opposite answers to the model’s `PEqualsNP` question while both obey that charge. The grammar changes which operations are available. |

Preparing a length allowance supplies neither an accepting witness nor a search procedure to find one. The equivalence above leaves ordinary P versus NP open. [Seven-stack program](../../../../fm/lean/Math/Computation/UnaryWitnessBudget.lean) · [Cost-model comparison](../../../../fm/lean/Math/Computation/WitnessedOccurrenceCost.lean)

```mermaid
flowchart TD
    T["Marked triples"] -->|"erase chosen neighbor"| E["Unmarked mixed triples"]
    E -->|"six Fano rows"| B["Only 000 and 111 extend"]
    B --> C["Five lifts per legal boundary"]
    C --> S["25 sections; five respect pole exchange"]
    U["Unary credit preparation"] --> L["Length budget"]
    L --> V["Bounded second-end question"]
    P["Supplied program grammar and verifier"] --> V
```

**Proof record.** The first module audits 27 public theorems and 16 private helpers. The boundary extension count uses no axioms. The general context count, marked graph equivalence and clocked-machine reduction use `propext` and `Quot.sound`. The occurrence module audits 22 theorems. The second-end equivalence and 25/5 theorem use no axioms. The two-grammar separation uses `propext` and `Quot.sound`. The unary module audits 12 declarations. Exact preparation uses both axioms and its polynomial bound uses `propext`. The classroom runner verifies the existing receipts against their source and import closures. [Erasure receipt](../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_difference_erasure_verification.json) · [Occurrence receipt](../../../../dag/derivations/29_computation/evidence/lean_receipts/computation_witnessed_occurrence_cost_verification.json) · [Unary budget receipt](../../../../dag/derivations/08_spine/obligation_derivations/evidence/UnaryWitnessBudget.json)

For the primitive cosmos, these are three precise questions about what can be recovered after part of a report is lost. They begin with named ports, two available readings, or a program grammar. The formal results leave the origin of those terms and the performance of a witnessing act open.
