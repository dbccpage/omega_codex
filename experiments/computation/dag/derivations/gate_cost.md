# What does an arithmetic circuit charge for an input?

AuthorityEffect None

## Statement

Claude (Anthropic), in *VP ≠ VNP over every field*, counts each variable, field constant, addition and multiplication as a gate. Section 1.3, footnote 2 compares this to counting arithmetic operations alone. Appendix Q identifies the factor of three as outside the external Lean development. For a single designated output our local comparison gives the following bound. If an operation-only description uses `q` binary operations, a description charging for inputs can produce the same output in at most `max(1, 3q)` rows. Conversely, an explicit description of length `s` gives an operation-only description using at most `s` operations. [Original manuscript, pp. 3–4 and 70](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf) · [External statement](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Statement.lean)

## Holds On (Terms)

Fix a carrier of values, a predicate specifying the allowed input or constant values, and two binary operations. For the arithmetic comparison the values are formal polynomials, the allowed leaves are variable and constant polynomials, and the operations are addition and multiplication. Earlier results may be reused, including twice by a single gate. A program may select any available output. The local Lean proof uses core lists and membership with the most recent row first. Arithmetic laws, field operations on binary strings, constant construction costs and a uniform circuit generator play no part in this count.

## Discharges / Extends

For each operation, retain the earlier rows. If either argument needs a leaf, insert its row. Then append the operation. This adds at most three rows and preserves every earlier value. If the designated output itself is an allowed leaf, one row suffices even when the original description contains other operations. In the reverse direction, delete explicit leaf rows and allow their values wherever a later operand or the output needs them. Thus for **minimum sizes on these terms**, the operation count is at most the row count, which is at most three times the operation count whenever the latter is positive. One bare variable has minimum sizes zero and one.

The central Shannon derivation charges each NAND operation, supplies the input wires, permits repeated operands, and selects an output wire. For four inputs and exactly three gates it counts 100,800 descriptions. There are 65,536 four-input truth tables. The count comparison stops giving a lower bound at that point. Enumerating the actual tables shows why: the 100,800 descriptions produce **143** different tables. Parity is absent. Padding preserves the output for shorter circuits, so in this model four-input parity requires more than three NAND gates. This is a finite named-function bound. [Central proof and padding](../../../../fm/lean/math/Computation/CircuitCounting.lean) · [Independent enumeration](../../rust/src/gate_cost.rs)

| NAND gates | Descriptions with an output wire | Distinct four-input tables |
| ---: | ---: | ---: |
| 0 | 4 | 4 |
| 1 | 80 | 14 |
| 2 | 2,400 | 45 |
| 3 | 100,800 | 143 |

## Counterexamples / Excluded Scope

A literal ratio between the lengths of two given descriptions can be arbitrarily large. For instance, list twenty occurrences of one variable, a second variable, and their sum. That description has 22 charged rows and one arithmetic operation. A different description computes the same sum with three rows. Also, a free choice among `n` input wires enlarges the set of descriptions at zero gate cost. Counting descriptions and counting distinct output functions consequently give different answers even at a fixed input width. These examples constrain the cost claim. The external superpolynomial lower bound, Boolean P versus NP and a bit-time simulation remain independent obligations.

## Lean / Rust / Receipt Pointers

The four core Lean statements cover forward conversion preserving all earlier results, reverse conversion, the output-size bound, and the one-row minimum for a direct leaf. The first three report `propext` and `Quot.sound`. The last reports `propext`. Rust independently translates ordered expressions with explicit wire indices in both directions. It tries every output on all 4,761 valid gate lists of length zero through three over two leaf labels and two operations. It also rejects missing and forward wires, and enumerates the four-input NAND circuits above. [Local Lean proof](../../lean/ComputationReview/GateCost.lean) · [Rust replay](../../rust/src/gate_cost.rs) · [Receipt with source IDs and hashes](gate_cost.json)

### What the paper review actually checked

The frozen VP/VNP review folder contains 12 files. Its 187-line source excerpt gives the external statement, appendix map and differences between the paper and its Lean development. Each substantive Markdown line in the dissection is present in the 11-page reader PDF after normalizing typography and markup. The original 70-page research paper has its own page-level reading record. The archive's claim about a checkout being unavailable describes its own review date. The present inventory includes the formal-math checkout pinned to `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`.

The archived checker produced 32 passing rows and caught five self-test changes. The cases include symbolic permanent and Ryser identities, a 76-vertex Hamiltonian-cycle construction on two incidences, and a one-point reduction of the symbolic answer modulo two. In contrast, its Euclidean hub distances use NumPy floating-point norms and a tolerance of `1e-12`. Their reported minimum slack is 0.187186 on the tested cuts for sizes four and six. Also, the statement-fidelity check looks for fourteen names and samples several consequences. The theorem types and bounds still need to be read at the source. The cache in the review directory compiles an earlier PDF-launch routine. Replacing the current Windows executable-discovery block in a temporary source copy by the single Playwright launch call reproduces all 64 nested and outer CPython 3.12 code objects, including source line tables. The archived checker replay used the frozen Python source. [Reader and cache bindings](gate_cost.json)

In the external proof, `Nc.Cut.IsSlpStep` permits an arbitrary binary function on a finite alphabet. The allowed operation set differs from that in the arithmetic gate comparison. `Paper.Circuit` proves that one-symbol words cannot distinguish its equal-size returning and failing instances over a nonzero ring. Its accelerator construction uses a finite-support input, a universal tape automaton, grid completeness, a low-degree program, and size and time inequalities. The affine substitution at lines 305–311 uses a separate factor **five**. The permanent specialization requires characteristic different from two. None of these parameters is supplied by the three-row translation. [Finite-alphabet step](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut/Slp.lean) · [External circuit-to-accelerator argument](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Paper/Circuit.lean)
