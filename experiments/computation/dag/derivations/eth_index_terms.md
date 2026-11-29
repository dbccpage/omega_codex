# Which ETH statement does the paper index point to?

AuthorityEffect None

**Statement**

The 2,848-line `eth/proof/PaperIndex.lean` in Claude (Anthropic)'s formal-math package has 493 aliases in 28 sections and 181 explicit imports. Each alias points to a declaration of the indicated type. Its surrounding comment often describes a difference between the paper, the statement, and the construction that proves it. The paper and Lean sources carry Anthropic, PBC's Apache-2.0 notice. [Pinned index](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/PaperIndex.lean) · [Declaration and import map](external_paper_routes.json)

**Holds On (Terms)**

The main counter uses one deterministic finite-alphabet multi-stack machine and one constant for widths \(k\ge1\), at least two distinct clauses and at least four variables, each occurring. The input supplies unary width and variable count, with fixed-width literal slots. Decision and counting corollaries have their own quantifiers, codes and machine classes. The index separately discusses a width-independent spelling, an oracle that supplies a single integer table entry, a program given tables in full, and the machine that performs a counted computation. [Theorem 1](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/PaperIndex.lean#L246)

**Discharges / Extends**

| Index passage | What the declared route accounts for |
| --- | --- |
| Theorems 1–2, lines 246–640 | Every variable occurring gives \(n\le km\); the encoded input length and that inequality let a polynomial preprocessing term be absorbed. The six Theorem 2 aliases decide 3-SAT. The first-positive-leaf search can stop as soon as it finds a witness. |
| Definitions 1–5, Lemmas 1–2 and Proposition 3, lines 644–1238 | Matched edge copies give one string per unordered clique edge. Substituting an answering machine incurs its internal work and handover. For grouping, variance bounds give existence and searching for the first good grouping has its own cost. The eight-square factorization includes the row/column bit bound. The polynomial-time computation of its factors is outside the statement of Lemma 2. |
| Lemma 4 and Definition 6, lines 1242–1385 | The decision interface preserves existence of at least one satisfying leaf. Disjointness and assignment-by-assignment coverage have separate declarations for the constructed tree. The width-independent code supports the monotonicity of the corresponding exponents. Any equivalence with the fixed-slot exponents needs a translation and a time bound. |
| Corollaries 5–7, lines 1389–1976 | Read the **counting** assertion at width three in Corollary 6. Its implementation counts every leaf and restores the factor \(2^{n-v}\) for \(v\) occurring variables. The decision, graph, SAT-oracle circuit and verifier consequences specify different outputs and witnesses. |
| Definition 7, Lemma 8 and Theorems A–B, lines 1980–2379 | A procedure may take a polynomial-time step on its whole current state. Under Definition 7 that state can have exponential length. The Appendix B construction writes exponential padding before such a step. The constant in an elementary operation exponent requires a cost conversion. The level recursion also prices table calls, the answering procedure and their state stack. |
| Lemmas 9–13, Theorems C–D and Corollary 11, lines 2383–2847 | The integer-operator and partition identities feed the factorization. In Theorem C, four forced variables preserve the count and the output wrapper removes four high bits. Theorem D converts counted queries into a padded written-table program; combining variable and clause bounds charges input conversion, output and alternating two machines. |

**Counterexamples / Excluded Scope**

For the empty formula on \(n\) named variables, counting assignments to the occurring variables returns 1, while counting all assignments returns \(2^n\). Returning “satisfiable” at the first positive leaf likewise determines neither its count nor the contribution from later leaves. A different pitfall is using the bare equality \(e^*=0\) as a supplier of algorithms. The index notes that Mathlib's infimum of the empty set of reals is zero. The construction separately gives achievable pairs, and for every positive exponent supplies infinitely many suitable clique sizes. [Counting corollary](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/PaperIndex.lean#L1585) · [Infimum and witnesses](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/eth/proof/PaperIndex.lean#L1140)

**Lean / Rust / Receipt Pointers**

Every alias name, right-hand declaration name and line span was matched to the pinned index. The 181 explicit imports were compared in order with the import ledger. The completed index reading accounts for these directions and differences; the remaining underlying proof modules have individual reading statuses. The Omega tape simulation, its elementary costs and its certificate and count encodings remain open on CMP-013, CMP-018 and CMP-029. [Import ledger](external_package_imports.jsonl) · [Local tape costs and witnesses](tape_classes.md) · [Counting and splitting controls](leaf_multiplicity.md) · [Source inventory](../../source_inventory.jsonl)
