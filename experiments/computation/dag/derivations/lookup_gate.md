# How much information does a supplied lookup gate contain?

AuthorityEffect None

**Statement**

Two available registers take values in a finite alphabet. A gate can test any Boolean relation on the pair. If their values can reach exactly \(m\) publicly numbered pairs, a fixed reader can represent **every** such gate with a fixed-width word of \(b\) bits exactly when \(m\le b\). The same reader handles all the gates. On two independently variable \(D\)-symbol registers this gives \(D^2\) bits. On two copies of one register that attains all its values this gives \(D\) bits. An empty reachable set needs zero bits. [Local Lean theorem](../../lean/ComputationReview/LookupGate.lean)

**Holds On (Terms)**

The encoder may inspect the whole table once. The reader receives its code and the address being queried. The numbering of reachable addresses and its inverse are supplied to both parties. The code has a single width for the entire family. Its price measures bits describing the gate. Building the numbering, transmitting operands, placing a tape head, evaluating a single specified predicate and generating a family of circuits are separate tasks. [Tape costs](cmp-013.md) · [Per-length circuit encodings](circuit_lengths.md)

**Discharges / Extends**

On \(m\) named addresses there are \(2^m\) independent assignments of answers. Two assignments with different answers at an attained address require different codes, since the reader must answer that same address from either code. There are \(2^b\) available codes. Conversely, listing the answers in slot order supplies a code with \(m\) bits. The Lean proof extends any assignment arbitrarily off the declared reachable set and decodes a packed list of bits. The comparison lemma for finite list lengths comes from the project's reversible-basis source. [Proof](../../lean/ComputationReview/LookupGate.lean) · [Pinned local source bindings](../../code/native_sources.json)

Claude (Anthropic)'s *VP ≠ VNP over every field*, and the accompanying Apache-2.0 formalization from Anthropic, PBC, use a finite-register straight-line program inside the proof. A row may read an input, write a constant, or apply any binary operation on two earlier rows. The associated cost calculus charges one additional row for a relation when the two functions are already available. The upstream comparison is about rows in this particular program. The paper's arithmetic circuits use addition and multiplication. [Gate definition](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Cut/Slp.lean#L20) · [Relation cost](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/SlpCalc.lean) · [Arithmetic size comparison](gate_cost.md)

| Passage in the pinned external sources | What is being paid for |
| --- | --- |
| `SlpCalc`, `Tow/Slp0` | Loading each input costs one row. Appending a stage with \(s\) outputs priced at \(c\) each costs at most \(sc\) additional rows. With \(Y\ge3\) and \(Y^4\le D_{\rm reg}\), at most \(Y^e\) outputs costing \(Y^a\) each fit a \(Y^{12}\)-row stage when \(a+e\le12\). |
| `Tow/Defs`, `Rank`, `Plan`, `Slp1` | The tower supplies incidence, finite enumerations, bounded routes and congestion. Ranking counts smaller indices at the same target. The plan partitions alive units by those ranks. A bound on all loads and the monotonicity of fitting give a finite count of failed capacities below the first feasible capacity. |
| `Tow/Slp2`, `Slp3` | A three-stage initialization constructs validity, initial loads and squared outcomes. Two stages compute live counts and loads. Five stages compute comparisons and choose moves. Updating the stored numbers adds one more stage per iteration. The recurrence costs at most \(1+8t\) stages from the supplied static values. |
| `Tow/Slp4`, `Slp5`, `Tree`, `Cst` | Nine stages construct unit and slot tests, padding and final membership. Parent indicators and chamber loads each take a separate stage. Parents use the first minimizing type in a supplied order. The depth bound \(2^J\le |X_0|\) uses degree at least two and a nonempty bottom level. |

Here \(D_{\rm reg}\) is the register alphabet. In the tower sources the symbol \(D\) is also used for a covering degree. Their bounds must be read with those roles distinguished. The individual source records give each module's complete span and byte hash. The source files establish results on the tower's stated terms. A local uniform tape implementation would also need an algorithm to construct the relevant predicates and routes, an address format and a transition bound for evaluating them. [Credited source tree](https://github.com/anthropics/formal-math/tree/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/Nc/Tow) · [Source readings](../../source_inventory.jsonl)

**Counterexamples / Excluded Scope**

When two binary operands are copies of one bit, the reachable pairs are 00 and 11. XOR has the same restriction as the constantly false gate. AND agrees with both at 00 and differs at 11. Testing only 00 therefore misses a possible error. The general sampling theorem says that, for unrestricted Boolean gates, a decidable sample suffices exactly when it contains every reachable address. It may also contain unreachable addresses. A short formula for a particular gate can still use fewer bits than an unrestricted code family requires. [Lean sampling theorem](../../lean/ComputationReview/LookupGate.lean) · [Executable controls](../../rust/src/lookup_gate.rs)

**Lean / Rust / Receipt Pointers**

Lean 4.33.0 reports exactly `propext` and `Quot.sound` for `describes_iff` and `reachable_width_iff`, and only `propext` for `samples_suffice_iff`. Rust checks all 16 reachable masks against all 16 sampled masks on two binary operands, using the 16 truth tables. It also checks all 16 one-bit readers on the two diagonal addresses and supplies a table each reader misses. [Local replay](native_replay.json)

A second Lean theorem uses the upstream types directly. On two independently supplied registers with \(D\ge2\), any Boolean relation on their natural values has a three-row program, including the two explicit input rows. The proof composes `SlpN.inputs`, `CostP.rel` and `Cost.run`. The separate replay compiled the pinned `Nc.Cut.Slp` and `Nc.SlpCalc` sources and the external witness under Lean 4.33.1 with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. For external witness SHA-256 `832dc365f04b26f21f2abf6fd415a9cb535be019bc3223d4b8fce8fed5a69704`, Lean reported `propext`, `Classical.choice` and `Quot.sound`. With that checkout and its dependencies available, build `Nc.SlpCalc` in `vp-vnp` and run `lake env lean <absolute-path-to-external-witness>` there. [Upstream-type witness](../../lean/external/LookupGate.lean)
