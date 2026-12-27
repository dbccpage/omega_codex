# When do all local readers miss the same distinction?

Cover the numbers over three squares. Leave only their colours showing.

| Hidden position | 1 | 2 | 3 |
| --- | --- | --- | --- |
| What the reader sees | red | blue | red |

Ask one reader “is the square red?” and another to write a separate code for each colour. Predict **one pair of positions** that both readers will treat alike. Positions 1 and 3 have identical inputs. Every rule that reads only the colour gives the same answer on those two squares. Someone reading the covered position number can separate them. That person has access to a different input.

### Give the reader a wider window

Allow the colour at the centre and the *d* colours on either side. With *k* colours there are at most *k*⁽²ᵈ⁺¹⁾ different ordered windows. The archived chain convention counts positions strictly inside both ends: *d < i* and *i+d < n*. There are *n−2d−1* such positions when the interval is long enough. More interior positions than windows forces a repeated window.

| Colours | Radius | Window codes at most | Chain parameter that guarantees a repeated interior window |
| ---: | ---: | ---: | ---: |
| 2 | 0 | 2 | 4 (three interior positions) |
| 2 | 1 | 8 | 12 (nine interior positions) |

**The pair comes before the readers.** At the stated bound there are two distinct deep indices with identical windows. Choose any collection of readers, including an infinite family. A reader may name colours, count them, or issue reports of a different type. If every reader's output is determined by that same window on the interior, they all agree on that one pair. At radius zero with just two interior positions, red and blue can separate both. The premise about how many positions there are does work.

The old `CapacityBound` requires a natural-number report to factor through the window everywhere. The maintained `LocalStrategyCapacity` only requires factorization at deep positions and permits arbitrary report types. The two definitions of the ordered colour window agree exactly. The old locality condition implies the new one for each finite chain.

### What does counting preserve?

- In `Quot`, once two positions give the same quotient point, applying any function to that point gives the same answer. On the unmarked L seed this applies to 0 and 1.
- In `Counting`, a strictly increasing list of natural readings bounded above by *B* has at most *B+1* samples, including its first. Equal successive readings can continue indefinitely under the upper bound alone.
- In `CountTransport`, relabel the data by a bounded bijection and transport the candidate pairs and the predicate that reads them. The count of collapsed entries in the list is preserved. In `TransitionTransport` the analogous result counts valid responses on matched candidate lists under its instance and requirement bounds. A constant map can erase a distinction. Even a bijection can move the least labelled eligible pair while preserving which pairs qualify.
- `ObserverInventory` lists nine supplied roles. Two witness assignments on the same Boolean carrier can record different directed differences. Counting roles in the record supplies neither a reader's choice nor an occurrence.

### What was parked?

The archive lists the following twelve imports in its parked audit root (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree). That root collects selected theorem declarations from the compiled environment. Constructor-generated entries and Type-valued definitions such as `Iso.of_components` lie outside its theorem census. Five modules check joint imports without adding a theorem. Their checks belonged to the historical root build. The current compiler receipt covers the dependencies of the S4.3 target.

| Archived file | Disposition | What to carry forward |
| --- | --- | --- |
| Composing (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Counterexample | `skew_not_relAssoc` supplies a relation where the two bracketings disagree. `noneCompose` lacks composites and `allCompose` can have several. Endpoint types and the composition relation are supplied. |
| DiffAnchor (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `colObs` reuses the declared column reader in `ContactBridge`. Its zero relation identifies exactly the quotient classes and its difference descends on those classes. |
| DiffAnchorCompat (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Historical import check | Imports the full `Derivation` root with `DiffAnchor` to detect declaration-name collisions. |
| FormRenaming (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `renameForms_gf` inverts a bounded form-index bijection. `renameForms_arity` transports the arity entry at the renamed index. |
| FormTransport (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `collapsed_renameDataForm` transports a contextual collapse judgment under explicit data and form actions. |
| FormTransportCompat (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Historical import check | Imports `Derivation` with `FormTransport`, also covering its `FormRenaming` dependency. The archived probe records the earlier `Iso` name collision. |
| IsoBridge (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `Iso.of_components` constructs the identity-map isomorphism from equal data and form fields, equal store memberships and ordered requirements. The proof is a Type-valued definition. |
| IsoBridgeCompat (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Historical import check | Imports `Derivation` with `IsoBridge` to check that the component constructor coexists with the full root. |
| IsoCanon (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `relabel_iso` realizes relabeling by bijections. `iso_of_relabel_eq` builds an isomorphism from exact equality after such relabelings and ordered requirements. A serialized key still needs its own bridge to those terms. |
| IsoCanonCompat (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Historical import check | Imports `Derivation` with `IsoCanon` and catches collisions in their joint import closure. |
| IsoCollapse (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Reuse | `Iso.collapsed_transport` carries contextual collapse in both directions on bounded data. The S4.3 target imports and checks this theorem. |
| IsoCollapseCompat (`../../../../atlas/papers/000_genesis/lean4/GenesisAtlas/Ch02_FibersAndU1.lean`, historical path, not in current tree) | Historical import check | Imports `Derivation` with `IsoCollapse` to check joint elaboration. |

The bound gives an indistinguishable **pair on terms**. The result holds for a finite alphabet, a common radius, and reports that factor through the resulting window. Those choices and the existence of a physical chain remain open.

Lean proofs (`../../../../lean4/OmegaCodexEschaton/WindowCapacity.lean`, historical path, not in current tree) · Compiler receipt (`primitives__omega_codex_eschaton__verification__window_capacity.json`, historical path, not in current tree) · Previous lesson on prices (`primitives__omega_codex_eschaton__response_prices.md`, historical path, not in current tree)
