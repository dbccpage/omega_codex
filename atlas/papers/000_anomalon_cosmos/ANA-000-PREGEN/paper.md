# ANA-000: Pre-Genesis — The Admitted Mark, a Witnessed Relation, and an Open Semantic License

- **Level ID:** `ANA-000`
- **Status:** Active exposition of `fm/lean/Aleph`. `OWE-05` stays `OPEN`. `DK` / `G3` quotient / `U1` intake stay unresolved.
- **Reading order:** [`ANA-001-SN`](../ANA-001-SN/paper.md) is the next paper. Reading order is not a proof dependency.
- **Canonical owner:** [`fm/lean/Aleph`](../../../../fm/lean/Aleph/README.md). This paper explains. It does not own a second engine.
- **Historical mirror:** [`lean4/PreGenesisOwe05Bridge.lean`](lean4/PreGenesisOwe05Bridge.lean) remains a historical Init-only reconstruction. Its proofs are not the active contract.
- **Holds On (Terms):** Host Lean (`Unit`, `Empty`, `List UInt8`, equality). Further terms are named where they are used.
- **AuthorityEffect:** None.

The register is [`../CANONICAL_ALEPH_ALIGNMENT.md`](../CANONICAL_ALEPH_ALIGNMENT.md) and [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv).

---

## 1. The mark, then a relation

The admitted mark is the canonical presentation:

```lean
abbrev Presentation : Type := Unit
```

That declaration is `Aleph.Mark.Presentation`. The one element is `token`. `token_unique` says any two elements are equal. `no_two_cases` says the mark does not supply two distinct cases.

`Aleph.EmptyCarrier.Presentation` is `Empty`. It has no inhabitants. `presentation_not_empty_carrier` says the two types differ. Neither is derived from the other. This paper does not postulate an empty world before the mark. Lean's types, propositions, and equality are host commitments. The mark does not generate them.

A bare relation is `Aleph.Relation.On`. The trivial relation on the mark holds and does not witness two cases (`mark_no_witnessed`).

Comparison `C : X → X → R` and sameness `S : R → Prop` come after that. The teaching specialization `Aleph.Teaching.related` is `S(C(x, y))`. It does not replace `Aleph.Obstruction.O`, which still allows a report codomain and a need codomain in independent universes, or `Aleph.Obstruction.RelWitness`, which still takes one relation on each.

Sameness is not equality. `Aleph.Teaching.sameness_does_not_yield_equality` relates `false` and `true` through a constant comparison while `false ≠ true`. A quotient still needs the equivalence laws supplied to it. `ZeroEquivalence` is a separate module.

## 2. Requirement A and Requirement B

**Requirement A.** A witnessed irreflexive relation: `R(a, b)` and `∀ x, ¬ R(x, x)`, hence `a ≠ b`. That does not give symmetry, transitivity, or an equivalence. `Anomalon.ANA000.boolDirectedWitness` is the directed pair on `Bool`. The endpoints differ. That fact is not a field called `UniqueFibers`.

**Requirement B.** `UniqueFibers` is a statement about a Boolean report:

```lean
def UniqueFibers {X : Type} (report : X → Bool) : Prop :=
  ∀ bit, ∃ endPoint, report endPoint = bit ∧ ∀ x, report x = bit → x = endPoint
```

It says each Boolean value has exactly one occupant. Boolean completeness is not part of primitive difference. `UniqueFibers` is stronger than Requirement A only after a relation is induced from the report. `Aleph.LicensedFrames.inducedRel`, mirrored by the historical bridge, is that relation: `report a = false` and `report b = true`. `inducedRel_irrefl` holds for every report, including a report that attains only one value. A witnessed pair needs both values attained. Unique fibers imply surjectivity, and surjectivity is what the witnessed pair uses. Uniqueness of the occupant is not required for the pair.

The three expenditures stay separate.

- Witnessed irreflexivity buys at least two distinct endpoints.
- Boolean report surjectivity buys both report values inhabited.
- `UniqueFibers` buys exactly one occupant of each report value.

`directed_witness_and_constant_report_are_different_contracts` records one directed witness whose endpoints differ, and, separately, that the constant-false report on `Bool` fails `UniqueFibers`. It does not say that every witnessed relation fails `UniqueFibers`. It does not say that every failure of `UniqueFibers` empties `inducedRel`.

The conditional bridge to `oneOcc` and `d2` is where Boolean completeness is spent: Requirement B under `Licensed`. `licensed_models_beginning_and_iso_oneOcc` takes `(hLic : Licensed frame rScope repScope report)`. `Licensed` is `receive frame = some .mark`, equal scopes, and `UniqueFibers`. The mark bytes do not generate that hypothesis.

## 3. Obstruction, decoder, compression, repair

For reports and needs into a common codomain, `Aleph.Obstruction.O` is:

```lean
pi a = pi b ∧ need a ≠ need b
```

`O_blocks_factors` says such a pair blocks a factor `d` with `d (pi x) = need x` for every `x`. Absence of an `O` pair does not build that factor. `empty_source_no_pair` and `empty_source_no_factors` hold together on the empty source.

An encoder of the old report preserves an equality obstruction: `Aleph.removal_needs_structure`, and the teaching form `equality_postprocess_is_removal`. Postprocessing the report while the need stays put is not a repair. A repair changes the obligations, the structure, or the permitted report. One repaired pair, a preserved distinction, adequacy for a finite task, an executed repair, and a minimum are different contracts.

A lift, in this exposition, admits a distinction the current presentation cannot express. Forgetting removes presentation structure only when the need stays constant on the report: `pi x = pi y` implies `need x = need y`. The blocking pair is the formula above. [`lean4/ListedHistorySummary.lean`](lean4/ListedHistorySummary.lean) is the constructive listed-history form of that criterion, not a second history subsystem. Its `recon` returns the first listed answer on a report fiber. If that fiber is not constant, the first answer is not a certified reconstruction.

The teaching pattern and the concrete pairs below are not the same objects.

## 4. What the bytes do, and what they do not

`Aleph.PointedRelations.receive_exact` says, for every `frame : List UInt8`,

```lean
receive frame = some .mark ↔ frame = markBytes
```

with `markBytes = [0x3C, 0x3E]`. `#print axioms` on this build reported that the theorem does not depend on any axioms. The receipt is not an occurrence.

`Denotes` in `Aleph.LicensedFrames` is

```lean
text = inscription ∧ ∀ other : Occurrence, other = occurrence
```

That is the spelling `inscription` together with uniqueness inside the supplied occurrence type. It is not a semantic interpretation of the raw bytes. A genuine interpretation would be a further supplied structure.

`bytes_underdetermine_occurrence` says `receive markBytes = some .mark` and `inscription = "<>"` while no classifier of that spelling decides `Ends`, no irreflexive relation on `Unit` holds of a pair, and no `PtdRel` with carrier `Unit` satisfies `beginningBill`. `#print axioms` reported no axioms for that theorem.

`OWE-05` stays `OPEN`. It requires an explicitly licensed interpretation connecting the received inscription to the occurrence structure, with a proof that the interpretation preserves the required distinctions. Existence of a host-constructed model alone does not discharge that obligation. `receive`, `Licensed`, `oneOcc_initial`, and `d2_initial` do not construct `(X, report, UniqueFibers report)` from `[0x3C, 0x3E]`, and a host package that ignores those bytes would not close the obligation either. The mark does not generate a second mark, a relation, arithmetic, or a higher system.

## 5. Three pairs, three types

These are not one object.

1. **Running offers** (`pregenesis_running_pair`). `preGenesisHistoryX` is `Bool` with the identity report. `preGenesisHistoryY` is `Unit` with the constant-false report. Both frames are `markBytes`. `x` is `Licensed` and induces a `beginningBill` model. `y` is not `Licensed`. This is a `Type`-valued `PreGenesisOffer`.
2. **Indexed collision** (`pregenesis_indexed_is_collision`). `indexedX` and `indexedY` are `IndexedOffer` values. The frame components agree and `acceptsIndexed` does not. That pair is `Aleph.Obstruction.O`, hence `Collision`. It blocks a decoder of the frame report onto that need (`O_blocks_factors`). This session did not rebuild `ConstructionReceipts`.
3. **Carrier inequality** (`pregenesis_pair_is_collision`). The history frames agree and `preGenesisHistoryX.X ≠ preGenesisHistoryY.X` (`Unit ≠ Bool`). That is not an `IndexedOffer` obstruction.

The Rust control `pregenesis_owe05_slice.rs` uses finite bit lists and `BridgeRefusal::SingletonCarrier`. A passing Rust test is not equivalence with these Lean types.

## 6. Handoff

`ANA000-DK` is `NOT_PORTED`. `ANA000-G3` in Aleph, `g3_not_transitive`, is purchased nearness on `10`, `11`, and `12`: neighbors agree and the endpoints do not. It is not the historical quotient block. `ANA000-U1` stays `OPEN`. `L_lex_minimum` attains lex cost `(2, 1)` on the declared `R2L` task under that task's lexicographic cost policy. That is a minimum inside the declared repair language, not an absolute minimum cost of obtaining a distinction. The attainment does not close the intake band.

[`ANA-001-SN`](../ANA-001-SN/paper.md) supplies its own terms, including the empty-expression lift boundary. Reading order is not a proof dependency. The mark does not generate that boundary.

## 7. Claim hygiene

1. **Supports:** The mark presentation; Requirement A on one directed witness; Requirement B only under `Licensed`; `receive_exact`; `Denotes` as spelling plus uniqueness; `bytes_underdetermine_occurrence`; the three distinguished pairs.
2. **Does not support:** Generating a carrier from `<>`; closing `OWE-05`; identifying Requirement A with `UniqueFibers`; treating the historical bridge or the Rust slice as the active owner.
3. **Narrowest claim:** On the stated terms, `fm/lean/Aleph` is the owner. The bridge file is historical evidence.
4. **Next test:** `OWE-05` stays `OPEN`. Closing it requires an explicitly licensed interpretation connecting the received inscription to the occurrence structure, with a proof that the interpretation preserves the required distinctions. Existence of a host-constructed `(X, report, UniqueFibers)` alone does not discharge the semantic obligation. No such licensed interpretation is in Aleph.
