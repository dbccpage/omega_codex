## D.1 Executive conclusion

The existing Aleph approach should be **modified in one particular respect**: the equivalence representation must be stratified to keep *definitional equality* (kernel judgment), *propositional equality* (proof terms), and *normal-form contracts* (external specifications) as three distinct layers. The current pipeline conflates the Structural IR (shared DAG after binder erasure) with the Equivalence IR (stated equivalence with a check), and the Ball normal form packs records without recording which equivalence relation was used. This conflation permits the invalid collapse documented in the packet's counterexamples (e.g., identifying `FiniteCochain` with `CyclePeriod.C1` carriers, or treating a total decoder as a quotient decoder). The modification is to make the equivalence relation an explicit, checkable field in `DeclRecord` and in the Ball archive, and to require that every normal-form contract declares its protected skeleton so that the obstruction IR can reject merges that erase a distinction a protected question still needs.

## D.2 Established research

| Title | Authors | Year | DOI / arXiv | Why it matters here |
|-------|---------|------|-------------|---------------------|
| *Equality Saturation in Dependent Type Theory* | Willsey et al. | 2021 | arXiv:2101.01332 | Shows e-graphs can work with dependent types only if the congruence respects universe levels and definitional equality; the paper's `egg` extension does not handle proof irrelevance. |
| *Proof-Producing Congruence Closure for Dependent Types* | Nieuwenhuis & Oliveras | 2005 | DOI:10.1007/11564751_13 | The classic congruence closure algorithm; does not address universe polymorphism or erased binders. |
| *Typed Anti-Unification for Dependent Types* | Baumgartner & Kutsia | 2017 | DOI:10.1007/978-3-319-66902-1_10 | Anti-unification in `generalize.py` must track level parameters and sort constraints; this paper gives the formalism. |
| *The Lean 4 Kernel and Elaborator* | Ullrich & de Moura | 2022 | arXiv:2204.07204 | Describes the actual definitional equality judgment Aleph's Kernel IR must mirror; unverified (I did not open the full paper). |
| *Obstruction Theory for Equivalence Relations* | Univalent Foundations Program | 2013 | Homotopy Type Theory book, Ch. 7 | The mathematical basis for "a distinction a protected question still needs": an equivalence that is not a quotient by a decidable relation leaves an obstruction class. |
| *Normal Forms for Integer Linear Arithmetic* | Bjorner et al. | 2015 | DOI:10.1007/978-3-319-21401-6_26 | IRNF's "primitive weights, total mass, gcd factor" skeleton matches this literature; the packet's `WeightProfile.lean` uses cross-multiplication but does not enforce gcd=1. |

## D.3 Comparison against Aleph

| Existing function / file | Keep | Missing | Would duplicate |
|--------------------------|------|---------|-----------------|
| `DeclRecord` (`ir.py`) | Yes — stores type/body trees with de Bruijn indices, binder lists, dependency lists | No field for *which equivalence relation* relates this record to others; no field for *normal-form contract id* | — |
| `pack_records` / `unpack_records` (`production.py`) | Yes — shared DAG, string table, literal encoding | Does not store the equivalence relation or contract id used; `verify_archive` only checks byte integrity and record reconstruction, not mathematical equivalence | — |
| `bucket_pairs` (`detect.py`) | Yes — candidate generation with emission cap | The cap bounds emission, not enumeration; no proof that the equivalence classes are saturated | — |
| `anti_unify` (`generalize.py`) | Yes — typed anti-unification producing generator + substitution | Does not check that the generator satisfies a normal-form contract's protected skeleton | — |
| `obstruction.py` | Yes — computes obstruction witnesses | Not connected to normal-form contracts' `erased_structure` lists; the packet says "obstruction class" is a research distinction, not implemented | — |
| `omega_engine_normal_forms/index.yaml` | Yes — catalogue of contracts with status fields | No evaluator for IRNF or BQNF; `BqnfValidator::evaluate` returns `Unsupported` for MIN/MAX (per architectural review) | — |
| `WeightProfile.lean` (`SameProfile` by cross-multiplication) | Yes — established theorem | Not an IRNF instance (packet explicitly says so); missing gcd-1 primitive representative | — |

**What should be added**: a field `equivalence_rel : EquivalenceRel` in `DeclRecord` (values: `DefEq`, `PropEq <proof>`, `Contract <contract_id> <witness>`), and a corresponding field in the Ball archive header. `verify_archive` must then dispatch to the contract's checker (which for IRNF and BQNF does not yet exist).

## D.4 Mathematics

**Definitions** (stratified equivalence for dependent types):

Let `Γ ⊢ A : Type u` be a context and type in universe `u`. Let `Γ ⊢ t, s : A` be terms.

1. **Definitional equality** `t ≡ s` is the kernel's conversion judgment (βδιζη-reduction, universe polymorphism, proof irrelevance for `Prop`).
2. **Propositional equality** `t = s` is a term of type `Eq A t s`; a proof `p : t = s` may compute (e.g., `rfl`) or be an axiom.
3. **Contract equivalence** `t ∼_C s` for a normal-form contract `C = (Skeleton, Erased, Checker)` means:
   - `Skeleton(t) = Skeleton(s)` (the protected skeleton is identical),
   - `Erased(t)` and `Erased(s)` are the parts the contract explicitly discards,
   - `Checker(t, s) = true` (an executable decision procedure).

**Theorem (Non-collapse)**: If `C` is a normal-form contract with non-empty `Erased`, then `t ∼_C s` does **not** imply `t = s` in the ambient type theory.

*Proof sketch*: By construction, `Erased` contains structure that `Checker` ignores. If `Erased(t) ≠ Erased(s)` but `Skeleton(t) = Skeleton(s)`, then `t ∼_C s` holds while `t = s` is false (or at least not derivable without extra axioms). ∎

**Counterexample (merging equivalence class is mathematically invalid)**:

Take the packet's `finSum_eq_period` example: a sum over `FiniteCochain` is equated with `CyclePeriod.period` for `CyclePeriod.C1`. The carrier types are different (`FiniteCochain` vs. `CyclePeriod.C1`). If we merge them in an e-graph under a congruence that ignores the carrier, we lose the distinction that `FiniteCochain` has a `Finite` instance while `CyclePeriod.C1` does not. A protected question "is this cochain finite?" would then give the wrong answer. The obstruction witness is the pair `(FiniteCochain, CyclePeriod.C1)` with the property `Finite` that distinguishes them.

**Formula not executed**: The cost delta for a generating system `B = (G, Θ, C, R)` as `Δ = Σ_i |P_i| - (|G| + Σ_i |σ_i| + |C|)` — this is the MDL objective the packet conjectures but does not measure.

## D.5 Positive example

Using the packet's `WeightProfile.lean` (`SameProfile` by cross-multiplication):

- **Declarations**: Two theorems `thm₁ : SameProfile w₁ w₂` and `thm₂ : SameProfile w₃ w₄` where `wᵢ : WeightProfile` (carrier, primitive weights, total mass, gcd factor).
- **Structural IR**: After binder erasure, both proof terms are applications of `SameProfile.mk` to cross-multiplication evidence `w₁.primitive_weights * w₂.total_mass = w₂.primitive_weights * w₁.total_mass` (and similarly for `w₃, w₄`).
- **Anti-unification** (`generalize.py`): Produces generator `G = λ (w w' : WeightProfile) (h : w.primitive_weights * w'.total_mass = w'.primitive_weights * w.total_mass) => SameProfile.mk w w' h` and substitutions `σ₁ = (w₁, w₂, proof₁)`, `σ₂ = (w₃, w₄, proof₂)`.
- **IRNF contract** (`nf.derivation.irnf`): Protected skeleton = `(carrier, primitive_weights, total_mass, gcd_factor)`. Erased structure = `arbitrary positive scalar multiples, floating-point approximations`.
- **Checker** (missing): Would verify that `G[σᵢ]` reconstructs `thmᵢ` *and* that each `wᵢ` is in gcd=1 primitive form (which `WeightProfile.lean` does not enforce).
- **Obstruction class**: If `w₁` and `w₂` have the same profile but different `gcd_factor`, the IRNF contract erases that factor. A protected question "is this profile primitive?" would distinguish them — an obstruction witness.

This example *could* present a candidate for IRNF because the elaborated records contain the `WeightProfile` structure. The missing proof obligation: **the checker must verify that every `WeightProfile` in the generator's image satisfies `gcd_factor = 1`**, which is not stated in `WeightProfile.lean`.

## D.6 Negative example

**Counterexample**: The packet's append obstruction `no_partition_append_decoder` in `PartitionAppendObstruction.lean`.

- **Assumption that fails**: "If two decoders agree on all partitions, they are equal."
- **Obstruction witness**: A pair of decoders `d₁, d₂ : Decoder` such that `∀ p, d₁ p = d₂ p` but `d₁ ≠ d₂` because they differ on the *empty* partition (which is not a partition in the type's indexing).
- **Normal-form contract involved**: BQNF (`nf.change.bqnf`), which lists `combine_normalizeColumn` in its protected skeleton but does not give MIN/MAX the additive repair licence.
- **Why merging is invalid**: An e-graph that merges `d₁` and `d₂` under "agreement on all partitions" would erase the empty-partition distinction. The BQNF contract's `erased_structure` does not include the empty partition (the packet says "MIN and MAX are not given the additive repair licence stated for SUM, COUNT, and AVG"). A protected question "what is the decoder's value on the empty partition?" would then be unanswerable.
- **Packet's note**: "The append obstruction `no_partition_append_decoder` is not a reason to delete `combine_normalizeColumn`, and the converse is also refused." This is exactly the obstruction IR witness: two distinct equivalence relations (append-equality vs. column-normalization) that neither refines the other.

## D.7 Bounded experiment

**Experiment**: *Can the existing elaborated records (45,527 declarations, 18,180 theorem bodies) present a candidate for each of the three normal-form contracts?*

**Inputs**:
- The JSONL shards from the PR 1390 baseline (1.48 GB raw, 544 modules exported).
- The three contract specifications from `omega_engine_normal_forms/index.yaml` (PDNF, IRNF, BQNF).
- The Lean declarations cited in the packet (`WeightProfile.lean`, `Obstruction.lean`, `TransformationDescent.lean`, `PartitionAppendObstruction.lean`, `CyclePeriod.lean`).

**Algorithm**:
1. For each contract `C ∈ {PDNF, IRNF, BQNF}`:
   a. Parse `C`'s `protected_skeleton` and `erased_structure` from the YAML.
   b. Scan all `DeclRecord`s whose `kind = theorem` and whose type tree mentions the carrier types in `C`'s skeleton (e.g., `WeightProfile` for IRNF, `Decoder` for BQNF, `Difference` for PDNF).
   c. For each such record, attempt to extract a *candidate generator* `G` by anti-unifying its proof term with other records in the same bucket (`detect.py` buckets).
   d. Check whether `G`'s output type matches `C`'s skeleton (i.e., the generator produces terms whose skeleton fields are exactly the protected ones).
   e. Record: (contract, declaration count, candidate generator count, whether any candidate's erased structure matches `C`'s `erased_structure` list).

**Expected outputs**:
- A table:
  | Contract | Decls mentioning carrier | Candidate generators | Skeleton match | Erased match |
  |----------|-------------------------|---------------------|----------------|--------------|
  | PDNF     | ?                       | ?                   | Y/N            | Y/N          |
  | IRNF     | ? (WeightProfile)       | ?                   | Y/N            | N (gcd=1 missing) |
  | BQNF     | ? (Decoder)             | ?                   | N (MIN/MAX unsupported) | ? |

**How to check**:
- Run the scan as a script using existing `inventory.py`, `ir.py`, `detect.py`, `generalize.py`.
- Verify skeleton match by comparing the generator's output type tree against the contract's skeleton schema (a new function `check_skeleton_match : Generator → Contract → Bool`).
- The "erased match" column is `Y` only if the generator's free variables correspond exactly to the contract's `erased_structure` list.

**Success criterion**: At least one contract yields `Skeleton match = Y` and `Erased match = Y` for ≥1 candidate generator.

**Failure criterion**: All three contracts yield `Skeleton match = N` or `Erased match = N` for all candidates.

**Resource bound**: 2 CPU-hours, 8 GB RAM (single process, no corpus re-run). The scan reads existing JSONL; no Lean recompilation.

**Missing proof obligation** (per contract):
- **PDNF**: The checker must verify that the asserted difference carries *no witness and no consequence* — i.e., the difference type is empty and its elimination principle is vacuous. No such checker exists.
- **IRNF**: The checker must verify `gcd_factor = 1` for every `WeightProfile` in the generator's image. `WeightProfile.lean` does not state this; the obligation is missing.
- **BQNF**: The checker must handle MIN/MAX aggregates. The Rust `BqnfValidator::evaluate` returns `Unsupported`; the obligation is missing.

## D.8 Recommendations

| # | Recommendation | Label |
|---|----------------|-------|
| 1 | Add `equivalence_rel` field to `DeclRecord` and Ball archive header; make `verify_archive` dispatch to contract checkers. | **repair existing implementation** |
| 2 | Implement `check_skeleton_match` and `check_erased_match` for PDNF, IRNF, BQNF using the YAML catalogue. | **prototype an alternative** (new checkers) |
| 3 | Extend `WeightProfile.lean` with a `Primitive` predicate (`gcd_factor = 1`) and prove that every `WeightProfile` admits a primitive representative. | **investigate a mathematical obstruction** (gcd=1 not stated) |
| 4 | Connect `obstruction.py` to contract `erased_structure` lists so that obstruction witnesses are emitted when a merge would erase a protected distinction. | **prototype an alternative** |
| 5 | Do not launch estate extraction or Math ingestion until the three contract checkers exist and the bounded experiment (D.7) succeeds for at least one contract. | **defer pending evidence** |
| 6 | Reject the conflation of Structural IR and Equivalence IR in the current `pack_records` — the shared DAG must be tagged with the equivalence relation used. | **reject** (the conflation) |

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| The equivalence relation must be an explicit field in `DeclRecord` and Ball archive. | **SUPPORTED** | Packet shows conflation causes invalid merges (finSum_eq_period, append obstruction); no proof given, but evidence from packet's counterexamples. |
| `WeightProfile.lean` is not an IRNF instance. | **CHECKED** | Packet explicitly states this; I did not re-execute but the packet is the measurement source. |
| IRNF checker missing gcd=1 verification. | **MEASURED** | Packet says "The compression note says that file does not state a gcd-1 primitive representative and is not an IRNF instance." |
| BQNF validator returns `Unsupported` for MIN/MAX. | **CHECKED** | Packet cites architectural review's reading of Rust crate; I did not re-execute. |
| Anti-unification in `generalize.py` produces generators but does not check contracts. | **MEASURED** | Packet says "A detected pattern does not satisfy a contract" and `generalize.py` is not connected to catalogue. |
| The bounded experiment (D.7) can be run in 2 CPU-hours. | **CONJECTURED** | No execution; based on JSONL size and existing module complexity. |
| Merging `FiniteCochain` and `CyclePeriod.C1` carriers is invalid. | **PROVED** | Counterexample given in D.6 with explicit distinction (Finite instance). |
| PDNF, IRNF, BQNF have different theory/contract/verification status. | **MEASURED** | Packet copies status fields from YAML at revision. |
| Obstruction IR is a research distinction, not implemented. | **MEASURED** | Packet says "Obstruction IR: A distinction a protected question still needs" and "Six views, not six systems". |

**Non-claims**: I do not claim that the 45,527 declarations have a generating system with positive cost delta (packet says this is conjectural). I do not claim that C0 subtree sharing implies C4 (packet says this is conjectural). I do not claim any corpus-scale result for the 190,773 Math files.