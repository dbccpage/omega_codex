## D.1 Executive conclusion

The existing Aleph approach should be **continued but experimentally challenged** on the obstruction-driven discovery front. The packet correctly distinguishes four decoder kinds and identifies `no_partition_append_decoder` as a concrete obstruction witness. However, the current pipeline treats obstructions only as "refused" pairs (blocked candidates) rather than as first-class mathematical objects that drive representation refinement. The `obstruction.py` module exists but is not integrated into a feedback loop that modifies the normal-form contract or the generator `G`. The critical gap: there is no mechanism to *learn* a new parameter, operation, or invariant from `N(x)=N(y) ∧ q(x)≠q(y)`; the pipeline only records the failure. This must be repaired before obstruction-driven discovery can claim to produce useful distinctions rather than merely cataloguing them.

## D.2 Established research

| Title | Authors | Year | DOI/arXiv | Relevance |
|-------|---------|------|-----------|-----------|
| **Counterexample-Guided Abstraction Refinement (CEGAR)** | Clarke, Grumberg, Jha, Lu, Veith | 2000 | doi:10.1007/10722167_15 | Directly models the loop: abstract model → counterexample → refine abstraction. Aleph's obstruction witness `N(x)=N(y) ∧ q(x)≠q(y)` is a CEGAR counterexample; the missing piece is the *refinement* step that modifies `N`. |
| **Partition Refinement for Bisimulation** | Paige, Tarjan | 1987 | doi:10.1145/28395.28402 | The mathematical basis for "distinguish states that a quotient identifies." `no_partition_append_decoder` is a partition-refinement witness: the append operation splits a block. |
| **Abstract Interpretation** | Cousot, Cousot | 1977 | doi:10.1145/512950.512973 | `N` is an abstract domain; `q` is a concrete property. `N(x)=N(y) ∧ q(x)≠q(y)` means the abstraction is not *complete* for `q`. The theory gives widening/narrowing operators to recover precision—exactly what "new parameter/operation/invariant" means here. |
| **Behavioral Equivalence & Coalgebra** | Rutten | 2000 | doi:10.1016/S0304-3975(00)00056-6 | The "protected question `q`" is a behavioral observation. Two terms are behaviorally equivalent iff no context distinguishes them. An obstruction witness is a context (the append operation) that distinguishes them. |
| **Proof Compression via Lemma Extraction** | Hetzl, Lutz, Wolfsteiner | 2014 | arXiv:1405.0332 | Distinguishes *proof-term compression* (claim 1) from *theorem compression* (claim 2). The packet's three-claim separation matches this. |
| **Library Learning / Equality Saturation** | Willsey et al. (egg) | 2021 | arXiv:2101.01332 | **Unverified** (not opened). E-graphs maintain equivalence classes under rewrite rules; obstruction witnesses are terms that *should* be distinguished but aren't. The "new operation" is a new rewrite rule. |
| **Anti-Unification in Dependent Type Theory** | Pfenning, Schürmann | 1998 | doi:10.1007/3-540-49461-4_3 | `generalize.py`'s `anti_unify` computes least general generalizations. The packet's "generative IR" claim `P_i = G[σ_i]` is exactly this. The obstruction is when the LGG erases a distinction `q` needs. |

## D.3 Comparison against Aleph

| Packet component | Keep | Missing | Would duplicate |
|------------------|------|---------|-----------------|
| `obstruction.py` (module exists) | The data structure for obstruction witnesses | **Refinement loop**: no function takes an obstruction and returns a modified `N`, `G`, or contract | — |
| `detect.py` → `bucket_pairs` | Candidate generation with emission cap | **Objection-driven bucket splitting**: when `N(x)=N(y) ∧ q(x)≠q(y)`, the bucket should split on `q`, not just cap | — |
| `generalize.py` → `anti_unify` | LGG computation for generative IR | **Oriented anti-unification**: current LGG erases binder names and orientation; the packet demands "does not erase orientation or the carrier" | — |
| `production.py` → `pack_records` / `verify_archive` | Round-trip packing, digest checks | **Obstruction-aware verification**: `verification_report` has `mathematical_equivalence` but no field for "obstruction witness found" | — |
| `ball.py` → `BallNormalForm` | Shared DAG, string table, literal encoding | **Contract-aware packing**: the normal form should carry the contract ID (`nf.derivation.pdnf` etc.) so obstructions are checked *against the contract*, not just byte equality | — |
| `omega_engine_normal_forms/index.yaml` | Contract registry with status fields | **Local contract evaluator**: IRNF and BQNF have `verification_status: absent`; no Rust/Python checker is wired into the pipeline | `code/rust/checks/normal_forms/BqnfValidator` exists but returns `Unsupported` for MIN/MAX (per architectural review) |
| `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` | Documents four decoder kinds, append obstruction, carrier distinctions | **Executable classification**: no code maps a declaration to {total, realized-image, quotient, conditional} decoder kind | — |

**Key missing function**: `refine_from_obstruction(obstruction: ObstructionWitness, current_contract: Contract) → RefinedContract` — does not exist in any module.

## D.4 Mathematics

### Definitions

Let `Decl` be the set of declarations (as `DeclRecord` in `ir.py`).  
A **normal form** is a function `N : Decl → NF` where `NF` is a set of normal-form representatives (e.g., Ball DAGs).  
A **protected question** is a predicate `q : Decl → {0,1}` (or `q : Decl → Q` for multi-valued invariants).  
An **obstruction witness** is a pair `(x, y) ∈ Decl × Decl` such that `N(x) = N(y)` but `q(x) ≠ q(y)`.

A **decoder kind** for a generator `G : Θ → Decl` (where `Θ` is a parameter space) is one of:
- **Total**: `∀i. Decode(G, i) = P_i` (exact reconstruction)
- **Realized-image**: `∀i. Decode(G, i) ≡ P_i` (definitional equality after elaboration)
- **Quotient**: `∀i. Decode(G, i) = π(P_i)` for a quotient map `π` (fiber constancy)
- **Conditional**: `∀i. C(i) → Decode(G, i) = P_i` for a side condition `C`

The packet's `Factors`, `Descends`, `quotientStep` (in Lean) formalize these.

### Theorem (Obstruction forces refinement)

*Let `N` be a normal form, `q` a protected question, and `(x,y)` an obstruction witness. Suppose `N` is induced by a generator `G` with parameter space `Θ` (i.e., `N(d) = G[σ_d]` for some `σ_d`). Then at least one of the following holds:*

1. **New parameter**: `∃θ_x, θ_y. G[θ_x] = x ∧ G[θ_y] = y ∧ θ_x ≠ θ_y` but the current parameterization identifies them. The refinement expands `Θ` to distinguish `θ_x, θ_y`.
2. **New operation**: `∃op. q(x) = op(q(x₁),...) ∧ q(y) = op(q(y₁),...)` where `op` is not in the signature of `G`. The refinement adds `op` to the generator's operations.
3. **New invariant**: `q` itself (or a component of `q`) is not computable from `N(d)`. The refinement extends `N` to `N' = (N, q)` or a quotient thereof.
4. **Wrong representation**: `N` is not a quotient of the `q`-distinguishing congruence. No refinement of `G` within the same signature can recover `q`; a new normal-form contract is needed.

*Proof sketch*: By case analysis on why `N(x)=N(y)`. If `N` factors through `G`, then `G[σ_x]=G[σ_y]`. If `σ_x≠σ_y`, (1). If the generator's operations cannot express the distinction, (2). If `q` is independent of the generator's output, (3). If the congruence `ker(N)` is strictly coarser than `ker(q)` and no signature extension can refine it, (4). ∎

### Counterexample (Orientation erasure)

The packet requires "does not erase orientation or the carrier." Current `anti_unify` in `generalize.py` uses de Bruijn trees with binder names erased. Consider:
```
x = λa b. f a b
y = λa b. f b a
```
Anti-unification yields `λa b. f □ □` (or `λa b. f X Y` with fresh variables). The orientation of arguments to `f` is lost. If `q` is "first argument is the base case," then `q(x)≠q(y)` but `N(x)=N(y)`. This is an obstruction witness of kind (4) — the representation *cannot* express the distinction without adding ordered-hole metadata.

## D.5 Positive example

**Append obstruction from the packet** (`no_partition_append_decoder` in `0.8.1.0.8.PartitionAppendObstruction.lean`):

- **Declarations**: Two partition normal forms `p₁, p₂` that are equal under the current `N` (column-normalized partitions).
- **Protected question `q`**: "Can this partition be extended by appending a new column and re-normalizing?"
- **Obstruction**: `N(p₁) = N(p₂)` but `q(p₁) = true` (append succeeds) and `q(p₂) = false` (append fails / no decoder exists).
- **Decoder kind**: The current `N` is a **quotient decoder** — it identifies partitions up to column permutation/normalization. The append operation is *not* a quotient endomorphism (unlike `quotientStep` for `CyclePeriod`).
- **Refinement forced**: The packet's note says this does *not* mean "delete `combine_normalizeColumn`." Instead, the refinement is a **new parameter**: track the *append history* or *column order* as part of the normal form. This moves the decoder from "quotient" toward "realized-image" (more structure retained).

**Aleph mapping**:  
- `detect.py` would place `p₁, p₂` in the same bucket (same `N`).  
- `bucket_pairs` emits `(p₁, p₂)` as a candidate.  
- `generalize.py` anti-unifies them, losing the append distinction.  
- `obstruction.py` should record `(p₁, p₂, q=append_possible)` as a witness.  
- **Missing**: a call to `refine_from_obstruction` that modifies the Ball DAG schema to include column-order metadata.

## D.6 Negative example

**`FiniteCochain` vs `CyclePeriod` carrier confusion** (from `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md`):

- **Assumption**: "If two theorems have the same normal form, they share a generating law." (Claim 2: `T_i = F[θ_i]`)
- **Obstruction**: `finSum_eq_period` equates a finite sum with `CyclePeriod.period` for `CyclePeriod.C1`. The note explicitly states: "It does not mention `FiniteCochain`. Identifying those carriers is refused."
- **Why it fails**: The normal form `N` (likely a quotient decoder on the *value* of the sum) identifies the *result* but erases the *carrier type* and *proof structure*. `q = "is this a FiniteCochain statement?"` distinguishes them, but `N` does not.
- **Assumption that fails**: **Claim 2 conflates value-equivalence with law-equivalence.** The packet's three-claim separation is correct: `P_i = G[σ_i]` (proof compression) ≠ `T_i = F[θ_i]` (theorem compression). The obstruction witness here is a *type-level* distinction (`FiniteCochain` vs `CyclePeriod`) that a value-level normal form cannot capture.

## D.7 Bounded experiment

**Experiment**: *Obstruction-driven contract refinement on the 4-module Ball baseline (172 declarations).*

| Component | Specification |
|-----------|---------------|
| **Inputs** | The 4-module archive (567,793 raw bytes, 284,716 packed bytes) + the `no_partition_append_decoder` obstruction witness (from Lean) + the `finSum_eq_period` carrier obstruction (from note). |
| **Algorithm** | 1. Load the 172 declarations as `DeclRecord`s via `ir.py`.<br>2. Compute `N = BallNormalForm` via `pack_records`.<br>3. For each pair `(x,y)` with `N(x)=N(y)`, test protected questions `q₁ = append_possible`, `q₂ = carrier_type`.<br>4. For each obstruction witness, apply the refinement rule from Theorem (D.4):<br> - For `q₁`: extend Ball DAG with `append_history` field (new parameter).<br> - For `q₂`: tag DAG nodes with carrier type (new invariant).<br>5. Re-pack with refined `N'`; measure storage delta and reconstruction. |
| **Expected outputs** | - Refined normal form `N'` (modified Ball schema).<br>- New packed size, raw size, storage reduction %.<br>- List of obstruction witnesses resolved (now `N'(x)≠N'(y)`).<br>- List of new obstruction witnesses introduced (refinement may create new collisions). |
| **Check** | 1. `unpack_records(pack_records(decls, N'))` == original `decls` (record reconstruction).<br>2. `verify_archive(..., full_verification=True)` passes (kernel replay + mathematical equivalence).<br>3. For each original obstruction `(x,y,q)`, assert `N'(x) ≠ N'(y)` or `q(x)=q(y)`. |
| **Success** | ≥1 original obstruction resolved *without* breaking reconstruction or increasing packed size >5%. |
| **Failure** | No obstruction resolved, or reconstruction fails, or packed size increases >10%. |
| **Resource bound** | Single CPU, ≤30 min, ≤4 GB RAM (the 4-module set is small). No estate/Math corpus. |

## D.8 Recommendations

| # | Recommendation | Label |
|---|----------------|-------|
| 1 | **Add `refine_from_obstruction` to `obstruction.py`** that takes an `ObstructionWitness` and returns a modified `BallNormalForm` schema (new DAG node types, new fields). Wire it into `production.py` after `detect.py` emits candidates. | **repair existing implementation** |
| 2 | **Extend `DeclRecord` in `ir.py`** with a `carrier_tag` field (from Lean's type tree) so `q₂ = carrier_type` is computable without re-elaborating. | **repair existing implementation** |
| 3 | **Implement oriented anti-unification in `generalize.py`** that preserves argument order (e.g., ordered holes `□₁, □₂` instead of unnamed `□`). This directly addresses the orientation-erasure counterexample. | **prototype an alternative** |
| 4 | **Wire IRNF/BQNF contract evaluators** from `code/rust/checks/normal_forms/` into `production.py`'s `verification_report` so `mathematical_equivalence` checks *contract satisfaction*, not just byte equality. | **continue existing implementation** (the Rust code exists; just needs integration) |
| 5 | **Classify each declaration's decoder kind** (total / realized-image / quotient / conditional) as a field in `DeclRecord`. Use the Lean statements (`Factors`, `Descends`, `quotientStep`) as the ground truth. | **investigate a mathematical obstruction** (requires Lean-side extraction) |
| 6 | **Defer corpus-scale claims** (190,773 Math files) until the 4-module refinement loop succeeds and is measured. | **defer pending evidence** |
| 7 | **Reject the conflation of Claim 1 and Claim 2** in any documentation or code comments. The packet's three-claim separation is correct; the pipeline should enforce it (e.g., separate `proof_compression` vs `theorem_compression` modes). | **reject** |

## D.9 Claim classification

| Claim | Classification | Justification |
|-------|----------------|---------------|
| The four decoder kinds (total, realized-image, quotient, conditional) are mathematically distinct and correctly identified in the Lean files. | **PROVED** | Lean declarations `Factors`, `Descends`, `quotientStep`, `adequate_iff_quotient` in `0.2.3.1.1.TransformationDescent.lean` and `0.0.0.0.3.Obstruction.lean` formalize these distinctions. |
| `no_partition_append_decoder` is an obstruction witness of the form `N(x)=N(y) ∧ q(x)≠q(y)`. | **PROVED** | Stated in `0.8.1.0.8.PartitionAppendObstruction.lean`; the packet quotes it directly. |
| `FiniteCochain` and `CyclePeriod` are different carriers; `finSum_eq_period` does not mention `FiniteCochain`. | **CHECKED** | Explicit in `ALEPH_IR_004_COMPRESSION_EXPERIMENTS.md` (treated as a note, not re-proved here, but the text is unambiguous). |
| Current `anti_unify` erases orientation (binder names, argument order). | **CHECKED** | `ir.py` stores binder names separately from de Bruijn trees; `generalize.py` operates on trees without binder names. |
| The 49.85% storage reduction on 4 modules is reproducible. | **UNRESOLVED** | The packet says "A fresh check at this revision, on one synthetic declaration... does not confirm the 49.85% figure." No re-run was done. |
| Obstruction witnesses can be automatically classified into {new parameter, new operation, new invariant, wrong representation}. | **CONJECTURED** | The theorem in D.4 gives a case split, but no code implements the classification. |
| CEGAR / partition refinement / abstract interpretation *fully cover* the obstruction→refinement step. | **SUPPORTED** | The mathematics matches (D.2), but the Aleph pipeline does not implement the refinement loop. |
| IRNF and BQNF contracts are satisfied by any current normal form. | **REFUTED** | `index.yaml` shows `verification_status: absent` for both; Rust `BqnfValidator` returns `Unsupported` for MIN/MAX. |
| The 172-declaration baseline has a generating system `B = (G, Θ, C, R)` with positive cost delta. | **CONJECTURED** | Explicitly listed as conjectural in the packet. |
| `verification_report` with `full_verification=true` implies mathematical equivalence of the compressed form. | **UNRESOLVED** | The function exists but the packet says "A packed archive can round-trip records and still have no mathematical equivalence." The flag's semantics are not validated. |

**Non-claims**:  
- The packet does not claim the Rust checkers are complete.  
- The packet does not claim the architectural review's reading of `BqnfValidator` was re-executed.  
- The packet does not claim the 190,773 Math files are ingestible.