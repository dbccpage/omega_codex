## Scope, status, and evidence base

**Evidence base:** the supplied material contains **eight Lean excerpts**, not 100 files: three `MinusOne` variants, `One.PreGenesis`, `One.«1.0.Core»`, `One.«1.1.Aleph»`, `One.«1.2.AlephIR»`, and `BottomMost`. Claims about the missing files are **[OPEN]**. Line numbers below are 1-based **within the pasted excerpt**; they are not original project line numbers. No Lean executable is available, so no claim below is a compiler receipt.

**Status labels used:**  
- **[CHECKED]** — source inspection only.  
- **[PROVED-IN-SOURCE]** — a source-level proof exists in the excerpt, but it is uncompiled here.  
- **[ASSUMED]** — plausible/expected, not verified.  
- **[OPEN]** — not decided by the supplied evidence.  
- **[CONJECTURE]** — interpretive extrapolation.

I treat `Seam.lean` as the excerpt whose header says **“MinusOne.lean — finite seam construction.”** The `One.PreGenesis` bridge is not named Seam; I audit it separately because it is the only other bottom-like bridge. If the intended `Seam.lean` was `PreGenesis`, the verdict does not change.

---

# 1. Dependency order

## 1.1 Module-level order

**[CHECKED]** From the imports and declarations actually present:

| Module | Imports | Downstream in supplied evidence |
|---|---|---|
| `One.«1.0.Core»` | `Init`, `Std.Data.HashMap` | `Aleph`, `AlephIR` |
| `One.«1.1.Aleph»` | `Init`, `Std.Data.HashMap`, `One.«1.0.Core»` | `AlephIR` |
| `One.«1.2.AlephIR»` | `Init`, `One.«1.0.Core»`, `One.«1.1.Aleph»` | none supplied |
| port-linked `MinusOne.lean` | `Init` | none supplied |
| finite `Seam.lean` | Lean prelude; no `import Init` written | none supplied |
| second finite `MinusOne.lean` | Lean prelude; no `import Init` written | none supplied |
| `One.PreGenesis` | `Init` | none supplied |
| `BottomMost.lean` | `Init` | none supplied |

**No import cycle exists** among the supplied modules. **[CHECKED]**

But the order is **not a tree**. The roots are incomparable: `One.Core`, the port-linked `MinusOne`, the finite `Seam`, `PreGenesis`, and `BottomMost` are independent roots as far as the supplied imports go. **[CHECKED]**

A second defect: the two finite `MinusOne` excerpts both open `namespace MinusOneResearch` and define the same names (`HasReceipt`, `Mark`, `Side`, `flip`, `MinusOne`, `minusOneWitness`, etc.). **[CHECKED]** If both are in one Lean build, they collide as duplicate declarations. This is not a cycle; it is a **duplicate-root collision**.

## 1.2 Minimal declarations

**[CHECKED]** The minimal set is not one declaration. It is a large antichain of declarations whose bodies use only Lean/Init material and no other estate declaration. Representative minima:

| Minimal declaration | File:line | Depends on in estate | Status |
|---|---:|---|---|
| `BottomMost.PreMark.Read` | `BottomMost.lean:33` | none | [CHECKED] |
| `BottomMost.MarkLayer.EmptyCarrier` | `BottomMost.lean:84` | none | [CHECKED] |
| `BottomMost.MarkLayer.Mark` | `BottomMost.lean:87` | none | [CHECKED] |
| `BottomMost.MinusOne.Role` | `BottomMost.lean:143` | none | [CHECKED] |
| `BottomMost.MinusOne.Polarity` | `BottomMost.lean:155` | none | [CHECKED] |
| `Seam.MinusOneResearch.HasReceipt` | `Seam.lean:43` | none | [CHECKED] |
| `Seam.MinusOneResearch.Mark` | `Seam.lean:73` | none | [CHECKED] |
| `Seam.MinusOneResearch.Side` | `Seam.lean:109` | none | [CHECKED] |
| `PreGenesis.Receipt` | `PreGenesis:19` | none | [CHECKED] |
| `PreGenesis.Ends` | `PreGenesis:55` | none | [CHECKED] |
| `One.AuthorityEffect` | `One.Core:18` | none | [CHECKED] |
| `One.Fence.EmptyCarrier` | `One.Core:28` | none | [CHECKED] |
| `One.Fence.Mark` | `One.Core:41` | none | [CHECKED] |
| `MinusOne.Role` | port-linked `MinusOne.lean:24` | none | [CHECKED] |
| `MinusOne.Polarity` | port-linked `MinusOne.lean:36` | none | [CHECKED] |

The antichain also contains every atomic finite test carrier whose definition uses only Lean primitives: `Idx3`, `G3Tok`, `ScopeTok`, `Z3`, `Patch3`, `Edge6`, `Row4`, `Col2`, `Tri`, `Side`, `Bool`, `Empty`, `Unit`, `Option`, `List`, `Fin`, and the finite `One` types such as `Refused` and `Encoding`. **[CHECKED]** Listing all of them does not produce a bottom; it produces a frontier.

**Finding:** several incomparable minima; no single minimal element; no import cycle; duplicate namespaces make part of the apparent frontier a build collision rather than a genuine common floor. **[CHECKED]**

---

# 2. Audit of the two bottom candidates

## 2.1 `BottomMost.lean`

### Presuppositions

**[CHECKED]** It imports only `Init`, but it uses the following host machinery:

| Presupposition | Where | Price |
|---|---|---|
| Universe/quantification over `Type` | `Read` at `:33`, `Natural` at `:36` | A universe and dependent function type; `Read S` is not universe-polymorphic over `Type u`, it quantifies over `Type`. |
| `Empty`, `Unit`, `Option` | `:84`, `:87`, `:116` | Three inductives; `Mark` is identified with `Option Empty`. |
| `Bool`, `Bool.not` | `no_anonymous_choice` at `:59` | A two-element type is smuggled in as a diagnostic carrier. It is not priced in any Terms section. |
| Identity type, `Eq`, `cast`, `cases`, `nomatch` | throughout | Lean’s identity eliminator and proof irrelevance; `cast` uses equality. |
| `Prop`, `Exists`, `True`, `False`, `Nonempty` | `HasReceipt`, `HasOrientedAsymmetry`, `premark_possible` | Sort `Prop`, impredicative encoding, existential packaging. |
| Inductive constructors and disjointness | `Role` at `:143`, `Polarity` at `:155`, `Port`, `Confrontation` | Two-role and two-polarity distinctions are Lean inductives; distinctness of constructors is supplied by Lean’s inductive kernel, not proved here. |
| `DecidableEq`, `Repr` derivations | `Role`, `Port`, `Polarity` | Generated instances; not axioms, but additional typeclass machinery not listed in a census. |
| `universe u` plus monomorphic `Type` | mixed throughout | Mixed universe levels; `PreMark` uses `Type`, while `Port` uses `Type u`. |

**Important:** `BottomMost` has **no Terms section at all**. The admissions are implicit. That alone disqualifies it as a “priced” bottom. **[CHECKED]**

### Duplication and omissions

**[CHECKED]** It duplicates, almost verbatim, the port-linked `MinusOne.lean`:

- `Role`, `Port`, `Polarity`, `Polarity.flip`, `flip_fpf`, `flip_involutive`
- `Confrontation`, `LocusEq`, `LocusEq.symm`, `HasHit`, `HasMiss`, `Coherent`
- `singleWitness`, `singleWitness_hasHit`, `singleWitness_asymmetric`, `singleWitness_coherent`
- `ablation_no_tok`, `ablation_single_role`, `ablation_no_polarity`, `ablation_no_glue`
- `LawvereBridge.diag_missing_of_fpf`, `fixed_of_row_repr`, `O_blocks_factors`

It also duplicates `One.Kernel.O`, `One.Kernel.Factors`, and `One.Kernel.O_blocks_factors` under the names `KernelO`, `Factors`, and `O_blocks_factors`. **[CHECKED]** A duplicate of an existing owner is not a bottom.

It drops: the port-linked `Confrontation` testbeds (`g3`, `scope`, `Z3` cohomology, `Patch3` LGGR, `CoupledSection`), `SelfPairing`, `confrontation_lawvere_missing_image`, `bipartiteTable`, `ProjectionObstruction`, `bridge_decidable_rep_iff`, and the `MinusOne` structure with `locusType`/`locate`/`sharedLocus`. It adds `PreMark` and `PartialIncidence`. **[CHECKED]**

### Section connectivity

**[CHECKED]** The section graph is not connected:

- `PreMark` (§1) is **isolated**. No later theorem uses `Read`, `Natural`, `premark_representation`, or `premark_possible`.
- `MarkLayer` (§2) feeds `MinusOne.ablation_single_role`.
- `MinusOne` (§3) feeds `LawvereBridge` through `Polarity.flip_fpf`.
- `LawvereBridge` (§4) does not use `PreMark`.
- `PartialIncidence` is reached one-way from `Confrontation`.

So §1 is an adjacent essay, not a theorem-connected first stage. This violates the “sections connected by theorems” requirement for a bottom. **[CHECKED]**

### Elimination and ablations

**[CHECKED]** `Confrontation.toPartialIncidence` is one-way: it forgets `Tok` and `Glue` and cannot recover them. `PreMark` does have a reversible representation (`r ↔ atSlot (r S id)`), but it is disconnected from the rest. `MarkLayer` has a reversible `Mark ↔ Option Empty` iso, but that is only a host-type identity, not an elimination to a bottom.

Ablations:
- `ablation_no_tok` — real.
- `ablation_single_role` — real, but merely imports `mark_no_asymmetric_witness`.
- `ablation_no_polarity` — real countermodel, but it bundles two claims: no fixed-point-free twist on `Unit`, and every `A → Unit` row is representable. It removes polarity and thereby affects both twist and Lawvere, so it is not a clean single-feature ablation. **[CHECKED]**
- `ablation_no_glue` — real, but essentially a restatement of the lemma already used inside `singleWitness_asymmetric`.

### Axiom census

**[CHECKED]** `BottomMost` ends with only 12 `#print axioms` commands. It omits `Read`, `Natural`, `atSlot`, `atSlot_natural`, `premark_possible`, `no_empty_reader`, `EmptyCarrier`, `Mark`, `markToken`, `empty_no_witness`, `no_report_in_empty`, `mark_unique`, `mark_no_two_cases`, `mark_ne_empty`, `mark_no_asymmetric_witness`, `ofOptionEmpty`, `toOptionEmpty`, the roundtrips, `Port`, `Polarity.flip`, `Confrontation`, `LocusEq`, `LocusEq.symm`, `HasHit`, `HasMiss`, `Coherent`, `singleWitness_hasHit`, `singleWitness_coherent`, `PartialIncidence`, `Confrontation.toPartialIncidence`, `KernelO`, `Factors`, and `diag_missing_of_fpf`.

**Verdict on census:** incomplete. **[CHECKED]** Source inspection finds no `Quot`, `Classical`, or `funext` in the file, so the listed kernels are plausibly axiom-free; but the claim “zero axioms on every declaration” is **not verified** and the census does not cover every declaration. **[ASSUMED]**

---

## 2.2 `Seam.lean` — finite seam construction

### Presuppositions

**[CHECKED]** This is the cleaner candidate. It has an explicit Terms section T1–T8 and prices the main objects:

- T1 blankets Lean’s `Type` universes, inductive types, propositions, quantifiers, functions, equality, and constructive logic as metalanguage.
- T2 prices `Empty` and `Unit/Mark`.
- T3 prices `Side = {left, right}` as an admitted local two-role type.
- T4 prices the twist as a self-map and separates fixed-point-freeness from involutivity; `Tri` is a countermodel.
- T5 prices `locusType`/`locate` and the shared-locus comparison.
- T6 prices the finite row table.
- T7 prices the shared report/demand comparison types `R`, `D`.
- T8 prices the minimal-size claim relative to carriers with a witnessed point and fixed-point-free self-map.

That is honest pricing of the **specific** constructions. **[CHECKED]** But T1 is a blanket admission of the entire Lean kernel: $Type$, $Prop$, $\forall$, $\exists$, identity, functions, inductives. It does not reduce them to a pre-Lean primitive. It prices them as metalanguage, which is exactly what a bottom beneath Lean cannot do. **[CHECKED]**

### Duplication and omissions

**[CHECKED]** The file is a near-duplicate of the second finite `MinusOne` excerpt:

- Same namespace `MinusOneResearch`.
- Same `HasReceipt`, `IsTwist`, `HasOrientedAsymmetry`.
- Same `Mark`, `Side`, `flip`, `MinusOne` structure, `minusOneWitness`.
- Same ablations `stay`, `Tri`, `cycle3`, `separatingLocation`.
- Same `SemanticCore`, `eliminatePresentation`, row table, and cross-kernel theorem.

The first file adds `HasOutput`, `empty_no_reported_output`, `two_roles_are_minimal_for_this_asymmetry`, and the generic `fixed_point_free_twist_not_row_representable`; the second has `free_twist_blocks_every_row_from_its_diagonal` instead. **[CHECKED]** If both are in one build, the duplicate declarations collide. Neither is canonical; they are two copies of the same seam.

It drops the port-linked `MinusOne`’s `Confrontation`, `Role`, `Port`, `Polarity`, `LocusEq`, `HasHit`, `HasMiss`, `Coherent`, `SelfPairing`, Lawvere obstruction, `g3`, `scope`, `Z3`, and `Patch3`. It replaces them with a finite `Side`/`flip`/`MinusOne` model and a separate cross-kernel theorem. **[CHECKED]**

### Section connectivity

**[CHECKED]** The main chain is connected:

`HasReceipt`/`IsTwist` → `HasOrientedAsymmetry` → `Mark`/`Side` → `MinusOne` → `minusOneWitness` → elimination/row ablations.

But it is not fully connected:

- `empty_no_reported_output` is an orphan branch.
- `mark_report_is_unique` is an orphan branch.
- `cross_kernel_collision_blocks_factorization` (§5b) is **standalone**: no theorem uses it, and it uses no `Side`, `MinusOne`, `Mark`, or `rowAt`.
- `Tri` and `separatingLocation` are ablation-only branches, not used by the main witness.

So the theorem graph is not one connected chain. **[CHECKED]**

### Elimination and ablations

**[CHECKED]** `eliminatePresentation : Side → SemanticCore` is one-way:

- It is surjective onto `SemanticCore`.
- It collapses the two roles.
- It is not injective.
- It has no inverse.

This is a retraction to a one-mark core, not an equivalence. The `MinusOne` structure itself is not eliminated to a core; only `Side` is. **[CHECKED]**

Ablations:
- `role_ablation_collapses_orientation` is literally a restatement/alias of `mark_admits_no_oriented_asymmetry`. It is not a new ablation. **[CHECKED]**
- `stay` removes fixed-point-freeness: real countermodel. **[CHECKED]**
- `Tri`/`cycle3` removes involutivity coherence: real countermodel. **[CHECKED]**
- `separatingLocation` removes shared-locus receipt: real countermodel. **[CHECKED]**

So three real ablations and one restatement.

### Axiom census

**[CHECKED]** The file’s `#print axioms` list is unusually complete: it lists every source-level declaration I can identify, including constructors (`Side.left`, `Side.right`, `Tri.a/b/c`), structure constructor/projections (`MinusOne.mk`, `.locusType`, `.locate`, etc.), the witness, obstructions, ablations, elimination, row table, and cross-kernel theorem.

Source inspection finds no `axiom`, `sorry`, `admit`, `Quot`, `Classical`, `propext`, `funext`, or `omega`. **[CHECKED]** If it compiles, the expected census is zero axioms on every listed declaration. **[ASSUMED]** But the file says **UNCOMPILED**, so this is not a compiler receipt.

**Audit verdict for Seam:** it is the most disciplined finite construction in the supplied material, but it is a **duplicate** of another finite seam and a **Lean-internal finite model**, not a bottom beneath Lean. Its T1 prices the host by blanket admission; it does not derive or replace it. **[CHECKED]**

---

## 2.3 Bridge note: `One.PreGenesis`

**[CHECKED]** If the intended `Seam.lean` is actually `One.PreGenesis`, the conclusion is stronger and the zero-axiom claim fails by inspection:

- It defines `UnorderedOccurrence X := Quot (@SamePair X)` and uses `Quot.sound` in `carrier_pair_has_unique_occurrence`.
- It invokes `funext` in `d2_initial`, `oneOcc_initial`, and `licensed_induced_initial`. In Lean’s `Init`, `funext` is a host extensionality principle; its exact axiom footprint should be compiler-checked, but it is not a constructive primitive of this file.
- It uses `Bool` as a two-element type in `UniqueFibers` (`report : X → Bool`), `cond`, `Bool.not`, `Bool.noConfusion`, and `List UInt8`/`String` for the literal bytes.
- Its `#print axioms` block covers only 11 theorems, omitting constructors, `receive`, `Ends`, `PtdRel`, `Hom`, `carrier_pair_has_unique_occurrence`, `d2_initial`, `oneOcc_initial`, and others.

Therefore its header claim “no quotient axiom” is **refuted by source inspection** because `Quot.sound` is used. **[CHECKED]** The bridge is a useful conditional reduction from supplied Terms to a pointed one-occurrence model, but it is not a zero-axiom bottom.

---

# 3. Descent underneath the minima

The question for each minimum: what must already be true for it to be statable? The outcomes are:
- **(i)** reaches a primitive I can state and defend as primitive;
- **(ii)** circles back into the estate as a duplicate owner;
- **(iii)** exits Lean into something Lean cannot state about itself.

| Minimal element | File:line | What it presupposes | Descent outcome |
|---|---:|---|---|
| `Read S = (X : Type) → (S → X) → X` | `BottomMost:33` | A universe `Type`, dependent function types, a shape `S`, and a distinguished evaluation point `r S id`. It is already a Yoneda encoding of “a slot of a shape,” not a reading before shape. | **(iii)** exits Lean to a primitive act of selecting/reading a shape. Lean can state the Yoneda reading only by presupposing the shape and the universe. |
| `Empty` | `BottomMost:84`, `Seam` uses `Empty` | An inductive with no constructors; `False`/`nomatch`; a type former for absence. | **(iii)** exits Lean to “no available token.” It also **(ii)** circles back as duplicate of `One.Fence.EmptyCarrier`. |
| `Unit`/`Mark` | `BottomMost:87`, `Seam:73`, `One.Core:41` | An inductive with one constructor; inhabitation; `True`; a type former for presence. | **(iii)** exits Lean to “one available mark.” **(ii)** duplicate across three owners. |
| `Bool` | `BottomMost:59`, `PreGenesis` `UniqueFibers` | A two-element inductive, `true ≠ false`, `Bool.not`, `cond`. | **(iii)** exits Lean to a primitive binary distinction. In `PreGenesis`, this is a smuggled two-point carrier for reports; not priced as a bottom. |
| `Side`, `Role`, `Polarity`, `Idx3`, `G3Tok`, `ScopeTok`, `Z3`, `Patch3`, `Row4`, `Col2` | `Seam:109`; port-linked `MinusOne:24,36`; later finite carriers | A Lean inductive with $n$ constructors; constructor disjointness; equality of constructors; pattern matching. | **(iii)** exits Lean to a finite distinction with $n$ tokens. The two-role case presupposes distinction: `left ≠ right` is proved by `cases` on equality, i.e. by the inductive kernel. |
| `IsTwist`, `flip`, `Polarity.flip` | `Seam:48`, `:113`; port-linked `MinusOne:40` | A function type $X \to X$; equality; pattern matching; a two-element carrier. | **(iii)** exits Lean to an endomorphism on a distinction. A twist presupposes an endomorphism and an equality by which fixed-point-freeness is stated. |
| Identity type / `Eq` | throughout | Lean’s identity former, its eliminator $J$, proof irrelevance, and `rfl`. | **(iii)** exits Lean to “identification/equality” as a primitive. Equality is not derived from distinction; it is the host’s identity type. |
| `Type`, `Prop` | `BottomMost:33`, `Seam:43`, all files | A universe hierarchy and the sort `Prop`; impredicative propositions; quantifiers. | **(iii)** exits Lean to the type/proposition formers. Lean cannot state its own bottom without a larger universe. |
| `Quot` / `Quot.sound` | `PreGenesis` `UnorderedOccurrence` | Quotient types and quotient soundness. This is a purchased host axiom, not an estate primitive. | **(iii)** plus a non-zero axiom. It should be replaced by explicit gluing closure, as in port-linked `MinusOne.LocusEq`, if one wants proof-relevant identification. |
| `funext` | `PreGenesis` `d2_initial`, `oneOcc_initial` | Function extensionality. | **Host principle**, not a bottom. Exact axiom footprint requires compilation. |
| `PtdRel`, `Hom`, `Initial` | `PreGenesis` Part 4 | A pointed relation with a witness, structure-preserving maps, and uniqueness of maps. | **(iii)** exits Lean to “pointed relation/initial object” structure. It duplicates the named source `PointedInitiality`; it is not derived from `Receipt`. |
| `O` / `KernelO` | `One.Core` `One.Kernel.O`; `BottomMost:LawvereBridge` | Two observations of one state: equal report and unequal demand; function evaluation; inequality. | **(iii)** exits Lean to a primitive “witnessed difference/confrontation.” **(ii)** it circles back to the canonical owner `One.Kernel.O`; `BottomMost.KernelO` is a duplicate. |
| `Z3`, `Patch3` cohomology | port-linked `MinusOne` Part 4 | Finite abelian group, integer arithmetic, finite functions, equality. | **(iii)** exits Lean to finite algebra. It is a downstream model, not a bottom. |

**Summary of descent.** Every minimum either exits Lean to a host primitive or circles back to a duplicate owner. None reaches a defensible pre-Lean primitive **inside Lean**. The closest candidate to a pre-Lean primitive is the port-linked `Confrontation`: an exhibited hit/miss token with two ports and a gluing relation. But even that is encoded as a Lean `structure` with a total `verdict : Tok → Polarity` and a Lean `Prop`-valued `Glue`. It is a model of the primitive, not the primitive itself. **[CHECKED]**

---

# 4. Verdict

## **NO BOTTOM IN LEAN**

The descent exits the host. This is not a dismissal of the estate: the port-linked `MinusOne` and the finite `Seam` are genuine partial constructions. But neither is a floor beneath Lean.

### Why `BOTTOM EXISTS` is refuted

No supplied file meets the stated conditions:

1. **`BottomMost.lean`** — sections not connected; `PreMark` isolated; incomplete axiom census; no Terms section; duplicates port-linked `MinusOne` and `One.Kernel`; uses `Bool` as an unpriced two-element carrier. **[CHECKED]**
2. **`Seam.lean`** — clean finite construction, complete-looking census, real ablations, but duplicates the other finite `MinusOne`; `cross_kernel` is standalone; T1 blankets Lean’s kernel; `Side`/`flip` are Lean inductives, not pre-Lean primitives. **[CHECKED]**
3. **`One.PreGenesis`** — uses `Quot`/`Quot.sound` and `funext`; zero-axiom claim false by inspection; incomplete census. **[CHECKED]**
4. **`One.«1.0.Core»`** — not `Init` only: it imports `Std.Data.HashMap`, uses `Classical.choice` in `total_factorization`/`free_or_paid`, and uses `Quotient`/`Quot.sound` for `ReportKernel`. It is the canonical kernel owner, not a bottom. **[CHECKED]**
5. **`Aleph`** and **`AlephIR`** — downstream; `Aleph` uses `propext` in `transport` and `Classical` in support-repair arguments; `AlephIR` imports both. **[CHECKED]**

So there is no single file, `import Init` only, zero axioms on every declaration, theorem-connected sections, fully priced presuppositions, and nonduplicate. **[CHECKED]**

### Why `NO BOTTOM, BUT A MINIMAL ANTI-CHAIN` is not the final verdict

It is **locally true** that the supplied order has several incomparable minima. **[CHECKED]** But that is a frontier **inside Lean**, not a terminal frontier of the system. Each element of the anti-chain is a Lean declaration whose statability uses `Type`, `Prop`, identity, function types, or an inductive former. The anti-chain is therefore a frontier of the host, not the bottom of the estate. Treating it as the final answer would stop one step too early. **[CHECKED]**

### What the pre-Lean primitive would have to be

Precisely stated, it would have to be a **proof-relevant occurrence/confrontation calculus** with:

- **occurrences/tokens** that exist only when exhibited, not a total `Tok` type with a total `verdict` function;
- **two ports/roles** per occurrence (`adm`/`dem`, or an equivalent primitive polarity) without assuming a global carrier;
- an **exhibited hit/miss** distinction, where a “miss” is a witnessed non-separation, not negation-by-failure;
- **gluing/identification** as an explicit relation with proof-relevant closure, not Lean’s quotient axiom;
- **no ambient equality**: equality of loci is defined by gluing; equality of tokens is not presupposed;
- **no global universe and no type of all types**; local fibers only;
- **contexts/cut/interaction** so that confrontation can be composed, not merely tabulated.

The port-linked `MinusOne.Confrontation` is the nearest Lean model:

```lean
structure Confrontation where
  Tok     : Type u
  verdict : Tok → Polarity
  Glue    : Port Tok → Port Tok → Prop
```

But it still presupposes a Lean type `Tok`, a total function `verdict`, and a `Prop`-valued `Glue`. It says “open-world” only in the sense that unconfronted pairs have no token; `verdict` itself is total. A true pre-Lean primitive would need partial formation of confrontations, not a total verdict function. **[CHECKED]**

### What Lean presupposes of it

Lean presupposes:

- sorts `Type`/`Prop` and a universe hierarchy;
- inductive types (`Empty`, `Unit`, `Bool`, `Option`, `List`, `Quot`);
- dependent function types and $\Pi$/$\lambda$;
- identity type, $J$, and proof irrelevance;
- existential/quantifier logic;
- and, when `Quot`/`funext` are used, quotient soundness/extensionality principles that are **not derivable from the estate**.

A system beneath Lean — an IR, a ludics-like interaction calculus, or a proof-relevant distinction logic — would need to express occurrence formation, polarity, gluing, cut/interaction, and witness terms without first building a Lean `Type`. It would need explicit object-level levels/addresses and a syntax for quotation/substitution if it is to support Löb/ludics. **[CONJECTURE]** The supplied estate does not contain such a system; it contains Lean encodings of pieces of it.

### Canonical owners in the estate

The estate does **not** contain a bottom. It contains canonical **owners**:

- `One.«1.0.Core»` / `One.Kernel` owns `O`, `Factors`, `O_blocks_factors`, `Witnessed`, and the IR-1 kernel calculus.
- Port-linked `MinusOne.lean` owns `Confrontation`, `Role`, `Port`, `Polarity`, `LocusEq`, `HasHit`, `HasMiss`, `SelfPairing`, and the port-level Lawvere obstruction.
- `BottomMost`’s own header names `0.0.0.0.0.PreMark.lean`, `0.0.0.0.0.Mark.lean`, and `0.0.0.0.0.MinusOne.lean` as comparison owners; those files are not in the supplied excerpt.

Both bottom candidates are weaker anthologies/duplicates of those owners. **[CHECKED]**

---

# 5. Downstream test

## Lawvere diagonal

**Partially derivable, but not free.** The port-linked `MinusOne` already proves an internal Lawvere obstruction:

`confrontation_lawvere_missing_image` uses `Coherent S`, a `SelfPairing S Rows`, and `Polarity.flip`. **[PROVED-IN-SOURCE]** The finite `BottomMost.LawvereBridge.diag_missing_of_fpf` proves the generic diagonal non-representability. **[PROVED-IN-SOURCE]** So Lawvere is downstream of the port/confrontation primitive **only if** one purchases the Tier-3 diagonal self-pairing and coherence.

Exact Term to purchase: `SelfPairing S Rows` with `diagTok`, `adm_eq`, `dem_eq`, plus `Coherent S` and a fixed-point-free twist (`Polarity.flip`). Without self-pairing, the port-linked file proves the bipartite escape `bipartite_full_cover_without_diagonal_reuse`; so the diagonal is a real cost, not a free consequence. **[CHECKED]**

## Löb’s theorem

**Not derivable from the supplied primitive; imports structure the estate does not have.** Löb requires a provability predicate, derivability conditions, and the diagonal lemma for a syntax. The estate has confrontation tokens and gluing, but no syntax, no quotation, no substitution, no `Prov` predicate, and no modal operator. **[CHECKED]**

Exact Terms to purchase: a formula/term algebra `Form`, a provability predicate `Prov : Form → Form` (or `Prf : Nat → Prop`), a diagonal map `diag : Form → Form` with the fixed-point property, and derivability conditions D1–D3. The port-level `SelfPairing` is only a geometric analogue of self-reference; it does not supply provability. **[CHECKED]**

## Dedekind cuts

**Not derivable; imports an ordered field and completeness.** The estate has `Nat`, `Int`, finite `Z3`, finite carriers, and `One.Dual.Cycle` with `Fin 3 → Int`; it has no `ℚ`, no dense linear order, no lower-set construction, and no completeness principle. **[CHECKED]**

Exact Terms to purchase: a type `Q` with ordered-field structure, a `Cut Q` structure (lower set, no greatest element, upward closure), an order on cuts, and a supremum/completeness operation `sSup` for nonempty bounded families. The estate’s finite cohomology and `Z3` models do not supply this. **[CHECKED]**

## Brouwerian choice sequences

**Not derivable; imports infinite sequences and bar/continuity structure.** The estate has finite words (`List A`), finite automata (`Aleph.Dynamics.run`), and Myhill–Nerode futures, but no infinite choice sequences, no spread/bar inductive, and no continuity principle. **[CHECKED]**

Exact Terms to purchase: `Seq := Nat → Nat` (or a stream type), a bar predicate/inductive `Bar : (List Nat → Prop) → Prop` with bar induction, a spread/tree of finite prefixes, and a continuity principle `Cont` expressing that every functional on sequences is determined by a finite initial segment. In Lean this is not constructively derivable from the supplied material; it is an additional principle/axiom. **[CHECKED]**

## Girard’s ludics

**Partially prefigured, not derivable.** The port-linked `Confrontation` is a proto-ludics structure: two ports (`adm`/`dem`), exhibited `hit`/`miss`, and gluing closure. **[CHECKED]** But ludics requires designs as trees of acts, loci/addresses, cut/interaction, orthogonality, and separation. The estate has no designs, no addresses, no cut rule, and no orthogonality.

Exact Terms to purchase: `Design` (tree of acts with polarity and locus), `Locus` (addresses, e.g. `List Nat`), `Cut : Design → Design → Prop` as interaction, and `Orthogonal` as “no infinite interaction / daimon.” The existing `Confrontation` supplies only the two-pole token and gluing, not the interaction calculus. **[CHECKED]**

**Consequence for the author’s suspicion:** the suspicion is **partly confirmed for Lawvere** and **partly prefigured for ludics**, but **not confirmed** for Löb, Dedekind cuts, or Brouwerian choice sequences from the supplied evidence. Those require structure the estate does not have. **[CHECKED]**

---

## Bottom line

- **Dependency minima:** many incomparable minima; no cycles; duplicate finite `MinusOneResearch` roots; canonical owners are `One.«1.0.Core»`/`One.Kernel` and port-linked `MinusOne.lean`. **[CHECKED]**
- **BottomMost:** incomplete census, isolated `PreMark`, no Terms, duplicates port-linked `MinusOne` and `One.Kernel`; not a bottom. **[CHECKED]**
- **Seam:** clean finite construction and complete-looking census, but duplicate, uncompiled, T1 blankets Lean, `cross_kernel` standalone, and finite `Side`/`flip` are Lean inductives; not a bottom. **[CHECKED]**
- **Verdict:** **NO BOTTOM IN LEAN**. The descent exits to a proof-relevant occurrence/confrontation calculus that Lean can only model by presupposing `Type`, `Prop`, identity, functions, and inductives. **[CHECKED/CONJECTURE for the proposed pre-Lean calculus]**

