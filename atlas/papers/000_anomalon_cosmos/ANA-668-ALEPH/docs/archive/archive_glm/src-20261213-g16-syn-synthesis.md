# ALEPH_SYNTHESIS

**Independent mathematical investigation of the Aleph corpus**
`dbccpage/omega_codex`, branch `chatgpt/big-thing-fu-roundtrip`,
pinned revision `44c8016b6aeeeac6b95c7d5e09e56a1899dc4950` (branch head; all
file reads performed against this SHA).

Investigator: GLM. AuthorityEffect: None. Research mode: independent
mathematical discovery and synthesis.

---

## 0. Provenance, verification, and how to read this report

This report is based on direct reads of the corpus through the GitHub API at
the pinned revision (the repository is private; every citation below was
fetched in-session). The complete read inventory — what was read in full,
what was read through a register/README, and what was deliberately not
examined — is `SOURCE_COVERAGE.tsv`. Every mathematical claim in this report
is either (a) backed by an exact declaration name in a file I read, (b) proved
in the accompanying Lean package, or (c) explicitly marked as a prediction or
an obligation.

**The Lean package.** `AlephSynthesis/` contains:

```text
lean-toolchain                     leanprover/lean4:v4.33.0
lakefile.lean                      two libraries: Aleph (vendored) + AlephSynthesis
Aleph.lean                         vendored-subset aggregate root
Aleph/                             12 vendored Aleph core modules (see §0.1)
AlephSynthesis.lean                the new mathematics (558 lines)
BUILD_RECEIPT.txt                  lake build + #print axioms receipt
```

`lake build` succeeds under Lean 4.33.0 (the toolchain pinned by
`CANONICAL_ALEPH_ALIGNMENT.md` for the Init-only core spine):
**104 audited declarations, 78 axiom-free, 26 depending only on the standard
`propext`, `Quot.sound`, `Classical.choice`; zero `sorry`; zero custom
axioms.** The `Classical.choice` occurrences are exactly at the decoder-
extension boundary that the corpus itself documents (the `Nonempty Q`
boundary of `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant`; the
corpus's own `finite_nested_attains_infCriterion` carries the same
footprint).

### 0.1 Vendor manifest

The twelve vendored modules are byte-level copies of the pinned revision,
with three documented, statement-preserving deviations required to build
under the Init-only 4.33.0 target:

| File | Deviation |
| --- | --- |
| `Aleph/0.1.5.0.0.ReportCapacity.lean` | two tactic calls adjusted: `dsimp only [findHit]` → `simp only [findHit] at h` (the rewrite targets the hypothesis, not the goal, under this toolchain). Statements unchanged. |
| `Aleph/Woland/GradedFactorization.lean` | restored implicit universe binders `{X : Type u} {R : Type v}` on `depthReport_depth_add` (required by `set_option autoImplicit false`). Statement unchanged (`rfl`). |
| `Aleph/Woland/DirectedSystem.lean` | **not vendored**: its `Finite` field is a Mathlib declaration, outside the Init-only vendor set. The bridge it would carry is stated as an obligation (§13). |

Vendored: `0.0.0.0.0.Mark`, `0.0.0.0.1.Relation`, `0.0.0.0.2.Reports`,
`0.0.0.0.3.Obstruction`, `0.0.0.0.4.Refinement`, `0.0.0.0.5.AuthIncompleteness`,
`0.0.0.0.6.TeachingInterface`, `0.2.1.0.0.Collision`, `0.1.5.0.0.ReportCapacity`,
`0.4.0.0.0.CyclePeriod`, `Woland/AdditiveRepair`, `Woland/GradedFactorization`.

---

## 1. Independent mathematical interpretation of Aleph

Stripped of its filing addresses, numbered modules, and narrative, Aleph is a
**witnessed theory of measurement gaps**. Every construction in the corpus is
organized around three maps and one pair:

- a carrier `X` of cases (occasions, histories, potentials, strings,
  preparations, packets, institutional states);
- a **report** `π : X → R` — what some instrument, encoding, evaluator, or
  authority actually delivers;
- a **demand** `ν : X → Q` — the answer that is required;
- a **witness pair** `(a, b)` with `π a = π b` and `ν a ≠ ν b` — proof that
  the report does not supply the demand.

This is not a metaphor imposed from outside. It is the literal content of
`Aleph.Obstruction.O`, `Aleph.Obstruction.Factors`,
`Aleph.Report.Report/Demand`, and it is the running example the corpus
itself transports through every level (the `(x, y)` table in
`atlas/papers/000_anomalon_cosmos/README.md` §4: one two-history pair per
level, shared old report, required split, with the extra `Terms` each level
must supply to separate it). My independent finding is that this table is
not a pedagogical device: **it is the invariant of the whole programme**, and
the corpus systematically under-exploits what it means.

The discipline of the corpus — Rule 0 (find a witnessed obstruction), Rule 1
(remove it with admitted structure), Rule 2 (otherwise construct the minimum
necessary additional structure) — is not prose. It exists as the inductive
type `Aleph.ReportCapacity.EvolutionStep` with constructors
`eliminate | minimalLift | stuck`, complete with a minimality proof
obligation inside `minimalLift`. The corpus therefore already contains its
own generator; what it lacks is the recognition of what the generator
generates (§3, §8).

Two structural commitments organize everything else:

1. **Nothing is free.** Every theorem is stated `Holds On (Terms)`: the
   carrier, the report, the demand, the laws (irreflexivity, equivalence,
   PSD-ness, a field, a cost measure) are supplied, never conjured. The mark
   `<>` generates nothing (`no_two_cases`, `mark_no_witnessed`,
   `bytes_underdetermine_occurrence`, `OWE-05 OPEN`).
2. **Witnesses are data.** `Cert`, `Witnessed`, `DepthCert`,
   `ObstructionSection`, `GluingReceipt` store the obstructing pair as data,
   separate from the proposition that one exists (`ExistsPair`), and the
   corpus is careful that no declaration manufactures a `Cert` from a bare
   existence statement.

---

## 2. The deepest common thread

### 2.1 The theorem the corpus keeps re-proving

**The Descent Theorem (D).** For every report `π : X → R` and demand
`ν : X → Q`:

```
Factors(π, ν)  :⟺  ∃ d : R → Q, ∀ x, d (π x) = ν x
Factors(π, ν)  ⟺  ∀ a b, π a = π b → ν a = ν b        (fiber constancy)
```

with the constructive contrapositive — a witness pair
`O(π, ν, a, b) :⟺ π a = π b ∧ ν a ≠ ν b` blocks every decoder — the
canonical repair `Joint(π, ν) := ⟨π, ν⟩` (through which both factor, and
which every common refinement refines), and the order
`Refines p q :⟺ ker p ⊆ ker q` under which obstruction persists under
coarsening and can be destroyed by refinement.

This one statement, in this exact form, is proved — under different names,
with different carriers — in at least the following places, all read at the
pinned revision:

| # | Instance | Carrier | Declaration |
| --- | --- | --- | --- |
| 1 | General | any | `Aleph.Obstruction.realized_fiber_decode_iff`, `O_blocks_factors` |
| 2 | Authorization | proposals | `AuthorizationIncompleteness.total_authorization_requires_adequacy`, `split_fiber_blocks_total_authorization` (its `Adequate` **is** fiber constancy; its `FactorsThrough` **is** `Factors` — bridged in `AlephSynthesis.auth_incompleteness_is_DOC`) |
| 3 | Discovery bridge | any | `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant` (+ the exact `Nonempty Q` boundary and the empty-demand counterexample) |
| 4 | Observer quotients | any | `Aleph.QuotientDescent.factors_iff_class_constant`, `class_witness_iff`; my Init-only restatement: `AlephSynthesis.Observer.classReport_decode_iff` |
| 5 | Quotient well-definedness | any | `Aleph.push_irrefl_iff_no_collision` (`Push (NeedApart ν) π` irreflexive ⟺ no `O`) |
| 6 | Transformation descent (paper 110) | state spaces | `Aleph.Discovery.TransformationDescent.descend_exists_iff` / `AlephSynthesis`-side `exists_descent_iff_fiber_law` in `FiberDescent` (with the corrected uniqueness characterization `descent_unique_iff`) |
| 7 | Projection obstruction (ANA-008) | any | the registered claim: "a supplied map descends through a supplied report exactly when it carries each report fiber into one report fiber" — i.e. `Factors p (p ∘ T)` |
| 8 | The Monster itinerary | F/U edges | `ROUND_TRIP_CONTRACT.md`: "For demand D : B → Q, a decoder exists iff D is constant on fibres, given FU; decoder = D ∘ U. Equal F reports and unequal D witnesses block every decoder." — with the corpus's own cross-reference: "this is the section-hypothesis form of `Aleph.Discovery.FiberDescent.factors_iff_fiberConstant` … Same law, stronger hypothesis, explicit decoder — not a new owner." |
| 9 | Quantum readout | preparations | `Aleph.QubitReadout.z_obstruction : O zReport xNeed .plus .minus`, `no_z_decoder` |
| 10 | Local–global defects | eval triples | `WitnessedDifference.LggrIDefectKindNormalForm.defect_kind_with_local_factors_through_diagnostic_dashboard` (the (kind, local) invariant descends to the diagnostic quotient) |

The corpus **knows** instances 8 and 3 are the same law (it says so). It does
**not** state that all ten — and the arithmetic ladder below — are one
theorem: the universal property of the quotient by the kernel relation,
`Aleph.Obstruction.ReportKernel` / `RealizedReportFiber`, i.e. the statement
that **the realized-fiber quotient is the universal report through which
every decodable demand factors**.

### 2.2 The dual the corpus also keeps re-proving

**The Exactness Theorem (E).** On the oriented triangle
(`Aleph.CyclePeriod`), with `d0` the edge-difference report on potentials and
`period` the loop sum:

```
(∃ f : C0, d0 f = g)  ⟺  period g = 0
```

This is the *source-side* dual of (D): not "does the demand descend through
the report?" but "does the data lift through the report?" — and its criterion
is not fiber constancy but the vanishing of a cokernel detector. The corpus
instantiates this shape at least in: `exact_iff_period_zero` +
`nonzero_period_not_exact` (triangle cohomology, `twistedOneCochain`);
`Aleph.Arithmetic.Ratio.division_obstruction` (`¬ ∃ x : Int, 2 * x = 1` —
multiplication-by-two is exactly the non-surjective report my separating
witness exploits in §8); the WDP anchored-repair story (the `C⁰` anchor
`f(0)`); and the LGGR global-red circuits (local green everywhere, nonzero
circulation globally).

Accompanying (E) is the **ambiguity theorem**: potentials with equal
differences differ by a constant, so the anchor `f(0)` restores uniqueness
(`AlephSynthesis.d0_eq_iff_const_shift`, `anchor_unique`,
`unanchored_nonunique`; corpus owner of the general anchored-exactness
reading: `Aleph.«0.4.1.12.5.AnchoredCycle»`).

So the corpus repeatedly constructs, without naming it, one two-sided
calculus:

- **right side (decoding)**: kernels, fiber constancy, `O` witnesses,
  refinement repairs (`Joint`), priced repairs (`minimalLift`);
- **left side (integration)**: cokernels, detector vanishing (`period`),
  anchor repairs, exact representatives.

### 2.3 The generator the corpus already contains

`Aleph.ReportCapacity` formalizes Rule 0/1/2 as `EvolutionStep`
(`eliminate | minimalLift k | stuck`) over `Stage`s (a report plus a glyph
budget) and `LawfulLift`s, and proves the arithmetic entry point: at capacity
`n` on `n + 1` cases the counting demand is obstructed by pigeonhole
(`fin_pigeonhole`, `ch03_counting_obstruction_at_stage`) and resolved by a
minimal lift of cost exactly `1` (`ch03_counting_forces_minimal_lift`). The
Woland tower engine operationalizes the same trichotomy as
`discharge / build / enlarge / refuse`.

The arithmetic ladder is the same generator applied to number systems, one
rung at a time — each rung an obstruction witness plus a minimal repair plus
a homomorphic bridge:

| Rung | Obstruction witness (read) | Repair | Bridge |
| --- | --- | --- | --- |
| `Tally` (free unary monoid) | `subtraction_obstruction : ¬ ∃ x, x + 1 = 0` | — | `toNat_ofNat`, `ofNat_toNat` |
| `Nat` subtraction | `nat_sub_witness : 0 ≠ 1 ∧ 0 − 1 = 1 − 1` (an `O` pair: equal report, unequal demand) | `Diff` = retained pairs `pos − neg` (a Grothendieck pair construction) | `same_iff_toInt`, `toInt_add`, `subtraction_obstruction_removed` |
| `Int` division | `division_obstruction : ¬ ∃ x : Int, 2 * x = 1` | `Ratio` = pairs with cross-multiplication kernel | `division_obstruction_removed : same (scaleInt 2 half) (ofInt 1)` |
| Residual retention | `residual_retained`, `exact_iff_no_residual` (`d ∣ n ↔ n % d = 0`) | modulus as the retained residual | `seven_by_two_keeps_residual` |
| Localization | (per `fm/lean/Aleph/README.md`: `BalanceCompletion`, `GaussianIntegers` `ℤ[i]`, `GaussianLocalization` `SnGaussRat`; not read in full — see coverage file) | | `heron_step_residual` (exact algebraic identity, no convergence claim) |

The corpus proves each rung **correct**; it does not prove any rung
**universal** (no Grothendieck-style universal property of `Diff` or `Ratio`
is stated anywhere I read — see §13, obligations).

### 2.4 What the corpus has and has not recognized

Has recognized (documented in-corpus): the transported `(x, y)` pair as the
running example; the identity of the `FiberDescent` law and the
`ROUND_TRIP_CONTRACT` law; several manuscript corrections produced by the
calculus itself (`descent_unique_iff` correcting paper 110's uniqueness
claim; `sufficient_iff_refines` correcting paper 130's stated reason).

Has **not** recognized, and this report contributes:

1. The single universal-property statement behind all ten instances of (D)
   — including the authorization, quantum, and defect-quotient cases.
2. The exact duality between (D) and (E), with the anchor as the
   kernel-side repair and the joint/extension as the cokernel-side repair.
3. That the demand-side calculus is *literally a function of the kernel
   relation alone* (`AlephSynthesis.factors_congr_kernel`,
   `kernelPattern_eq_iff`) — which makes the kernel pattern a **complete
   normal form** for decoding questions, of which
   `Aleph.FiniteReport.canonicalLabels` is the compressed finite form.
4. That the two sides are **not** collapsible into one representation:
   a proved separating witness (`ir1_does_not_determine_ir2`, §8).
5. That the pricing layer is not a third representation but a supplied
   grading whose finite minima are nevertheless kernel-determined
   (`FiberWidth.exists_side_fin_recoverable_iff`, `sideWidth`), so "S(n) is
   the price of a kernel".

---

## 3. The smallest candidate foundational calculus

The smallest calculus from which the statement-level content of the corpus's
obstruction/descent/repair/exactness theory recovers is **five definitions
and six laws**:

**Definitions.**

1. `Report π : X → R` (a map; `Aleph.Report.Report`)
2. `Demand ν : X → Q` (a map; `Aleph.Report.Demand`)
3. `O π ν a b :⟺ π a = π b ∧ ν a ≠ ν b` (`Aleph.Obstruction.O`)
4. `Factors π ν :⟺ ∃ d, d ∘ π = ν` (`Aleph.Obstruction.Factors`)
5. `Joint π ν := ⟨π, ν⟩` (`Aleph.Refinement.Joint`); optionally the observer
   `(X, delta, zero)` with three equivalence laws for the additive side
   (`AlephSynthesis.Observer`; corpus owner `DiffObs`).

**Laws.**

1. `O_blocks_factors` — a witness blocks every decoder (constructive).
2. `realized_fiber_decode_iff` / `factors_iff_fiberConstant` — descent is
   fiber constancy; the realized-fiber quotient is universal.
3. `joint_adequate` + `joint_coarsest` — the joint report is the coarsest
   common refinement (the canonical repair).
4. `exact_iff_period_zero` — lifting through the difference report is
   detector-vanishing (the additive dual), with `anchor_unique` for the
   ambiguity side.
5. `fin_pigeonhole` + `ch03_counting_forces_minimal_lift` — capacity
   obstruction forces the minimal paid repair (the generator's arithmetic
   entry point).
6. `push_irrefl_iff_no_collision` — the quotient well-definedness form
   (obstruction = failure of the pushed relation to stay irreflexive).

Everything else in the corpus — every ANA level, every register — is this
calculus **plus** (i) specific carriers, (ii) specific arithmetic (the
ladder's rungs, the Gaussian integers, the radicals), (iii) specific
supplied laws (equivalences, PSD-ness, fields, cost measures, admissibility
classes), and (iv) pricing. The Lean file `AlephSynthesis.lean` is this
calculus plus the round-trip constructions L/U plus the separating witness
plus the bridges.

---

## 4. The candidate intermediate representations

I tested four hypotheses. The evidence supports **Hypothesis B: two
intrinsic IRs**, related by round trips, with a third *external grading* that
is not an IR of mathematical structure.

### IR-1 — the Kernel/Descent representation

- **Objects represented:** decoding problems `(X, π, ν)` up to kernel
  equivalence (`∀ a b, π a = π b ↔ π' a = π' b`), and the lattice of reports
  over one carrier (`Refines`).
- **Primitive data:** the kernel relation `ker π` (equivalently the kernel
  pattern `kernelPattern`, or its compressed finite form
  `Aleph.FiniteReport.canonicalLabels`).
- **Operations:** decode (`Factors`), refine (`Joint`, `Refines`), push
  (`Push`), the obstruction search (`obstructionIn` in `FiberDescent`; the
  `MssnObstructionDetector` circulation), price a repair (kernel-determined
  in the finite case via `sideWidth`).
- **Laws preserved:** D1/D2 (descent + witness), the refinement order laws,
  persistence under coarsening, destruction by refinement.
- **Distinctions identified:** kernel-equivalent reports (identical decoding
  content — `factors_congr_kernel`).
- **Distinctions retained:** every distinction a demand can require.
- **Reconstructible:** the realized-fiber quotient `U(L(π))` with the same
  decoding content (`UL_factors`); the canonical label word; the joint
  refinement lattice.
- **Not reconstructible:** the report values themselves (only their equality
  pattern), any algebra on values (addition of differences, periods,
  gauges), prices, the difference arithmetic (`LU_not_injective`).
- **Existing Aleph declarations implementing it:**
  `Aleph.Report.Report/Demand`, `Aleph.Obstruction.*`,
  `Aleph.Refinement.*`, `Aleph.Collision.*`,
  `Aleph.ReportCapacity.ReportTask/Resolves`,
  `AuthorizationIncompleteness.*`, `Aleph.FiniteReport.IR` (the serialized
  certificate form with `check_sound`, `normalizedRows_idempotent`),
  `Reasoning.ObserverResolution.canonicalLabels` (not vendored),
  `Aleph.Discovery.FiberDescent.*`.
- **Genuinely missing:** the universal-property statement gathering all of
  these under one theorem (supplied by this report at statement level);
  a decision procedure for "kernel-equivalent up to admissible renaming"
  beyond the listed finite carrier.

### IR-2 — the Difference/Exactness representation

- **Objects represented:** difference observers `(X, delta, zero)` with the
  three equivalence laws; additively, cochains and their periods/gauges.
- **Primitive data:** the difference map `delta : X → X → A`, the zero
  predicate `zero : A → Prop`, the laws; in the additive envelope, the
  abelian structure of `A` and the detector functionals.
- **Operations:** zero-class quotient (`ObsQuotient` /
  `Observer.classReport`), addition of differences, detector evaluation
  (`period`), anchoring, exact/defect classification
  (`DefectKind ∈ {ngd, pgd, zdr}` with `(kind, local) ↔ (kind, global)`
  determination), incremental repair bookkeeping
  (`Woland.AdditiveRepair.replacementDelta` telescoping).
- **Laws preserved:** the quotient descent law (`classReport_decode_iff`,
  corpus owner `factors_iff_class_constant`), the exactness law
  (`exact_iff_period_zero`), the anchor law.
- **Distinctions identified:** zero-equivalent differences; cohomologous
  cochains (same period class).
- **Distinctions retained:** periods, circulations, defect moments, sign
  structure — everything the kernel cannot see.
- **Reconstructible:** the class report (IR-1 content).
- **Not reconstructible from IR-1 (proved):** image membership
  (`ir1_does_not_determine_ir2`).
- **Existing Aleph declarations implementing it:** the `(X, D, Z)` ground of
  Genesis Ch.1–3 (`PointedInitiality`, `OccurrenceSupport`,
  `PrimitiveDifference`, `ZeroEquivalence`, `PrimitiveCore`,
  `DiffInterface` — the latter three read only through registers, see
  coverage), `Aleph.CyclePeriod`, the `0.4.1.x` cochain/gauge family,
  `1.2.0.0.8.ObsDescent` + `0.2.3.1.0.QuotientDescent`,
  `LggrIDefectKindNormalForm` and the LggrI family, `WorldLGGRWitness`.
- **Genuinely missing:** a general (beyond-triangle) exactness theorem in
  the Init-only spine; the sheaf/presheaf gluing general form (WDP's DER-52
  lives in the Mathlib-pinned target); the minimax error floor as a
  quantitative refinement of `O` (metric structure supplied, link to the
  calculus not stated as one theorem).

### The third layer — pricing — is a grading, not an IR

The `(task, allowed reports, comparison class, cost measure)` quadruple,
`LawfulLift`, `HasCapacity`, `Attained`, `SubsetSchedule`, `minimalLift`
measure the *cost* of achieving descent. Changing the cost measure changes
nothing in either IR (kernel-identical reports can carry different prices,
and vice versa), so pricing is not a representation of the objects. What
*is* true — and is the correct way to read S(n) — is that in the finite
case the minimum price is a function of the kernel data plus the supplied
admissibility class (`FiberWidth.exists_side_fin_recoverable_iff`:
a side record into `Fin k` making `q` recoverable from `p` exists iff
`sideWidth p q l ≤ k`). The pricing layer is therefore a
**kernel-determined invariant with supplied units** — the corpus's own
result, not yet read by it as "the price of a kernel".

### Hypotheses A / C / D

- **A (one IR) fails:** proved by the separating witness of §8; collapsing
  IR-2 into IR-1 would hide the additive structure inside an arbitrary host
  predicate — precisely the compression the brief forbids.
- **C (three IRs) is not supported:** pricing fails the representation test
  above; no third family of operations resisted assignment to IR-1, IR-2,
  or the grading in anything I read.
- **D (no compression) is too strong:** §7 exhibits real, verified
  statement-level unification across at least ten families.

---

## 5. Exact relationships among the IRs

Let `L` send a report `π` to the pair-difference observer
`(delta := ⟨π, π⟩, zero := equality)` and `U` send an observer to its class
report `X → X/(zero ∘ delta)`. Then:

1. **`U ∘ L` preserves the decoding problem exactly:**
   `AlephSynthesis.UL_factors` — `Factors π ν ↔ Factors (U(L(π))) ν` (given
   `Nonempty Q`; the choice-free kernel form is
   `Observer.ofReport_zeroRel` + `classReport_decode_iff`). The round trip
   `F ∘ L` of the brief's §9, at the level of what survives: **all demands
   survive; the report values do not.**
2. **`L ∘ U` preserves the decoding problem and forgets the arithmetic:**
   `LU_same_decode` (same zero relation ⇒ same class-report problems) and
   `LU_not_injective` (`obsId` vs `obsDouble`: same zero relation, different
   `delta`). The round trip `L ∘ U`: **the quotient survives; the difference
   arithmetic does not.**
3. **Non-collapse:** `ir1_does_not_determine_ir2` — kernel-identical
   reports with divergent lifting. There is no translation, forgetful map,
   quotient, or universal construction in either direction that carries
   IR-2 into IR-1; the additive structure is not a refinement of kernel
   data but an enrichment of a different kind (left lifting vs right
   factorization). I explicitly do **not** claim an adjunction: the correct
   statement is the two round-trip theorems plus the separating witness.
4. **Reconstruction uniqueness:** within IR-1, a report is reconstructible
   up to kernel equivalence exactly (the pattern is a complete invariant,
   `kernelPattern_eq_iff`); the corpus's corrected uniqueness theorem for
   descended maps (`descent_unique_iff : UniqueDescent ↔ Surjective p ∨
   Subsingleton M`) gives the uniqueness boundary on the other side.
5. **When extra commitments are necessary:** decoding off the realized image
   requires `Nonempty Q` (or classical choice, or the `FU` surjectivity of
   the round-trip contract); quotienting requires the three equivalence
   laws (`g3_not_transitive` shows nearness without transitivity refuses
   the quotient); anchoring requires the anchor value; pricing requires the
   cost measure and admissibility class; the additive envelope requires the
   abelian structure.

---

## 6. Map from the existing families into the IRs

"(X, π, ν)" names the carrier, the report, and the demand that realize the
family's core obstruction; "residue" is what remains after the calculus is
factored out.

| Family | `(X, π, ν)` | Witness / law | Residue (genuinely extra) |
| --- | --- | --- | --- |
| ANA-000 Pre-Genesis | `Occasion`, one-valued `pi`, `keepCase` | `occasion_obstruction` | the **license**: `Licensed`/`UniqueFibers`, `receive_exact` bytes, `OWE-05` open (host semantics) |
| ANA-001 S(n) | `Fin (n+1)`, stage `rep`, `id` | `ch03_counting_obstruction_at_stage`, `fin_pigeonhole`, `minimalLift 1` | glyph accounting (`LawfulLift`), capacity class, `HasCapacity` |
| Arithmetic ladder | `Nat`/`Int`; truncated subtraction / doubling as reports; identity as demand | `nat_sub_witness`, `division_obstruction` | the rungs' substance (`Diff` pairs, `Ratio` cross-multiplication, `ℤ[i]`, localization); rung universality unproved |
| ANA-002 MSS-N | strings/histories; depth-`T` observation tree; depth-`T+1` distinction | horizon separation; `MssnObstructionDetector` = the `obstructionIn` search | EBNF alphabets/starts, the 101-row atlas, `MSS-2 ≠ S(2)` (REFUTED identifications), one-copy disturbance |
| ANA-003 Genesis | histories; `Report::Forgotten`; `ProtectedQuestion::HasDatum` | collision + gluing witnesses | `(X, D, Z)` ground with **supplied** equivalence laws (`g3_not_transitive`), multi-window gluing, signed Bell, auth triad (deferred chapters, HISTORICAL per crosswalk) |
| ANA-004 WDP | `C⁰` cochains; unanchored `C¹` differences; `Task::ValueAtZero` | `period` = the detector; anchor `f(0)` = the repair | presheaf gluing (DER-52, Mathlib target), `Layer8Fda` firewall, replay certificates |
| ANA-005 LGGR | chord/path configurations; local-green checks; global repair identity | defect kinds `ngd/pgd/zdr`, `(kind, local) ↔ (kind, global)` | completion-relative obstructions, `Δ_E` moments, minimax error floors (metric structure) |
| ANA-006 COGOPS | institutional states; public score; warrant status | darkening pairs = `O` instances | bounded execution receipts, embedded observers, probe oracles |
| ANA-007 finite obstruction calculus | finite records; the finite check; action licensing | evidence settles, action open — the demand is **split** | `Xi` dual witnesses, `SignedRadical` exactness, PSD/rank/idempotence explicitly *not* claimed |
| ANA-008 projection obstruction | any `X`; supplied `p`; `p ∘ T` (or a second map `q`) | descent ⟺ fiber preservation (= `Factors p (p ∘ T)`) | nothing beyond the calculus at statement level — this band *is* IR-1's theorem |
| Quantum readout | `{plus, minus}`; `zReport`; `xNeed` | `z_obstruction`, `no_z_decoder`, `one_query` cost 1, `classical_rival` | `Mat2Rat`, `valid` (symmetric + trace 1 + PSD), the Born trace formula — **all supplied** |
| Woland | directed systems of finite `(report, demand)`s | `ObstructionSection` = compatible `O`-sections (sheaf form); tower moves `discharge/build/enlarge/refuse` | runtime protocol, rosters, replay binding (engineering) |
| БОЛЬШАЯ ШТУКА | the 17 F/U edges | each edge a report; `FU` coverage, `UF` reconstruction; the rivals at dimension 196884 | the selection obstruction: the listed algebra constraints do not determine the Monster (§8) |
| IR/NF | finite tables | `canonicalLabels_eq_iff`, `check_sound`, `normalizedRows_idempotent`; `scalar_max_fails_quotient_descent_witness_is_O` (max under deletion, per `fm/lean/Aleph/README.md`) | serialization format, certificate fields |

---

## 7. Verified reconstruction and equivalence theorems

All of the following are proved and machine-checked in `AlephSynthesis.lean`
against the vendored owners (receipt in `BUILD_RECEIPT.txt`; footprints in
the file's audit block):

1. `factors_iff_fiberConstant`, `no_O_iff_fiberConstant` — the descent
   theorem restated and re-proved (owners: `realized_fiber_decode_iff`,
   `FiberDescent`).
2. `kernelPattern_eq_iff` — the kernel pattern is a complete invariant of
   the kernel relation (**new**; the compressed form is the corpus's
   `canonicalLabels_eq_iff`).
3. `factors_congr_kernel` — the demand-side calculus is a function of the
   kernel relation alone (**new**).
4. `joint_repair`, `joint_coarsest`, `postprocess_coarsens`,
   `obstruction_persists_coarsening` — the repair and order laws (owners:
   `joint_adequate`, `joint_least`, `FiberDescent.refines_*`).
5. `Observer.classReport_decode_iff` — observer-quotient descent (owner:
   `QuotientDescent.factors_iff_class_constant`, statement-level).
6. `UL_factors`, `LU_same_decode`, `LU_not_injective` — the two round trips
   and the non-injectivity of `L ∘ U` (**new**).
7. `d0_d0twice_same_kernel`, `d0_d0twice_same_demand_content`,
   `witnessG_lifts_through_d0`, `witnessG_not_through_d0twice`,
   `ir1_does_not_determine_ir2` — the separating witness between the IRs
   (**new**; see §8).
8. `lifts_iff_period_zero` — the exactness criterion as the source-side
   lifting criterion (owner: `CyclePeriod.exact_iff_period_zero`).
9. `d0_eq_iff_const_shift`, `anchor_unique`, `unanchored_nonunique` — the
   ambiguity/anchor pair for the triangle (corpus owner:
   `0.4.1.12.5.AnchoredCycle`, statement-level).
10. Bridges: `auth_incompleteness_is_DOC` (their theorem is `O_blocks_factors`
    at `Bool`), `auth_adequate_is_fiberConstant` (definitional),
    `resolves_is_fiberConstant` (definitional), `capacity_obstruction_is_O`,
    `ch03_counting_gives_O`, `teaching_obstruction_is_O`,
    `quotient_welldefined_iff_no_O`, `woland_depthCert_is_O`.
11. `free_or_paid` — the generator dichotomy at the unpriced level: for any
    `(π, ν)`, either the demand already decodes, or an obstruction pair
    exists (**new** as a dichotomy; the priced trichotomy is
    `EvolutionStep`).

---

## 8. Separating counterexamples

1. **The IR separator (new, proved).** `d0` and `d0twice := 2 · d0` on the
   triangle have the same kernel relation — the same decoding problems for
   every demand — yet `witnessG = d0 liftF` (edge values `1, 1, −2`) lifts
   through `d0` and not through `d0twice` (parity detector). The kernel
   calculus cannot see the difference; the additive layer can. This is the
   mathematical reason the corpus needs two representations, and it is the
   same mechanism as the corpus's own `division_obstruction` (`2 · _` not
   surjective on `Int`) — the ladder's division rung *is* the separating
   phenomenon, unrecognized as such.
2. **`L ∘ U` collapses arithmetic (new, proved).** `obsId` vs `obsDouble`
   (differences `δ` and `2δ` on `Bool`): identical zero relations, hence
   identical class-report problems, different difference values.
3. **The decoding boundary (corpus-owned).**
   `FiberDescent.fiberConstant_not_factors_empty_demand`: fiber constancy
   without `Nonempty Q` does not give a decoder (`Unit → Empty` missing);
   dually `empty_source_no_pair ∧ empty_source_no_factors` — absence of a
   witness does not build a decoder.
4. **Not every witnessed relation is an obstruction (corpus-owned).**
   `Aleph.Obstruction.directed_not_obstruction_relation`.
5. **Refused identifications (corpus-owned, crosswalk REFUTED).**
   `MSS-2 ≠ S(2)`; the Postnikov `S(n)`-tower identification; the rejected
   `SnCarrier` formula.
6. **The Monster is not selected (corpus-owned, БС).** At dimension 196884
   the spin factor `J_m` (commutative, unital, nonassociative,
   nondegenerate associating form, fixed line `K·1`, faithful irreducible
   complement) has infinite automorphism group, and the corrected rival
   `*_2` on `E = Ke ⊕ W` has full automorphism group exactly `S_n` —
   finite, but not the Monster. Finiteness, irreducibility, dimension,
   form, unit, and nonassociativity together do not determine the Griess
   algebra; a further demand (fusion law / selecting data) must be supplied.
   This is the corpus's own adversarial reconstruction, and it is the
   correct answer.
7. **The quantum shape is classical (corpus-owned).**
   `QubitReadout.classical_rival`: a hidden-bit box produces the same `O`
   obstruction as the qubit pair. The obstruction *pattern* does not carry
   quantum content; the substance is in the supplied matrices and the
   supplied probability functional.
8. **Repair price is not always one bit (corpus-owned).**
   `FiberDescent.one_bit_side_insufficient`: no single `Bool` side record
   repairs the constant report on a three-element carrier with identity
   demand.
9. **Uniqueness corrections (corpus-owned).** `descent_unique_empty_unit`
   refutes paper 110's uniqueness claim as stated;
   `sufficient_not_constant_within_answer_classes` corrects paper 130's
   stated reason. The calculus corrects its own manuscripts.

---

## 9. Irreducible mathematical commitments

The following are supplied, not derived, and the synthesis cannot eliminate
them (each is witnessed by a corpus theorem that fails without it):

1. **The pair `(π, ν)` itself.** A carrier with a report and a demand is
   data. `OWE-05` is open precisely because nothing constructs
   `(X, report, UniqueFibers)` from the mark bytes.
2. **The decoding boundary.** Extending a decoder off the realized image
   needs `Nonempty Q`, classical choice, or the round-trip contract's `FU`
   surjectivity. This is not a technicality; it is the exact line between
   "the demand descends" and "a total decoder exists".
3. **The equivalence laws.** Quotients need reflexivity, symmetry,
   transitivity as *supplied* laws (`ZeroEquivalence` is a separate module;
   `g3_not_transitive` exhibits purchased nearness that refuses the
   quotient; `sameAt_need_not_be_reflexive`, `sameness_does_not_yield_equality`).
4. **The additive envelope.** `period`, gauges, defect moments, and every
   exactness statement need the arithmetic of the value carrier (`Int`,
   `Rat`, `ℤ[i]`) — the separating witness of §8(1) proves this is not
   kernel-derivable.
5. **The ladder rungs' substance.** `Diff` and `Ratio` are *constructed*
   and proved correct, but no rung is proved *universal* (minimal among all
   repairs). Each rung's universality is an open obligation (§13).
6. **Pricing units.** The cost measure and the admissibility class
   (`ExtensionClass.Admissible` is a supplied predicate) are external; only
   the *minima* are then kernel-determined.
7. **Authorization terms.** Evidence reports never license actions: the
   finite obstruction calculus keeps them apart by design
   (`certifyGluing_authority_none`, `Layer8Fda`, the 160-band firewall).
   This separation is a commitment, not a theorem.
8. **Physical terms.** Symmetric trace-one PSD matrices, the Born trace
   formula, the field of the local calculus, the ordered field of analysis
   — all `Terms`.
9. **Isomorphism-level equality.** The round-trip contract: "Equality up
   to isomorphism requires a declared equivalence, not mere record
   equality"; `FU`/`UF` must be proved per edge; `R5 → R6` (dimension to
   character) is not even a forgetful map.

## 10. Host-metatheory debt

Lean supplies: type theory, universes, `Prop`, equality, `Unit`/`Empty`,
`Nat`/`Int`/`Rat` (themselves quotient constructions — hence the
`Quot.sound` footprints), `List`, `Fin`, `Quotient`, `decide`, `propext`,
and (at the documented boundary theorems only) `Classical.choice`. The
corpus's `#print axioms` discipline makes this debt legible theorem by
theorem; my build receipt does the same for the synthesis.

Which *mathematical* results depend on which *supplied host* structures —
the separation the brief asks for:

| Result class | Host structure actually used |
| --- | --- |
| `O`, `Factors`, `O_blocks_factors`, joint laws, refinement laws | none beyond functions and equality (axiom-free in the audit) |
| quotient descent (`realized_fiber_decode_iff`, `classReport_decode_iff`) | `Quotient` + `Quot.sound` |
| decoder extension (`factors_of_fiberConstant`, `free_or_paid`) | `Classical.choice` at the `Nonempty Q` boundary |
| exactness/period, arithmetic rungs | `Int`/`Rat` arithmetic (`omega`-provable linear facts) |
| kernel pattern normal form | `DecidableEq R` (decidability of the report codomain) |
| quantum readout | supplied `Mat2Rat` + `valid` (PSD) — the entire probabilistic content is a `Term` |

The mark-vs-host separation is already enforced by the corpus and survives
the synthesis unchanged: `presentation_not_empty_carrier` (the inhabited
one-token presentation is not the empty carrier), `nothing_required`,
`no_witness`, and the open `OWE-05` keep the initial inscription opaque. The
synthesis adds one precision: **an opaque initial inscription and an
inhabited host type are kept distinct by exactly the declarations above;
nothing in the descent calculus erases the distinction.**

## 11. The actual extent of mathematical and physical unification

**Mathematically unified (verified):** the statement-level content of the
obstruction/descent/repair pattern across ANA-000 through ANA-008, the
authorization core, the quantum readout's incompatibility theorem, the
projection-obstruction band, the Woland kernels, and the round-trip
contract — one calculus, bridged, with the corpus's own claim IDs mapped
(`THEOREM_CROSSWALK.tsv`). The generator discipline (`EvolutionStep` /
tower moves) is the same trichotomy everywhere it appears.

**Mathematically not unified (with the exact obstruction):**

- the additive substance beyond statement shape — obstructed by the
  separating witness (§8.1); this is a *theorem about* the limits of the
  unification, not a gap in it;
- rung universality of the arithmetic ladder — obstructed by missing
  universal-property statements (nothing in what I read states that `Diff`
  or `Ratio` is initial among repairs);
- sheaf/presheaf gluing in general form — parked by the corpus itself in
  the Mathlib-pinned target;
- LGGR error floors as a quantitative `O` — the metric structure is
  supplied and the link is not stated as one theorem.

**Physically:** the corpus derives the *information-limit shape* of
measurement (two noncommuting readouts have no joint decoder — an `O`), the
finite probability bookkeeping (`DensityLift.trace_one`), and discrete
gauge/holonomy content (`period`, Ising-ring purity at `θ = π/8`, spin
readings). It does **not** derive quantum mechanics: `classical_rival`
proves the obstruction shape is classical; the Hilbert-space substance
(matrices, PSD, the Born formula) is supplied as `Terms`; and the corpus's
own "Downstream Parking Lot" (continuum completions, `R_Cauchy`, `C`,
Hilbert-space QM / Born selection, Regge gravity, analytic zeta/RH routes)
is explicitly outside the core foundations. A finite model matching a
mathematical feature of QM is not a quantum theory, and the corpus says so.

**Verdict:** Aleph contains a genuine unified theory of **descent limits**
— what any report-bearing system cannot recover, what repairing it costs,
and what the repair's universal form is — and a partially unified theory of
**integration** (the additive dual). It does not contain a theory of
everything, and the reasons are now precise: the additive substance and the
physical terms are irreducibly supplied (§9), and the exceptional-structure
selection fails by explicit countermodel (§8.6).

## 12. Compression measurements

Shared spine (this package): **2,271 lines** (1,713 vendored core + 558
synthesis), 104 audited declarations. The corpus-side families whose
*statement-level* content the spine recovers, with their sizes at the pinned
revision:

| Family | Size (bytes) | Spine recovery |
| --- | --- | --- |
| `0.0.0.0.x` core (7 modules) | ~48 KB | complete (they *are* the spine) |
| `0.2.1.0.0.Collision` | 4.0 KB | complete (quoted in spine) |
| `0.0.0.0.5.AuthIncompleteness` | 5.0 KB | complete (bridged: `auth_incompleteness_is_DOC`) |
| `0.1.5.0.0.ReportCapacity` (capacity core) | 15.0 KB | statements complete; pigeonhole machinery retained |
| `0.4.0.0.0.CyclePeriod` | 3.6 KB | complete (the additive dual instance) |
| `Discovery/FiberDescent` | 27.4 KB | statements ≈ fully (owners cited; not vendored) |
| `0.2.3.1.0.QuotientDescent` | 2.3 KB | statement-level (owner cited) |
| `0.5.0.0.0.QubitReadout` (obstruction half) | 5.2 KB | obstruction + pricing complete; matrix half is residue |
| Woland kernels | 4.7 KB | complete |

Families **not** compressed by the calculus (honest accounting): the
arithmetic substance (`GaussianLocalization` 83 KB, `BalanceCompletion`
64 KB, `FiniteArithmeticReadouts` 68 KB), the defect/streaming substance
(`LggrVIII` 430 KB, `WitnessedPackageComposition` 461 KB,
`TransitionAlphabet` 79 KB, `ObstructionReadings` 68 KB,
`ResidueRefinement` 164 KB, `RungIso` 102 KB), the institutional/source
studies (`0.2.4.x`, `0.3.x`, `0.8.5.x`: several 10–50 KB each), and the
paper estates (ANA-004: 2,726 files; ANA-006: 1,657 files; ANA-005: 370;
ANA-002: 353; ANA-003: 387; ANA-001: 175; counts from the corpus's own
register). These carry the domain residuals of the formula in the brief:
shared primitive structure + residuals + translation + reconstruction +
verification evidence. The measured claim is therefore:

> **The descent/exactness/generator statement layer of the corpus —
> spread over at least fifteen modules and ten vocabularies — compresses
> to six laws; the arithmetic, defect, institutional, and protocol
> substance does not compress, and the separating witness of §8 proves
> that at least part of it cannot.**

Held-out test (registered before reading; the named files were **not**
read in this investigation): (a) `0.4.2.3.x` SignedCut family — predicted
to be additive-layer (IR-2) combinatorics, kernel-invisible, with the
"formal cosine coefficient gap 32" as arithmetic residue; (b)
`0.4.5.0.7x–8x` Twentysecond/Twentythird family — predicted to instantiate
the priced-repair calculus (their `Same` declarations as kernel-equivalence
certificates, their `Cost` declarations as `minimalLift` instances); (c)
Woland tower runtime v008–v010 — predicted to be the generator discipline
operationally. Each prediction is falsifiable by reading those files.

## 13. Unresolved mathematical obligations

Bridge obligations from the synthesis to non-vendored owners (each is a
one-file port plus a `sorry`-free proof; statements already matched):

1. `kernelPattern_eq_iff` ↔ `Reasoning.ObserverResolution.canonicalLabels` /
   `Aleph.FiniteReport.canonicalLabels_eq_iff` — prove the label word is
   the compressed kernel pattern (the compression equivalence).
2. `Observer` ↔ `DiffObs`/`ObsQuotient` (`1.2.0.0.8.ObsDescent`) —
   statement-level identical; needs the vendored interface extended.
3. `UL_factors`/`LU_*` ↔ `ZeroEquivalence.unaryFactor_unique` /
   `invariantFactor_exists_iff_invariantCongruent` — compose the round
   trips with the corpus's factor-uniqueness owners.
4. `d0_eq_iff_const_shift`/`anchor_unique` ↔ `0.4.1.12.5.AnchoredCycle` —
   the triangle instance of anchored exactness.
5. Woland `DirectedSystem` (Mathlib `Finite`) — the section-level bridge
   `NontrivialSection σ → ∃ i, ExistsPair (report i) (demand i)`.
6. `free_or_paid` ↔ `EvolutionStep` — price the dichotomy: show the
   `eliminate`/`minimalLift`/`stuck` constructors are exhaustive *given*
   the admissibility class (currently the trichotomy is data, not a
   theorem).

Genuinely missing mathematics (not bridges):

7. **Rung universality**: state and prove the universal property of `Diff`
   (any monoid hom from `Tally` into a group factors uniquely) and of
   `Ratio` (the localization universal property). Nothing I read states
   these; without them the ladder is a sequence of correct constructions,
   not a *generated* arithmetic.
8. **General exactness**: an Init-only `exact_iff_period_zero` for an
   arbitrary supplied finite complex (the corpus has the triangle and the
   Mathlib-pinned H¹ theory).
9. **The quantitative `O`**: one theorem linking minimax error floors and
   `Δ_E` moments to the `O` calculus (the metric `Terms` are present, the
   link is not).
10. **Selection for the Monster**: a demand that separates the Griess
    package from the `S_n` rival of §8(6) — the round-trip contract states
    this is owed; no such demand exists in what I read.
11. The corpus's own open frontier, unchanged by this investigation:
    `OWE-05`, `Q-01..Q-07`, `GCA-C8-06`, `GEN-WDP-O01..O05`, `TFQ-0514`,
    the `Layer8Fda` external-grant verifier, `SameReportTree` port,
    licensed depth `D = 0`.

## 14. Final judgment

**What have you actually built?** A witnessed, priced, host-debt-explicit
theory of measurement gaps: a measurement theory (reports, demands,
obstructions, decoders), an arithmetic generated rung-by-rung by repairing
obstruction witnesses, a local–global calculus (exactness, periods,
anchoring, gluing), an authorization calculus (evidence never licenses
action), and a normal-form theory (kernels and defect kinds) — five faces
of one discipline that this report identifies as the descent/exactness
calculus with its generator.

**Is there one thread from the first admission through arithmetic,
algebra, quantum mechanics, information, observation, and the limits of
knowledge?** Yes at the level of *form*: every one of those stations
instantiates the descent theorem, its witness, its repair, or its dual —
verified by bridges for the stations I read. No at the level of
*substance*: the arithmetic of the rungs, the matrices of the quantum
layer, and the exceptional structures of the frontier are supplied, and
§8 proves part of that supply is irreducible.

**One IR or two?** Two: the kernel/descent IR and the difference/exactness
IR, related by the round trips `U∘L` (identity on decoding content) and
`L∘U` (identity on class problems, forgetful on arithmetic), and provably
not collapsible. Pricing is a supplied grading whose finite minima are
kernel-determined — the right reading of S(n) is "the price of a kernel".

**What theorem have you repeatedly proved without recognizing it?** The
universal property of the kernel quotient: *a demand factors through a
report iff it is constant on the report's fibers* — ten vocabularies, one
statement. And its dual: *data lifts through a difference report iff its
detector vanishes*.

**What structure have you repeatedly constructed without recognizing it?**
The kernel quotient itself (report fibers, zero classes, canonical labels,
defect quotients — four constructions of one object), and the joint
refinement as the universal repair.

**What are we still supplying that we believe we have derived?** The
decoding boundary (`Nonempty Q`/choice/`FU`), the equivalence laws, the
additive envelope, the ladder rungs' universality, the physical terms
(PSD, Born), the admissibility classes and cost measures, and the
isomorphism-level equivalences of the F/U chain.

**Can the system be reconstructed from substantially less?** Its
statement layer, yes — six laws (§3), now machine-checked with bridges.
Its substance, no — and the separating witness converts that "no" from a
judgment into a theorem.

**Is there a theory of everything latent in these files?** There is a
theory of the *limits of every theory of observation* latent in these
files, and this report recovers its spine. There is not a physical theory
of everything, and the corpus's own countermodels (the classical rival, the
`S_n` algebra at 196884) are the mathematical reasons why not.

---

## Appendix — The final compression challenge

**A. A complete mathematical monograph.** This report, with
`SOURCE_COVERAGE.tsv` and `THEOREM_CROSSWALK.tsv`.

**B. A compact canonical Lean implementation.** `AlephSynthesis.lean`
(558 lines) + the vendored core (1,713 lines): definitions `O`, `Factors`,
`Joint`, `Refines`, `Observer`; laws `O_blocks_factors`,
`factors_iff_fiberConstant`, `joint_coarsest`, `classReport_decode_iff`,
`exact_iff_period_zero` (+ anchor), `fin_pigeonhole` → `minimalLift 1`;
round trips `UL_factors`, `LU_same_decode`; separator
`ir1_does_not_determine_ir2`; bridges to seven owners.

**C. A ten-page mathematical spine.**
1. Carriers, reports, demands; the mark and the empty carrier (host debt
   declared).
2. `O` and `Factors`; the descent theorem; the witness and the decoder
   boundary.
3. The kernel relation; kernel-determinedness of decoding; the kernel
   pattern as complete normal form; canonical labels.
4. Refinement: `Refines`, `Joint` as coarsest common refinement;
   persistence under coarsening; destruction by refinement.
5. Pricing: stages, lawful lifts, capacity, pigeonhole, `minimalLift`;
   side-width as the kernel-determined price.
6. The generator: `EvolutionStep`; the arithmetic ladder as repeated
   obstruction-and-minimal-repair; rung bridges; rung universality open.
7. The additive dual: observers, zero classes, the class report;
   exactness by detector vanishing; anchors; the round trips.
8. Separation: `d0` vs `2·d0`; why two IRs; what each cannot see.
9. Local–global: local checks as relativized fiber constancy; circuits and
   periods; defect kinds; error floors as quantitative residue.
10. Authorization and the frontier: evidence/action separation; the F/U
    contract; the Monster countermodels; what remains supplied.

**D. A one-page mathematical spine.** For every report `π` and demand `ν`:
`ν` decodes through `π` iff `ν` is constant on `π`-fibers; a witness pair
blocks every decoder; `⟨π, ν⟩` is the universal repair; the price of the
repair is a kernel-determined minimum; dually, data lifts through a
difference report iff its detector (period) vanishes, uniquely after
anchoring; the two sides are provably not one calculus; everything else —
arithmetic rungs, quantum matrices, exceptional algebras, authority — is
supplied `Terms` the calculus can price but not produce.

**E. The smallest collection from which the previous descriptions
recover.** Five definitions — `Report`, `Demand`, `O`, `Factors`, `Joint` —
and six laws:

1. `O_blocks_factors` (witness blocks decoder)
2. `factors_iff_fiberConstant` (descent = fiber constancy)
3. `joint_coarsest` (universal repair)
4. `exact_iff_period_zero` (dual: lifting = detector vanishing)
5. `anchor_unique` (ambiguity killed by anchor)
6. `fin_pigeonhole` → `minimalLift 1` (capacity forces the priced repair)

plus one non-law: the **separating witness** (`d0` vs `2·d0`), which is the
obstruction that prevents step E from recovering the additive substance of
steps A–D. The last compression step is therefore possible *for the
descent-exactness theory itself* and impossible *beyond it*, for a proved
reason — which is, we believe, the exact shape of the answer the corpus has
been assembling all along.

---

*Deliverables in this package: `ALEPH_SYNTHESIS.md`, `AlephSynthesis.lean`,
vendored `Aleph/` core (12 modules + subset root), `lean-toolchain`,
`lakefile.lean`, `BUILD_RECEIPT.txt`, `SOURCE_COVERAGE.tsv`,
`THEOREM_CROSSWALK.tsv`. Rebuild: `lake build` under Lean 4.33.0.*

