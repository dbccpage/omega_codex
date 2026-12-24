# БОЛЬШАЯ ШТУКА

## Lift. Forget.
### An Aleph Construction of the Monster

**Atlas location:** `atlas/papers/999_frontier/001_big_thing` in `dbccpage/omega_codex`
**AuthorityEffect:** `None`
**Status:** Partial construction with exact boundary. The upward genesis
from Aleph commitments and the downward forgetful analysis of the Monster
meet at a selection obstruction on explicitly named constraints. See [ROUND_TRIP_CONTRACT.md](ROUND_TRIP_CONTRACT.md). The Monster construction
is **not** declared complete. No step in this paper, alone or in
combination, selects the Monster from the Aleph commitments as they stand.
**Poster:** Jeremy's poem poster (PNG, 1122×1402, sha256
`9387dbad0c01303570ce95d8b161e67d6c0ec62a4583c25c071d9b5ec4b74746`) is
**not** included in this commit: the snapshot-push route is UTF-8-only
and no verified binary-capable route was used. It remains at
`~/workspace/user/media_library/image/image.png` locally, identified
exactly by the hash above, for Jeremy to add by a binary route. Its
omission is fenced here and in the PR body, not silent.

> The poem is an itinerary, not a proof. Permitted to fail; not permitted
> to conceal the failure point.

This document is both the paper and the exactly-one accompanying report
(assignment §14 items 1–10, §13 below). Companion files in this
directory: `AlephMonster/` (standalone core-only Lean project, §13
Item 8), `finite_witness.py` (exact controls), `claim_ledger.tsv`
(52-row ledger), `README.md` (entry point). Canonical-owner recovery
against main `131ebb8b11a01ed922623ac9544f89ec7d448de7` is §2.1.

### Evidence classes

Every claim carries one of four evidence classes. Classes are never
merged, and checking a reported answer is not checking the construction
that establishes it.

| Class | Meaning |
|---|---|
| `KERNEL` | Kernel-checked in Lean 4 (v4.35.0, standard core only, no Mathlib, no `sorry`/`admit`/custom axioms) in `AlephMonster/`. Theorem names cited inline; axiom audit §13 Item 8. |
| `FINITE` | Finite verification over an explicitly bounded domain, exact integer/rational arithmetic (`finite_witness.py`, 44/44 PASS; classes split in Item 8). Sampled-with-fence controls are labelled as such and are not proofs over `ℚ²`. |
| `ARITH` | Arithmetic sanity check: recomputation of a stated numeric identity. Does not verify the construction behind the numbers. |
| `SUPPLIED` | External theorem or value taken from the literature, not recomputed here. Author/year/title-level citation only. |

Exact integers and rationals throughout exact checks. No floating-point
arithmetic occurs in any exact check or certificate. Analytic objects
(convergence, `exp`, `j`, characters as functions) are `Terms`: priced
imports, kept separate from finite-checkable statements. `dynamics`,
`hamilton_jacobi`, and matrix commutators are not used and not conflated.

### Claim discipline

Each substantive claim states, explicitly or by the section template:

- `holds_on` (Terms): the imported structure the claim depends on;
- domain / codomain / regularity;
- one boundary check (a case where the claim fails, degenerates, or
  changes meaning);
- what the claim does **not** establish.

Relationship status and verification status are separate columns
throughout. A proposed relationship (e.g. "this line is the invariant
unit") is not its verification.

---

## 1. Poem audit

The poem, line by line. Classification vocabulary:

- **consequence** — follows from previously admitted commitments by a
  stated derivation;
- **forgetful operation** — a projection `F` discarding structure;
- **conditional construction** — constructible *if* named extra
  commitments are admitted;
- **unjustified / SUPPLIED** — asserted without derivation from Aleph
  commitments; true (if true) by external theorem or by fiat.

| # | Line | Classification | Relationship (proposed) | Verification status |
|---|---|---|---|---|
| P1 | `M ≅ Aut_VOA(V♮)` | unjustified / SUPPLIED | Monster identified as VOA automorphism group | External theorem (FLM; Borcherds). Not derived upward. |
| P2 | `Tr(q^{L0-1}) = j - 744` | unjustified / SUPPLIED | Graded trace equals shifted `j` | External (FLM construction + Borcherds / Conway–Norton). Analytic Term. |
| P3 | `j = q^{-1} + 744 + 196884q + ...` | SUPPLIED definition/expansion | Fourier expansion of modular `j` | Classical; coefficients SUPPLIED, not recomputed beyond `ARITH` transcription. |
| P4 | `196884 = 196883 + 1` | consequence (`ARITH`) | Integer identity | Recomputed exactly. Establishes nothing about representations. |
| P5 | `G^M = ℂ1_G` | conditional construction | Fixed subspace of Griess algebra `G` is scalar line | Consequence *given* unitality + automorphism hypotheses (§8); irreducibility of complement is SUPPLIED. |
| P6 | `exp(iπ1_G) + 1_G = 0_G` | conditional construction | Euler identity transported to scalar line | Consequence given admitted `ℂ`, `exp` on `ℂ`, unital algebra (§7). `ℂ` not derived. |
| P7 | `e^{iπ} + 1 = 0` | SUPPLIED analytic identity | Euler identity in `ℂ` | Classical analysis Term; finite residue isolated in §7. |
| P8 | `A = -1 ≠ B = 1` | conditional construction | Two distinct scalar values | Requires admitted ring with `1 ≠ -1` (char ≠ 2). Not available pre-scalars. |
| P9 | `¬S(α, C(A,B))` | conditional construction | A report `α` fails sameness against comparison `C(A,B)` | Requires definitions of `S`, `C`, report type (§3, steps 2–4). |
| P10 | `C(A,B)` | conditional construction | Comparison operation on two presentations | Admitted operation, not forced; inequivalent `C` exist (§3). |
| P11 | `⟨A,B⟩` | conditional construction | Substructure generated by `{A,B}` | Requires generation notion + ambient structure (§6). |
| P12 | `⟨A⟩` | conditional construction | Substructure generated by `{A}` | As P11; depends on generation rules admitted. |
| P13 | `⟨∅⟩_(ℂ,1)` | conditional construction | Empty generation in unital `ℂ`-algebra | Equals `ℂ·1` under unital-subalgebra generation; other notions give other minima (§6). |
| P14 | `ℂ1_G` | conditional construction | Scalar line spanned by Griess unit | Requires admitted `ℂ`-algebra `G` with unit `1_G`. |
| P15 | "unit never among generators / price of admission" | interpretation | Slogan for §6 | Not a theorem. True only relative to a generation notion that excludes the unit from generators while adjoining it by rule; false under nonunital generation, where `⟨∅⟩ = {0}`. |

**Boundary check.** P4 is the only unconditional consequence, and it is
`ARITH`-only: `196883 + 1 = 196884` in `ℤ`. It does not establish that
`196883` is a representation dimension, that `1` is a trivial-representation
dimension, or that any decomposition exists. Reading P4 as moonshine is
the canonical overclaim this paper refuses.

**What the audit does not establish.** That the poem's order is a
derivation order. It is reverse: P1–P3 are the most imported lines,
P13–P15 the least. The poem reads downward (forgetting) while posing as
upward (lifting). §§3–4 separate the two directions.

---

## 2. Three-rule discipline

Jeremy's framing: two reports are equal but the demand of the reports'
input is not equal, so it must be resolved (refine the report until the
reports differ) or structure must be created (change the world so the
difference no longer matters or is carried elsewhere). Operationalised
per genesis step, each step records eleven fields:

1. source presentation;
2. admitted commitments;
3. witnessed obstruction (two reports equal, demands unequal — or the
   explicit absence of such a witness);
4. internal operations (available without new admission);
5. impossibility evidence (what cannot be done internally, and how
   known: proof, countermodel, or open);
6. permitted extension;
7. cost (new Terms, new axioms, new choices);
8. resolution witness (the object/derivation discharging the obstruction);
9. preservation (what prior structure the extension preserves, and in
   what sense: embedding, retraction, quotient, or none claimed);
10. alternatives (inequivalent extensions satisfying the same obstruction);
11. ambiguity (what remains undetermined after the step).

**Rule.** Inequivalent extensions are preserved, never silently
collapsed. Where one extension leads toward the Monster, the extra
commitment distinguishing it is named as a commitment, not presented as
a consequence. Selection by hindsight is the failure mode under audit.

`holds_on`: this discipline is methodological, not mathematical; it
establishes no theorem. Boundary check: a step with no witnessed
obstruction (field 3 empty) may still be taken, but must be labelled
*admission*, not *resolution*. Most Monster-directed steps are admissions.

### 2.1 Owner recovery (statement level, main `131ebb8b…`)

Recovered before constructing anything; 18 owners fetched-and-read via
serialized GitHub reads (no 429 encountered). The genesis vocabulary is
already owned and is **not re-founded here**:

| Concept | Canonical owner | What it already settles |
|---|---|---|
| Mark → Relation → Reports → Obstruction → Refinement → AuthIncompleteness → Teaching | `fm/lean/Aleph/0.0.0.0.0–0.0.0.0.6.*.lean` | Comparison/sameness/`Witnessed`; `Admission X R := X → R` (admission = report, same role); `O pi need a b := pi a = pi b ∧ need a ≠ need b`, `Factors`, `RelWitness`; `Joint` refinement leastness; authorizer blocking |
| Observational adequacy | `fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean` | `piN` depth reports, coarsest adequate refinement, stabilization bound `k ≤ m − classCount`, sharpness |
| Transformation descent | `fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean` | `Descends`/`Adequate`, behavioral equivalence coarsest, quotient-step uniqueness, boundary counterexamples |
| Fiber descent/width (PR #1274, merged) | `fm/lean/Aleph/0.2.3.1.3.FiberDescent.lean`, `0.2.1.3.1.FiberWidth.lean` | Refinement order, checker sound+complete, stop-bit, exact side-record width, decoder boundary |
| Partition append obstruction | `fm/lean/Aleph/0.8.1.0.8.PartitionAppendObstruction.lean` (ns `Aleph.FiniteReport.IR`) | Literal retention under append contexts |
| Two reports, one demand | `atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/248_two_reports_one_demand/` | Prose owner of refine-or-create; "exactly two moves" asserted, not proved there |
| Projection Obstruction manuscript | `atlas/papers/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md` (v6.9.26, per its README) | Canonical manuscript; **body (285 KB) not fetched** — cited as supplied/manuscript, interior not claimed |
| Collision / removal needs structure | `fm/lean/Aleph/0.2.1.0.0.Collision.lean` | `removal_needs_structure`: postprocessing never removes a collision |
| Rule labels | `fm/lean/Aleph/0.1.0.0.0.ExtensionLabels.lean` | `inductive Rule | removeObstruction | addStructure` — exactly **two** constructors |
| Words calculus | `fm/lean/Aleph/Education/AlephWords.lean` | One-pair `Repair | remove | build`, single-Value restriction |
| Regime admission | `fm/lean/Aleph/1.0.0.0.0.AdmitCore.lean` | admitData/admitCut events — a *different* "admission" from Reports' `Admission := X → R`; same word, different statements, not identified |
| Institution recovery | `fm/lean/Aleph/0.2.4.9.0.InstitutionRecovery.lean` | `Recoverable ↔ FiberConstant` on realized image |

**Corrections this forces on the assignment's framing.** (i) The estate
has two `Rule` constructors and no Rule 0; searches for "Rule 0/1/2",
"obstruction calculus", "construction calculus" in Aleph Lean returned
0 hits (first-page bounded; the `002_finite_obstruction_calculus` band
was not read). The three-rule discipline of §2 is therefore this
paper's methodological overlay, not a cited Aleph theorem, and **no
fetched declaration proves two- or three-move exhaustiveness** — 248
asserts it in prose, `AlephWords.Repair` is exhaustive only for one
pair in one Value type. Any exhaustiveness claim would be new work.
(ii) "Admission" is overloaded (Reports vs AdmitCore); §3 step 1 uses
the Reports sense plus an anti-admission record, which is new and
labelled as such. (iii) The standalone Lean project restates only
minimal abstract interfaces (labelled in-file) and cites owners for
stabilization, width, checker, leastness, and PO analytics; it imports
none of them, preserving core-only standalone checking. Fences:
search-only sameness/admission leads (RelationLabels,
PrimitiveVocabulary, CosmosAssemblyGate, FiniteDecoder, …) not fetched;
absence claims are bounded to fetched/searched scope.


---

## 3. Direction A: genesis upward, steps 1–17

Phases: I admission (1–5), II arithmetic/scalars (6–10), III structure
(11–14), IV Griess/Monster (15–17). Compact tables; every §2 field is
covered per phase, with per-step deviations stated in prose. A field
entry "—" means *genuinely absent*, stated, not omitted.

### Phase I — Admission, comparison, distinctness (steps 1–5)

| Step | Source presentation | Admitted commitments | Witnessed obstruction |
|---|---|---|---|
| 1 Admission / anti-admission | No presentation; the refusal to present | A report type `R`; admission as an act with a record; anti-admission (refusal) as a distinct outcome, not absence of outcome | Two silences equal as reports, unequal in demand: "not yet asked" vs "asked and refused". Refining the report (adding the refusal record) resolves it without new mathematics. |
| 2 Comparison `C` | Two admitted reports `A, B ∈ R` | A comparison operation `C : R × R → R'` for some report type `R'` | `A` and `B` presented identically, demands differ (e.g. same string, different provenance). No postprocessing of identical reports distinguishes them; C must receive new distinguishing input. |
| 3 Sameness `S` | Output of `C` | A sameness predicate/report `S(α, β)` on reports | Comparisons equal as values, unequal as verdicts: `C(A,B) = C(A',B')` while one pair is to count same, the other not. |
| 4 Witnessed non-sameness | `S` admitted | A witness type for `¬S(α, C(A,B))`: non-sameness as positive data, not mere failure to prove sameness | Constructive boundary: `¬¬S` vs `S`, and absence of `S`-proof vs witnessed `¬S`, are equal reports with unequal demands. |
| 5 Witnessed irreflexive relation | Witnessed non-sameness | A relation `≠_w` with a witness `w : A ≠_w B` and irreflexivity `¬(A ≠_w A)` as admitted law | Without irreflexivity, a "distinction" of `A` from itself satisfies fields 1–4; demand (distinctness) unequal to report (a witness exists). |

| Step | Internal operations | Impossibility evidence | Permitted extension |
|---|---|---|---|
| 1 | Record, refuse, re-ask | None claimed; admission is primitive | Report type + admission record |
| 2 | Identity on reports; pairing | Countermodel: `R` a singleton — no `C` distinguishes anything (`FINITE`, trivial) | Adjoin `C` with stated domain/codomain |
| 3 | Boolean combination if admitted | `C` alone does not determine `S`: same `C`, two sameness verdicts (countermodel, §5) | Adjoin `S` as predicate or as report-valued |
| 4 | Negation only if logic admitted | Constructive negation is a proof of S → False; a proof-relevant or computational witness is an additional commitment. | Witness type, or classical negation — inequivalent, both preserved |
| 5 | Symmetry/transitivity *not* yet available | Irreflexivity does not imply symmetry or transitivity (`FINITE`: exhaustive relation census in `finite_witness.py` §6 — 3/16 witnessed-irreflexive relations on 2 elements, 63/512 on 3; `KERNEL` `Genesis.ne_of_irrefl_witness`: `R a b → ¬R a a → a ≠ b`) | Adjoin irreflexivity only; symmetry is a later, separate admission |

| Step | Cost | Resolution witness | Preservation | Alternatives | Ambiguity |
|---|---|---|---|---|---|
| 1 | One primitive act + record type | Refusal record distinct from no-record | — (initial) | Admission without anti-admission (refusal = silence): cheaper, loses the obstruction | What counts as a report |
| 2 | Operation `C`, codomain `R'` | `C(A,B)` value | Reports embedded as pairs | `C` = equality test; `C` = provenance diff; `C` = ordered pair itself (no compression) | Codomain and laws of `C` wholly undetermined |
| 3 | Predicate `S` + logic fragment | `S(α, C(A,B))` verdict | `C` unchanged | `S` decidable / semidecidable / classical-only | Whether `S` is equivalence (not yet) |
| 4 | Witness type or classical logic | Explicit `w : ¬S(...)` | Prior verdicts | Classical `¬` (no data) vs witness-carrying | Proof relevance of witnesses |
| 5 | Irreflexivity law | `w : A ≠_w B`, `¬(A ≠_w A)` | Steps 1–4 | Apartness (add cotransitivity) vs bare irreflexive relation vs decidable inequality | Symmetry, transitivity, decidability all open |

**Phase I verdict.** Nothing in steps 1–5 forces numbers, groups, or
algebra. The output is at most: a carrier with a witnessed irreflexive
relation. Every later structure is admitted against a named obstruction
or labelled admission-without-obstruction.

### Phase II — Composition, identity, arithmetic, scalars (steps 6–10)

| Step | Source | Admitted | Obstruction |
|---|---|---|---|
| 6 Distinctness / apartness | `≠_w` irreflexive | Optionally: symmetry, cotransitivity (`A≠B → ∀X, A≠X ∨ X≠B`), decidability | Two witnessed distinctions `A≠B`, `B≠C` with no report on `A` vs `C`; demand (a usable distinctness) exceeds report. Cotransitivity resolves; bare irreflexivity does not. |
| 7 Composition | Distinct elements / reports | A binary operation `· : X × X → X` (partial or total — choice) | Sequential demands: "do `A` then `B`" has no single report. Equal reports (the pair) with unequal demand (the composite act). |
| 8 Identity / units | Composition admitted | An element `1` (or `e`) with unit laws, left/right/two-sided distinguished | Composites `A·B` and `A` equal in effect, unequal as reports; a unit resolves by making "do nothing" a report. Left-unit-only and two-sided unit are inequivalent resolutions. |
| 9 `ℕ` / `ℤ` | Iterated composition of one element; or counting of distinctions | `ℕ` as initial algebra / iteration count; `ℤ` by adjoining additive inverses (Grothendieck) or by signed pairs | Iteration reports `A, A·A, A·A·A, …` demand a count; subtraction demand (`x + a = b` unsolvable in `ℕ`) witnesses `ℤ` extension. |
| 10 Scalars | `ℤ` admitted | A scalar ring/field: `ℚ`, `ℝ`, `ℂ`, finite fields, … — choice, not consequence | Division demand (`2x = 1` in `ℤ`) motivates `ℚ`; completeness demand motivates `ℝ`; `x² = -1` motivates `ℂ`. Each is a different obstruction; none is witnessed by Monster-directed need alone at this stage. |

| Step | Internal ops | Impossibility evidence | Extension | Cost |
|---|---|---|---|---|
| 6 | Witness manipulation | Irreflexive + symmetric ≠ apartness: finite countermodels (`FINITE`) | Apartness axioms, or decidable equality | Logic strength (cotransitivity is constructive content) |
| 7 | Pairing, iteration once `·` given | No particular composition law is selected by bare inequality: coordinate projections are distinct definable operations (finite shadow: `KERNEL` `Genesis.negLeftOp_not_assoc`, `constFalseOp_no_unit`; `FINITE` op census §6) | Adjoin `·`, laws stated separately | Operation + law choices (assoc? comm? idempotent?) |
| 8 | — | A semigroup need not have a unit (positive integers under addition) | Adjoin unit element + laws, or freely adjoin (unitisation) | New element; unitisation changes carrier |
| 9 | Iteration, recursion if admitted | `ℕ` not derivable from a bare set with `≠_w`: no induction principle present | Adjoin `ℕ` with induction; `ℤ` as quotient of pairs | Induction principle (strong Term) |
| 10 | Ring operations once scalar ring chosen | `ℂ` not derivable from `ℤ` without choices: `ℚ`, `ℝ`, `ℂ`, `𝔽_p`, `ℚ(i)`, `ℚ(√-1)`-variants are inequivalent scalar choices; finite characteristic receives a noninjective map from ℤ | Adjoin chosen scalar structure | Field axioms + (for `ℝ`,`ℂ`) completeness/analysis Terms |

| Step | Resolution witness | Preservation | Alternatives preserved | Ambiguity |
|---|---|---|---|---|
| 6 | Cotransitivity derivation | `≠_w` witnesses | Bare irreflexive; apartness; decidable `≠` | Which distinctness the Monster route needs: decidable (finite group) — but that is hindsight |
| 7 | Composite `A·B` | Carrier, `≠_w` | Semigroup / magma / partial composition / relational composition | All laws of `·` |
| 8 | Unit laws checked | Composition | Left unit; right unit; two-sided; unitisation vs pre-existing unit | Uniqueness of two-sided unit is a *consequence* (`KERNEL` `Unit.unit_unique_op`, `eq_one_of_isUnit`); uniqueness of one-sided units is false (left-projection op: every element is a right unit — argument) |
| 9 | Numerals; signed pairs | Iteration counts | `ℕ` primitive vs constructed; `ℤ` via pairs vs via adjoining inverses | Induction strength |
| 10 | Scalar arithmetic | `ℤ` embeds in char-0 choices; fails in `𝔽_p` | `ℚ / ℝ / ℂ / 𝔽_p / ℚ(i)` all live | **The Monster route will want `ℂ`. Nothing so far selects it.** Extra commitment needed: e.g. "scalars form an algebraically closed field of char 0 with conjugation" — still does not select `ℂ` uniquely without completeness/continuity Terms (other alg. closed char-0 fields of same cardinality are isomorphic as fields, SUPPLIED, but not canonically; and `ℚ̄` is a rival). |

**Boundary check (step 10).** In characteristic 2, `1 = -1`, so poem
line P8 (`A=-1 ≠ B=1`) fails. The poem silently assumes char ≠ 2.
That assumption is a commitment, recorded here, not a consequence.

### Phase III — Algebraic structure, symmetry, representations (steps 11–14)

| Step | Source | Admitted | Obstruction |
|---|---|---|---|
| 11 Algebraic structure | Composition + unit + scalars | A chosen package: group / ring / algebra (associative or not — choice deferred to 14) / module | Inverses demand: `A·x = 1` unsolvable in a monoid (witness: `2` in `(ℕ,·)`). Module demand: scalars acting on a carrier with no scalar multiplication yet. |
| 12 Symmetry / automorphism | Structured carrier `(X, structure)` | `Aut(X)` = structure-preserving bijections, composition as operation | Two presentations equal as carriers, unequal in structure; automorphisms are the reports that respect the difference. Without step 11's package choice, "automorphism" is undefined. |
| 13 Invariant substructures | Group `G` acting on `X`; `Aut` | Fixed points `X^G`, invariant subspaces, quotient by action | Reports equal up to symmetry, unequal as elements; invariants resolve by carrying only the symmetry-stable part — a forgetful operation (§5), with loss. |
| 14 Finite-dim representations | Group + scalars + module | `ρ : G → GL(V)`, `dim V < ∞` (finiteness is a commitment); irreducibility as property | Abstract group reports vs linear reports: same group, inequivalent linearisations. Dimension is a new report type with its own demands. |

| Step | Internal ops | Impossibility / countermodel | Extension | Cost |
|---|---|---|---|---|
| 11 | Monoid arithmetic | Monoid ↛ group (above); ring ↛ field | Adjoin inverses / module action | Package choice: each package has different `Aut` (step 12 depends on it) |
| 12 | Composition of bijections; `Aut` is a group (standard argument, not mechanised here) | `Aut` of bare carrier = full symmetric group: maximal, uninformative. Structure *reduces* symmetry; adding structure is forgetting automorphisms. | Define `Aut` relative to package | Package-dependence is permanent ambiguity |
| 13 | Fixed-point computation in finite cases (`FINITE`) | Invariants lose information: non-isomorphic actions, same invariants (countermodels §5) | Adjoin invariant/quotient constructions | Loss must be priced (§5) |
| 14 | Character `χ_ρ(g) = tr ρ(g)` once trace admitted | Character does not determine representation over general fields / non-semisimple settings (countermodels); over `ℂ` for finite groups it does (SUPPLIED, character theory) — field choice matters | Adjoin `ρ`, `GL(V)`, trace | Linear algebra package; semisimplicity (Maschke, SUPPLIED over `ℂ`/char ∤ \|G\|) |

| Step | Resolution witness | Preservation | Alternatives | Ambiguity |
|---|---|---|---|---|
| 11 | Inverse / module laws | Prior operations | Group vs ring vs algebra vs module-first routes | Which package is "the" structure — undecided, correctly |
| 12 | `Aut(X)` group | Structure preserved by definition | `Aut` vs `End` vs isomorphism groupoid | Inner vs outer; topology on `Aut` if any |
| 13 | `X^G`, invariant `W ≤ V` | Action restricted | Invariants vs coinvariants vs quotient | Loss quantification (§5) |
| 14 | `ρ`, `dim V`, `χ_ρ` | Group structure via homomorphism | Faithful / irreducible / projective reps; infinite-dim | Minimal faithful dimension is group-specific data, not genesis output |

**Phase III verdict.** By step 14 the genesis can *state* "a finite
group with a faithful irreducible complex representation of dimension
`d`" for any `d` — and can construct such things for classical groups
in abundance. It cannot state why any particular group or dimension.
That is not a defect of exposition; it is the selection problem (§11)
arriving on schedule.

### Phase IV — Nonassociative algebra, Griess commitments, Monster (steps 15–17)

| Step | Source | Admitted | Obstruction |
|---|---|---|---|
| 15 Nonassociative algebra | Algebra package with associativity *dropped or never admitted* | Commutative nonassociative algebra: bilinear product, possibly unit, possibly invariant bilinear form, possibly fusion/eigenvalue laws | Associativity demand failure: some products (Jordan, Griess-type, axial) satisfy commutativity + unit + form but not associativity. Witnessed only by exhibiting such an algebra — which is already a large admission. No obstruction *from below* forces dropping associativity; associative algebras satisfy all prior steps. |
| 16 Griess-distinguishing commitments | Nonassociative unital `ℂ`-algebra `G`, `dim G = 196884` (admitted number) | The specific product / form / fusion laws that make `G` the Griess algebra rather than a rival (§8) | Rivals: same dimension, same invariant line, different `Aut` (§8.3; `KERNEL` `Rivals.dimension_unitality_line_do_not_select` at dimension 2, `FINITE` controls §1, parametric argument at 196884). Reports (dimension, invariant line) equal, demands (automorphism group) unequal. Resolution requires adjoining the distinguishing structure itself. |
| 17 Monster | `G` with Griess commitments; or `V♮` with VOA commitments | Identification theorem: `Aut(G) ≅ M` (Griess 1982, SUPPLIED) or `Aut_VOA(V♮) ≅ M` (FLM/Borcherds, SUPPLIED) | No internal obstruction remains that the Monster resolves and rivals do not, *unless* the step-16 commitments already encode it. The identification is imported. |

| Step | Internal ops | Impossibility evidence | Extension | Cost |
|---|---|---|---|---|
| 15 | Bilinear algebra arithmetic | Associative rivals exist at every dimension (e.g. `ℂ^n` componentwise, matrix algebras where dimension is a square; §8) — nonassociativity is not forced | Adjoin nonassociative product + laws | Law package choice (Jordan? axial fusion? Griess fusion?) — inequivalent |
| 16 | `Aut(G)` computation is infeasible naively at dim 196884; structure theory substitutes (SUPPLIED) | Dimension + invariant line + unitality + commutativity + invariant form do not determine `Aut` (§8 rivals) | Adjoin full product (structure constants: ~196884³/… data) or a generating axis/fusion package | **The entire selecting content.** Compression accounting in §12. |
| 17 | — | Selection obstruction (§11): no derivation from steps 1–15 selects `M` | Import identification theorem | SUPPLIED theorem + its hypotheses verified for the constructed object |

| Step | Resolution witness | Preservation | Alternatives | Ambiguity |
|---|---|---|---|---|
| 15 | Exhibited nonassociative algebra | Unit, form, scalar line | Jordan / axial / Griess / generic commutative | Which fusion laws, if any |
| 16 | Product table / axis set + fusion law | Dimension, unit, form | Rival algebras (§8); Majorana axes vs full product vs VOA (§9) | Whether commitments *define* `G` or merely *constrain* it |
| 17 | SUPPLIED isomorphism | — | Other sporadics via other algebras; classical groups via associative algebras | Simplicity, order, minimal rep dimension: all SUPPLIED (§4) |

**Direction A summary.** Steps 1–14 are a genuine genesis of *vocabulary*:
distinction, composition, unit, number, scalar, structure, symmetry,
invariance, representation. Steps 15–17 are admissions whose content is
the Monster itself, packaged as algebra. The honest boundary is between
14 and 15, and again inside 16: nothing below selects the Griess product.
`holds_on`: steps 1–14 as stated; boundary check: step 10 char-2 failure
of P8; does not establish: existence, uniqueness, or selection of `M`.


---

## 4. Direction B: Monster downward

Start from the finished object and remove structure systematically.
Everything in the starting package is SUPPLIED; this direction
recomputes nothing about the Monster. Its purpose is accounting: what
must be retained to reconstruct, and what each removal forgets.

### 4.1 Starting package (all SUPPLIED)

| Item | Statement | Source (author/year/title level) |
|---|---|---|
| Monster `M` | Finite simple group, order `2^46·3^20·5^9·7^6·11^2·13^3·17·19·23·29·31·41·47·59·71` | Griess 1982, "The friendly giant"; ATLAS of Finite Groups (Conway et al. 1985) |
| Minimal faithful rep | Smallest dimension of a faithful complex representation is `196883` | SUPPLIED (ATLAS / character theory literature) |
| Griess algebra `G` | Commutative nonassociative `ℂ`-algebra (originally over `ℝ`), `dim = 196884`, invariant bilinear form, unit `1_G`, `Aut(G) ≅ M` (up to the standard `±` / real-form qualifications) | Griess 1982 |
| Moonshine module `V♮` | VOA with `Aut_VOA(V♮) ≅ M`, graded pieces `V♮ = ⊕_{n≥0} V_n`, `V_0 = ℂ1`, `V_1 = 0`, `V_2 ≅ G` (Griess algebra as weight-2 space) | Frenkel–Lepowsky–Meurman 1988, *Vertex Operator Algebras and the Monster* |
| Character | `Tr(q^{L0-1}) = j(q) - 744 = q^{-1} + 196884q + 21493760q² + …` | FLM 1988; Borcherds 1992, "Monstrous moonshine and monstrous Lie superalgebras" |
| Decomposition | `G ≅ ℂ1_G ⊕ W`, `dim W = 196883`, `W` irreducible `M`-module | SUPPLIED (follows from Griess + rep theory; see §8 for which parts are consequences) |
| `196884 = 1 + 196883` | `ARITH` identity; representation reading is SUPPLIED | Recomputed; reading not recomputed |

`ARITH` check: the stated order factorisation multiplies out to the
ATLAS integer; transcription checked exactly, primality/simplicity not
recomputed. Boundary check: `V_1 = 0` is a distinguishing feature of
`V♮` among VOAs (most VOAs have `V_1 ≠ 0`); it is a hypothesis of the
identification, not a consequence of "VOA" alone.

### 4.2 Systematic structure removal

Read top to bottom: each row removes one layer. "Survives" = still
definable/determined after removal. "Lost" = no longer determined;
rivals appear.

| # | Removal | Distinctions surviving | Operations surviving | Identities surviving | Automorphisms surviving | Lost / rivals |
|---|---|---|---|---|---|---|
| R0 | — (full `V♮` VOA) | All graded pieces, OPE data | Vertex operators `Y(a,z)`, `L0`, vacuum | VOA axioms | `Aut_VOA(V♮) ≅ M` (SUPPLIED) | — |
| R1 | Forget vertex operators with `n ∉ {product on V_2}`; keep `G = V_2` product + form + unit | Elements of `G` | Griess product, form | Commutativity, unit, form invariance | `Aut(G) ≅ M` (SUPPLIED, Griess) | Higher graded pieces, OPE, moonshine character |
| R2 | Forget Griess product; keep `G` as `M`-module + form + unit line | Vectors, invariant line | `M`-action, form | `G ≅ ℂ ⊕ W` decomposition | Module automorphisms centralize the retained action (and preserve form if required); a faithful retained action already encodes M as its image | Product; rival products on same module (§8) |
| R3 | Forget `M`-action; keep vector space + form + distinguished unit vector | Vectors, unit line | Addition, scalar mult, form | Dimension `196884` | Orthogonal group for complex symmetric bilinear form; unitary requires Hermitian form | Everything Monster-specific |
| R4 | Forget form and unit; keep vector space | Vectors | Linear structure | `dim = 196884` | `GL(196884, ℂ)` | Unit, invariance, decomposition meaning |
| R5 | Forget vector space; keep dimension / graded dimensions | Numbers | Arithmetic | `196884`, graded dims list | — (no object) | All structure; any space of that dimension is a rival |
| R6 (branch from R0) | Keep only character `j - 744` as `q`-series | Coefficients | Series arithmetic | Coefficient identities | — | VOA, group, product; countermodels §10 |
| R7 | Keep only `196884 = 1 + 196883` | Two integers | Addition | `ARITH` identity | — | Everything else; infinitely many readings |

Symmetric removals from the group side:

| # | Removal | Survives | Lost |
|---|---|---|---|
| G0 | — (`M` as abstract finite simple group) | Group law, simplicity, order | Preferred representation/algebra |
| G1 | Forget group law; keep underlying set + order | Cardinality | Multiplication; any group of that order (many) is a rival |
| G2 (branch from G0) | Keep character table only | Irrep dimensions incl. `196883`, class data | Group itself in general (non-isomorphic groups can share character tables — classical counterexamples, SUPPLIED) |
| G3 (branch from G0) | Keep minimal faithful dimension `196883` only | One integer | Group: many groups have minimal faithful dimension `196883` or share the number as a rep dimension |

### 4.3 Smallest retained structure sufficient to reconstruct

Honest answer: several incomparable packages suffice, each by a
SUPPLIED identification theorem; no package below them is known here to
suffice without additional hypotheses; algebra dimension is insufficient, while the moonshine-character fibre is open here (§10).

| Retained package | Sufficient? | By what | Cost |
|---|---|---|---|
| Full Griess product + form + unit on 196884-dim space | Yes | Griess 1982 (SUPPLIED): `Aut ≅ M` | Product data is enormous uncompressed; as *definition* it is the object itself |
| VOA structure on `V♮` (with `V_1=0` etc.) | Yes | FLM 1988 + Borcherds 1992 (SUPPLIED) | VOA axioms + construction of `V♮` (Leech lattice input, §9 route C/D) |
| Majorana axes: generating set of 2A-axes + fusion law + form | Yes, as axiomatisation | Ivanov, *The Monster Group and Majorana Involutions* (2009) and Majorana theory (SUPPLIED) | Axis set + fusion table; identification still SUPPLIED |
| `M`-module structure on `G` + product | Yes (product does the work) | Griess | As row 1 |
| Faithful M-action (R2) | Yes for group as image; no general product recovery | Faithful action identifies domain with image | Retained action |
| Character `j-744` (R6) | Open here on specified VOA class | General countermodels do not settle this fibre | Uniqueness theorem |
| Dimension data (R5/R7) | No | §8 rivals at same dimension | — |

**Descent ≠ unique ascent.** These rows form a branched diagram, not a single chain. R5 cannot produce R6 by forgetting. A collision blocks recovery only of the object or a demand distinguishing its witnesses. R2 retains the group when the action is faithful; finite vector-space isomorphism classes are determined by dimension over a fixed field. The specific R6 moonshine-character fibre remains open. R0/R1 identify M by supplied theorems; full VOA reconstruction is separate.

`holds_on`: SUPPLIED package §4.1. Boundary check: R1→R2 — is `M`
recoverable from the module alone as e.g. the full automorphism group
of the module? Not in general as its centralizer. A retained faithful action itself recovers the acting group as image, not the product. Does not establish: that R1 package is *minimal* among all
sufficient packages — Majorana axes may compress further (§9, §12);
minimality is open here, sufficiency is SUPPLIED.

---

## 5. Lift / Forget

### 5.1 Formalism

A *presentation* `P` is a package: carrier, operations, laws, admitted
Terms. An upward **lift** `U : P → P'` (L in earlier receipts) adjoins structure (extension, §3). A
**forget** `F : P' → P` discards structure (removal, §4). Both are
relative to stated categories/packages; without them `L`, `F` are
slogans. Owner citations: §2.1 (Obstruction core
`0.0.0.0.3.Obstruction.lean`; ObservationalAdequacy in
`fm/lean/Aleph/0.2.3.1.2.ObservationalAdequacy.lean`; TransformationDescent in
`fm/lean/Aleph/0.2.3.1.1.TransformationDescent.lean`; PO manuscript
010, body unfetched). `KERNEL` formalisation of the section/retraction
core: `LiftForget.IsSection`, `injective_of_section`,
`surjective_of_retraction`, `bijective_of_mutual_inverse`.

Composites, classified exactly:

| Composite | Case | Criterion | Example here |
|---|---|---|---|
| `F ∘ L = id_P` | Exact reconstruction / section–retraction pair (`L` section, `F` retraction) | Lift then forget returns original presentation *on the nose* (or up to stated iso) | Add a Boolean field with a default and project it away. Ordinary unitisation followed by forgetting the unit does not recover the original algebra. |
| `F ∘ L ≅ id`, not `=` | Reconstruction up to isomorphism | Canonical iso, not equality | Changing a vector-space presentation by a specified linear isomorphism. |
| `L ∘ F = id_{P'}` | `F` was lossless on its image; `P'` determined by `P`-shadow | Every upper presentation in the declared domain is recovered | Rare; would require uniqueness theorem (SUPPLIED if claimed). Not available for Griess/VOA from character. |
| `L ∘ F ≠ id`, `F ∘ L = id` | Quotient / loss: `F` many-to-one, `L` picks a representative | Rivals in fibre `F^{-1}(P)` | Bool→Unit countermodel. Choosing V♮ over its character is a pointed supplied choice; that specific VOA fibre is not proved nonunique. |
| Universal extension | `L(P)` initial among extensions with stated property | Universal property + proof | Free algebra on generators; unitisation; Grothendieck `ℤ`. Universality is a theorem to prove, not a naming convention. |
| Nonunique completion | Fibre has ≥2 inequivalent elements, no universal one selected | Countermodels in fibre | Scalar choice (§3 step 10); Griess product from dimension (§8). |
| Failure | No lift exists, or `F∘L` not identity even up to iso | Obstruction / countermodel | Inclusion U : ℕ → ℤ and absolute value F : ℤ → ℕ satisfy FU=id_ℕ, but UF fails on negative integers. |

### 5.2 Projection Obstruction and observational adequacy

Owner statement (fetched, §2.1): `Aleph.Obstruction.O pi need a b :=
pi a = pi b ∧ need a ≠ need b`; `Factors pi need := ∃ d, ∀ a, d (pi a)
= need a`; `O_blocks_factors`. ObservationalAdequacy specialises demand
to `pi ∘ T` and proves coarsest adequate refinement + stabilization
bound; TransformationDescent proves adequacy ⇔ induced quotient step,
unique. In those terms: a projection `F : P' → P` is adequate for a
demand `D` iff `D` factors through `F`. Resolution options in form:
refine the report (finer projection separating the pair; `Joint`
leastness owned by Refinement) or create structure (carry the
difference elsewhere; 248's prose framing). Exhaustiveness of the two
options is **not** a fetched theorem (§2.1) and is not claimed here.

Finite countermodels (`KERNEL` `LiftForget` + `FINITE` controls §3):
`forget_after_lift_id` + `lift_after_forget_not_id` (Unit→Bool→Unit:
`F∘L = id ⇏ L∘F = id`); `forgetBoolUnit_nonunique_lifts`,
`fst_nonunique_lifts` (projection loss = nonunique completion);
exhaustive section/retraction pair counts, e.g. 12 pairs for
`|X|=2, |Y|=3`, 0 for `|X|=3, |Y|=2`. Same-`C`-different-`S` and
same-invariants-different-action are argument-level schemas (choose
`S` resp. action freely on the fibre), not mechanised; labelled so in
Item 5.

| Projection `F` | Equal reports | Unequal demands | Adequate for |
|---|---|---|---|
| Dimension | Rival algebras, dim 196884 (§8) | `Aut` group | Dimension questions only |
| Character (finite analogue) | Non-isomorphic structures, same trace data | Product / `Aut` | Trace questions only |
| Invariant subspace `X ↦ X^G` | Non-isomorphic actions, same fixed space | Action structure | Fixed-point questions only |
| `G ↦ G^M = ℂ1_G` | Any unital algebra with trivial fixed line | Everything else | "Is fixed space 1-dim?" only |

`holds_on`: owner definitions §2.1 as fetched; PO manuscript interior supplied/unfetched. Boundary
check: adequacy is demand-relative — `F` adequate for `D₁` need not be
adequate for `D₂`; unqualified "lossless" is ill-formed. Does not
establish: that any particular Monster projection is adequate for
reconstruction. Actual countermodels are demand- and domain-relative.


---

### 5.3 Bidirectional completion (F/U)

FU and UF are independent obligations. Given FU, UF iff F is injective; demand recovery iff fibre constancy (section-hypothesis form of merged `FiberDescent.factors_iff_fiberConstant`, which needs only nonempty demand carrier; FU makes F surjective, so no such hypothesis is needed here). Along a chain of sections the reverse round trip succeeds iff every edge succeeds — binary step needs FU on the upper edge only; N=0 identity and N=1 single-edge base cases are trivial. Complete fibre residuals repair both laws but do not compress; the smallest sufficient finite residual is already exact in merged `FiberWidth.exists_side_fin_recoverable_iff` (`sideWidth p q l ≤ k`). [ROUND_TRIP_CONTRACT.md](ROUND_TRIP_CONTRACT.md) audits all 17 upward steps and downward branches, gives actual nonassociative rivals and the completion gate. Lean source `RoundTrip.lean` is kernel-checked (12 theorems, axiom-free, Lean 4.35.0 and 4.33.0).

## 6. Price of admission: empty generation and the unit

### 6.1 Objects that must not be identified without proof

| Object | Type | Identified with unit? |
|---|---|---|
| Empty generating set `∅` | Set of generators | No: it is a set, not an element |
| Empty carrier | Algebra with no elements | No: unital algebra carrier is nonempty (contains `1`); empty carrier admits no unit |
| Empty presentation | No generators, no relations (relative to a theory) | No: its model is the initial algebra of the theory, theory-dependent |
| Admitted field `ℂ` | Scalar structure | No: contains many units (invertible elements); `1_ℂ` is one element |
| Admitted unital algebra | Package `(G, ·, 1_G, …)` | No: package, not element |
| Multiplicative identity `1_G` | Element of `G` | — (this is the unit) |
| Identity transformation `id_G` | Endomorphism of `G` | No: `id_G ≠ 1_G` typewise; related by `id_G(x) = 1_G · x` only if product/unit laws hold |
| VOA vacuum `|0⟩ ∈ V_0` | Element of `V♮`, weight 0 | No: `1_G ∈ V_2` is (a scalar multiple of) the conformal vector's weight-2 avatar, not the vacuum. Conflating them collapses grading. |
| Conformal vector `ω ∈ V_2` | Element generating Virasoro action | Related to `1_G` by stated normalisation in `V♮` (SUPPLIED conventions vary by factor); not definitionally equal across conventions |
| Invariant subspace `G^M` | Subspace of `G` | No: `G^M = ℂ1_G` is a theorem-shaped claim (§8), not a definition |

### 6.2 Under which generation notion is `⟨∅⟩_(ℂ,1) = ℂ1_G`?

Generation is relative to a closure notion. Four notions, four minima:

| Generation notion | `⟨∅⟩` | Why |
|---|---|---|
| Unital `ℂ`-subalgebra generation (closure under `+`, `·`, scalar mult, **containing `1_G` by rule**) | `ℂ1_G` | `1_G` adjoined by rule; scalar closure gives the line; line is already a subalgebra. `KERNEL` `Unit.generated_empty`: `Generated alg (fun _ => False) x ↔ ∃ a : Rat, x = a • 1` (abstract scalars `Rat`, stated Terms; `ℂ` not imported) |
| Nonunital subalgebra generation (closure under `+`, `·`, scalars; no unit rule) | `{0}` | Empty closure under operations with `0` from scalar `0·x` conventions / empty sum; unit never appears. Boundary: if `0` also not adjoined by rule, `⟨∅⟩` may be empty — convention must be stated. |
| Subspace generation | `{0}` | Span of empty set |
| Ideal generation in unital algebra | `{0}` (zero ideal) or whole algebra under unit-ideal conventions | Depends on whether ideals must contain unit — stated, not assumed |

So poem line P13/P15 is true **relative to unital-subalgebra
generation** and false under the other three. "The unit was never among
the generators" is correct and misleading in equal measure: the unit
was among the *rules*. The price of admission was paid in the closure
definition.

### 6.3 What admitting `ℂ` + unit already supplied

Adjoining "unital `ℂ`-algebra" in one breath supplies: a field with
`1 ≠ 0`, `1 ≠ -1`, conjugation, algebraic closure, and (if `ℂ` means
the analytic field) completeness, `exp`, `π`, topology — the entire
analytic Term package of §7 — plus a distinguished element with unit
laws, plus scalar action making every element's scalar line a subalgebra.
None of this is generated from `∅`; all of it is admitted. The genesis
cost is in §3 step 10 + step 8, and §12 charges it there.

Unital vs nonunital is not a cosmetic variant: unitisation
`A ↦ A¹ = ℂ ⊕ A` changes dimension by 1, changes `Aut` (automorphisms
of `A¹` need not preserve the `A` summand without extra hypotheses),
and changes empty generation from `{0}` to `ℂ1`. `KERNEL` contrasts:
`Unit.generatedZeroSeeded_empty` (`{0}`), `Unit.generatedBare_empty`
(nothing at all — no seed, no closure seed), `Unit.carrier_nonempty`,
`Unit.empty_carrier_no_unital_algebra` (empty carrier admits no unital
algebra). Unitisation dimension +1 is arithmetic/argument, not
mechanised. `FINITE` closure-iteration control §2 (sampled scalars,
truncated universe, fence printed in the control).

`holds_on`: stated generation notions. Boundary check: zero algebra
(`1 = 0`) — unital generation gives `{0} = ℂ1` trivially since `1=0`,
but `ℂ1` is then 0-dimensional, not a line; the poem's reading requires
`1_G ≠ 0`, an admitted hypothesis. Does not establish: that `G^M`
equals this minimum — that needs invariance + irreducibility input (§8).

---

## 7. Euler: minimum commitments

### 7.1 Separating the ingredients

| Ingredient | Minimum commitment | Needed for |
|---|---|---|
| `1 ≠ -1` | Ring of char ≠ 2 with `1 ≠ 0` | P8 distinctness; `exp(iπ) = -1` being nontrivial |
| Additive inversion | Additive group structure; `-1` exists | RHS `-1`, LHS `+1` cancelling to `0` |
| Units | Multiplicative identity element | `1_G`, scalar line |
| Roots of unity | Elements with `x^n = 1`, `x ≠ 1` | `-1` as order-2 element; `i` as order-4 |
| Complex multiplication | `i² = -1` in a ring extending `ℝ` or `ℚ` | `iπ` as exponent argument |
| Exponentiation `exp` | Power series or ODE or limit definition + convergence | `e^{iπ}` denoting anything |
| Convergence / analysis | Completeness, topology, `π` as period/constant | Euler's identity as analytic theorem |
| Euler's identity itself | All above + computation `exp(iπ) = -1` | P7 |

Finite pre-analytic residue: in any ring with element `i`, `i² = -1`,
char ≠ 2, the *algebraic* facts `(-1) + 1 = 0`, `i⁴ = 1`, `i² ≠ 1`
hold by finite computation (`KERNEL` `Scalars.neg_one_ne_one_rat`, `neg_one_mul_neg_one_rat`, `add_inv_unique_rat`; `FINITE` controls §5). What has
no finite residue is `exp` and `π`: no finite structure contains them
except as admitted symbols with admitted laws — at which point the
identity is an axiom wearing a theorem's clothes.

### 7.2 Transport to the Griess scalar line

Claim: given (a) admitted `ℂ` with `exp`, `π`, Euler's identity;
(b) unital algebra `G` over `ℂ` (associativity **not** assumed);
(c) scalar-line map `φ : ℂ → G`, `φ(λ) = λ1_G`; then
`exp_G(iπ1_G) + 1_G = 0_G` where `exp_G` on the scalar line is defined
by transport: `exp_G(φ(z)) := φ(exp_ℂ(z))`, equivalently by the power
series restricted to the line.

Why no global associativity is needed: the scalar line `ℂ1_G` is
associative and commutative internally — `(λ1_G)(μ1_G) = (λμ)1_G` by
scalar-compat + unit law alone (`KERNEL` `Scalars.scalar_line_mul`:
`(a•1)(b•1) = (a*b)•1`, derived from `smul_mul_smul` + unit law, not
assumed; `scalar_line_mul_comm`, `scalar_line_mul_assoc`,
`scalar_line_add`, `scalar_line_smul`). Conditional transport:
`Scalars.euler_transport` given a priced `EulerTerm` (`expS`, `iPi`,
`expS iPi = -1` all supplied as hypotheses). Powers `(λ1_G)^n = λ^n 1_G` by induction on the line.
Series convergence is inherited from `ℂ` via `φ` if a topology/norm
compatible with `φ` is admitted; without topology, transport
definition (a)–(c) is the honest form and convergence in `G` is not
claimed.

| Field | Value |
|---|---|
| `holds_on` Terms | `ℂ`, `exp_ℂ`, `π`, Euler identity (SUPPLIED analytic package); unital `ℂ`-algebra `G`, `1_G ≠ 0` |
| Domain/codomain | `φ : ℂ → G`; identity in `G` |
| Regularity | Analytic on `ℂ`; algebraic transport on line |
| Boundary check | Char 2 or `1_G = 0`: identity collapses to `1_G = 0_G`-type triviality/falsehood; nonunital `G`: statement unformable |
| Does not establish | `ℂ` derived from Aleph commitments; `exp` on all of `G`; anything about `M` or Griess product beyond unit+bilinearity. **Any unital `ℂ`-algebra satisfies P6.** It is a price-of-admission receipt, not Monster evidence. |

`ℂ` is not derived in this paper. §3 step 10 lists rivals; selecting
`ℂ` with analytic structure is an admission charged in §12.

---

## 8. Invariant unit, decomposition, rivals

### 8.1 Why the unit is invariant

Claim: let `G` be a unital algebra (any associativity), `σ ∈ Aut(G)`
an algebra automorphism (preserves product, scalars as stated).
Then `σ(1_G) = 1_G`, **provided** automorphism hypotheses include
preserving the product and `σ` is surjective (or unit-preservation is
in the definition — then it is definitional, and must be labelled so).

Proof shape: `σ(1_G)` acts as a two-sided unit on the image of `σ`;
surjectivity makes the image all of `G`; two-sided units are unique
(§3 step 8). `KERNEL` `Unit.map_one_of_mul_pres_surj` (multiplicative +
surjective suffices), `automorphism_fixes_one`,
`map_smul_one_of_scalar_linear` (scalar-linearity an extra hypothesis).
Boundary checks: (i) non-surjective endomorphism: `σ(1_G)` is only an
idempotent unit for the image, need not equal `1_G` (countermodel:
`ℂ × ℂ`, projection-type endomorphisms); (ii) linear automorphism not
preserving product: unit can move arbitrarily (any `GL` element);
(iii) one-sided unit conventions: uniqueness fails.

Corollary: `ℂ1_G ⊆ G^{Aut(G)}`, hence `ℂ1_G ⊆ G^M` under any action
of `M` by algebra automorphisms. Inclusion is a consequence.
**Equality** `G^M = ℂ1_G` is not: it additionally requires that no
other vectors are fixed.

### 8.2 Decomposition `G ≅ ℂ1_G ⊕ W`, `dim W = 196883`: attribution

| Component | Follows from | Class |
|---|---|---|
| `ℂ1_G` is a subalgebra, 1-dim if `1_G ≠ 0` | Unitality + scalar-compat | `KERNEL` `Scalars.scalar_line_*`; dimension-1 reading needs `1_G ≠ 0` + field scalars (argument) |
| `ℂ1_G` invariant under `Aut(G)` / `M` | §8.1 automorphism hypotheses | `KERNEL` `Unit.map_one_of_mul_pres_surj` |
| Complement `W` exists (some subspace) | Vector-space splitting (choice / linear algebra) | Standard; non-canonical without more structure |
| Canonical complement (orthogonal to `1_G`) | Invariant bilinear form, nondegenerate on line | Conditional construction |
| `W` invariant | Form invariance + invariance of line | Conditional consequence |
| `dim W = 196884 - 1 = 196883` | Dimension arithmetic | `ARITH` |
| `W` irreducible as `M`-module | Representation theory of `M` specifically | SUPPLIED |
| `196883` is minimal faithful dimension | Character theory of `M` | SUPPLIED |
| Product restricts / fusion rules on `W` | Griess multiplication laws | SUPPLIED (specific to `G`) |
| `G^M = ℂ1_G` exactly | Irreducibility of `W` + `W^M = 0` (nontrivial irrep) | SUPPLIED-dependent consequence |

No row above uses "Monster" except the SUPPLIED rows. The first six
rows hold for **any** unital `ℂ`-algebra with invariant form of any
dimension `n+1`, giving `dim W = n`. Instantiating `n = 196883` is
arithmetic, not construction.

### 8.3 Rival algebras: same dimension, same invariant line, different `Aut`

**Mechanised core (dimension 2, exact).** Two unital commutative
associative `ℚ`-algebras on carrier `ℚ × ℚ`, same unit `(1,0)`, same
scalar line `{(a,0)}`: dual numbers `A_dual`, `(a,b)(c,d) = (ac, ad+bc)`
(nonzero nilpotent `(0,1)² = 0`), and split algebra `A_split`,
`(a,b)(c,d) = (ac, ad+bc+bd)` (same element idempotent, no nonzero
nilpotent; isomorphic to `ℚ×ℚ` via `(a,b) ↦ (a, a+b)`). `KERNEL`
`Rivals`: both packaged as `UnitalAlgebra (Rat × Rat)`,
`rivals_same_scalar_line`, `dual_nilpotent`, `split_idempotent`,
`split_no_nonzero_nilpotent`, `no_injective_mul_map_dual_to_split`,
packaged as `dimension_unitality_line_do_not_select`. `FINITE`
controls §1: grid verification (49 elements, 117,649 triples,
sampled-with-fence), exact nilpotent/idempotent census over `ℚ`,
mutation control (broken product caught by associativity/unit/
commutativity checkers). Dimension is stated as carrier = pairs; no
dimension theory is imported. Fence: non-isomorphism is mechanised as
no injective multiplicative zero-preserving map dual→split; the
inverse-map step for an isomorphism either direction is argument.
Both toy rivals are associative, so cannot refute actual nonassociativity. The F/U contract gives genuine nonassociative spin-factor rivals at dimension 196884 (algebraic argument).

**Parametric rivals at dimension 196884 (argument, not kernel).**
(i) Componentwise `ℂ^196884`: commutative, associative, unital
(unit `(1,…,1)`, scalar line diagonal), associating form
`⟨x,y⟩ = Σ x_i y_i`. Algebra automorphisms permute the primitive
idempotents, so `Aut ≅ S_196884` — finite, not simple, order ≠ `|M|`;
full-`Aut` fixed space is exactly the diagonal line. (ii) Trivial
extension `ℂ1 ⊕ W`, `dim W = 196883`, `W·W = 0`, `1·w = w`:
commutative, associative, unital, scalar line `ℂ1`; `Aut ≅ GL(W)`
(a scalar component in `σ(w)` is forced to vanish by `W·W = 0` when
`dim W ≥ 1`), fixed space exactly `ℂ1`. Its natural form is **not**
associating (`⟨w·w', 1⟩ = 0 ≠ ⟨w, w'⟩`), so this rival does not meet a
Frobenius-form commitment — stated, not hidden; rival (i) does.
(iii) Explicit spin-factor and deformed-coordinate rivals with proved Aut properties are in ROUND_TRIP_CONTRACT.md (algebraic arguments; not kernel-checked). The Griess algebra itself: `Aut ≅ M`
SUPPLIED.

Conclusion: dimension `196884` + invariant line + unitality +
commutativity (+ associating form, by rival (i)) do not determine
`Aut`, do not determine the product, and do not construct `M`.
**`196884` is not a construction.** It is a dimension in which many
mutually non-isomorphic algebras live, one of which (SUPPLIED) has
automorphism group `M`. The a-fortiori step from the mechanised
dimension-2 core to 196884 is the parametric argument above, labelled
argument-level; mechanising it parametrically is Item 10 alternative
(a).

`holds_on`: mechanised core on stated `UnitalAlgebra` Terms (no
distributivity/negation/nontriviality assumed in the Lean structure;
rivals satisfy more); parametric rivals as argued. Boundary check:
fixed-space equality `G^{Aut} = ℂ1` vs inclusion `ℂ1 ⊆ G^{Aut}` is
checked per rival above. Does not establish: classification of rivals;
only non-uniqueness.


---
## 9. Routes A–D compared

All identification theorems SUPPLIED. Comparison is by primitive
commitments, dependency structure, reconstruction requirements,
compression — not by which route is "true". All four routes are true
(SUPPLIED); the question is what each charges.

### Route A — Griess algebra

- Primitives: 196884-dim commutative nonassociative algebra, invariant
  form, unit, product (structure constants or construction via
  Leech-lattice / Conway-group input in Griess's original construction).
- Dependencies: finite group theory, representation theory, lattice
  input in construction; identification `Aut(G) ≅ M` is Griess 1982,
  "The friendly giant", *Inventiones Mathematicae*.
- Reconstruction: product determines `Aut` (SUPPLIED). Product data
  uncompressed is ~`O(n³)` constants, `n = 196884`; construction from
  smaller input is where compression would have to live.
- Compression verdict: as *definition*, no compression; as
  *construction from Leech/Conway data*, compression is exactly the
  SUPPLIED construction's content, not Aleph's.

### Route B — Majorana / axial algebras

- Primitives: generating axes (idempotents) with fusion law
  (Majorana fusion rules for 2A-axes: eigenvalues `1, 0, 1/4, 1/32`
  in the standard normalisation — SUPPLIED), invariant form,
  Miyamoto involutions from grading.
- Dependencies: Ivanov, *The Monster Group and Majorana Involutions*
  (2009); Majorana theory literature (Ivanov and collaborators,
  SUPPLIED). Axial-algebra generalisation: Hall–Rehren–Shpectorov.
- Reconstruction: axis set + fusion law axiomatises `G`-type algebras;
  Monster identification SUPPLIED. Local 2A-axis algebra is small and
  finite-checkable in principle (§13 next problem).
- Compression verdict: best *candidate* compression: fusion table is
  tiny; cost moves to (i) existence of axis generating set, (ii)
  identification theorem. Neither is Aleph-derived here.

### Route C — Golay code / Leech lattice

- Primitives: binary Golay code `[24,12,8]`, Leech lattice `Λ₂₄`
  (even unimodular, no roots), Conway group `Co₁ = Aut(Λ)/{±1}`.
- Dependencies: coding/lattice theory (SUPPLIED: Golay code parameters,
  Leech lattice existence/uniqueness characterisations, Conway group);
  Griess construction uses this input; FLM construction uses Leech
  lattice VOA + twisted sector.
- Reconstruction: lattice/code data is small (24-dimensional) relative
  to 196884 — genuine compression *of input*, paid for by the
  construction machinery (twisted modules, cocycles) and SUPPLIED
  identification.
- Compression verdict: input compression real; total accounting must
  charge construction + identification (§12). Aleph genesis does not
  select Golay/Leech from below: many codes/lattices exist; `[24,12,8]`
  perfection and Leech rootlessness are specific admissions.

### Route D — Moonshine / VOA

- Primitives: VOA axioms, `V♮` construction, grading, conformal vector,
  modularity of characters.
- Dependencies: FLM 1988; Borcherds 1992 (moonshine conjectures,
  Conway–Norton 1979, "Monstrous moonshine", *Bulletin of the London
  Mathematical Society* — conjectural at statement, proved via
  Borcherds); modular forms / `j` function classical SUPPLIED.
- Reconstruction: VOA determines `Aut_VOA` (SUPPLIED `≅ M`); character alone is not shown to reconstruct VOA and its specific fibre is not shown nonunique (§10).
- Compression verdict: VOA axioms are compact; `V♮` existence proof is
  not. Character j-744 is a coarse graded-dimension report; no extremal claim is proved.

### Comparison table

| Route | Primitive commitments | Dependency depth | Reconstruction from primitives | Compression (honest) |
|---|---|---|---|---|
| A Griess | Product on 196884-dim space | Group + rep + lattice input | Yes (SUPPLIED id.) | None as definition; construction input smaller |
| B Majorana | Axes + fusion law + form | Axial theory + id. theorem | Yes (SUPPLIED id.) | Fusion law tiny; axis existence + id. charged |
| C Golay/Leech | Code/lattice in dim 24 | Coding, lattices, Conway, twisted sectors | Via A or D construction | Input tiny; machinery large |
| D Moonshine/VOA | VOA axioms + `V♮` | VOA theory, modularity, Borcherds | Yes (SUPPLIED id.); character alone: open here | Axioms compact; existence proof large |

Boundary check: routes are not independent — C feeds A and D; B
axiomatises A's algebra; D contains A as weight-2 space. Counting them
as four independent confirmations would quadruple-count shared SUPPLIED
input. Does not establish: any route is Aleph-native.

---

## 10. Moonshine: character, loss, countermodels

### 10.1 What establishes `Tr(q^{L0-1}) = j - 744`

Three SUPPLIED layers, none recomputed: (1) construction of `V♮` as
VOA with graded dimensions (FLM 1988); (2) computation that its graded
trace is a modular function with stated principal part, hence `j-744`
(modularity of VOA characters: Zhu / Borcherds-era results, SUPPLIED);
(3) identification of McKay–Thompson series with genus-zero modular
functions (Conway–Norton conjectures, Borcherds 1992 proof, SUPPLIED).
Coefficient `196884` then reads as `dim V_2` and, via §8.2, as
`1 + 196883`. The arithmetic is `ARITH`; every other step is SUPPLIED
analytic/algebraic Term.

### 10.2 Character projection and unresolved reconstruction

Loss chain: `V♮` (VOA) → graded dimensions / character (series) →
individual coefficients (integers). The second arrow is many-to-one in general; a collision on the specific moonshine VOA fibre is not established:

| Arrow | Fibre contains | Evidence |
|---|---|---|
| VOA → character | Non-isomorphic VOAs with same character (general phenomenon; specific `V♮`-character rivals are a subtle uniqueness question — see boundary below) | Finite analogue `KERNEL` `Moonshine.dimension_projection_loses_product` + `FINITE` controls §4; general VOA statement SUPPLIED/open as stated |
| Character → coefficient `196884` | All series with that coefficient | Trivial countermodels (`ARITH`) |
| Representation character → dimension | Same dimensions, different actions in general | Dimensions do not construct characters |
| Rep character → group | Non-isomorphic groups, same character table (classical) | SUPPLIED |
| McKay–Thompson series → element / OPE | Series forgets operator products entirely | By type: series is a function, OPE is algebra data |

Boundary check (honesty fence): whether `V♮` is the *unique* VOA with
character `j-744` and `V_1 = 0` is a hard uniqueness question in the
literature (holomorphic VOA classification territory, SUPPLIED);
this paper does **not** claim a rival VOA with identical character.
The claim is narrower and sufficient: this paper does not reconstruct product/OPE/Aut from character data; a uniqueness/identification theorem or extra observations would be needed; finite
countermodels show the projection pattern is lossy in general
`KERNEL` `Moonshine`: graded products `mulGraded k` on
`Rat × Rat × Rat` (degrees 0/2/4) share one `dimSeq` while
`ε² = (0,0,k)` distinguishes products (`epsilon_sq`,
`dimension_projection_loses_product`, `no_graded_mul_map_one_to_zero`
under stated grading hypotheses; ungraded non-isomorphism not
claimed), and §4 R6/R7 rivals show dimension/coefficient levels are
lossy outright. `ARITH` `arithmetic_sanity_196884` is `rfl`-level
bookkeeping only.

### 10.3 Supplementary observations needed

To ascend from character toward `V♮`/`M`, possible additional observations include: graded
`M`-module structure (McKay–Thompson series for all conjugacy classes,
not only identity), operator products / fusion rules, automorphism
group action, and a SUPPLIED identification theorem consuming them.
Distinguish: graded dimensions (identity trace) vs representation
characters (class functions) vs McKay–Thompson series (twisted traces
`Tr(g q^{L0-1})`) vs operator products (algebra) vs automorphism group
(symmetry). Twisted traces refine identity traces on a fixed group. Operator products and actions are different kinds of data; no linear refinement order between all these reports is asserted.

`holds_on`: SUPPLIED moonshine package. Does not establish: moonshine
conjectures, uniqueness of `V♮`, or any coefficient beyond transcription.

---

## 11. Selection problem (central)

**Question.** Why the Monster, rather than another sporadic group, a
classical group, or an arbitrary automorphism group of an arbitrary
algebra satisfying steps 1–15?

**Exact obstruction on a declared algebra class.** Associative rivals
do not satisfy actual nonassociativity. The spin-factor family in
ROUND_TRIP_CONTRACT.md supplies a commutative nonassociative unital
complex algebra of dimension 196884 with nondegenerate associating
form and fixed scalar line but infinite full automorphism group.
A second nonisomorphic product is separated by left-nuclear idempotents.
The deformed coordinate algebra in ROUND_TRIP_CONTRACT.md improves this:
its full Aut is exactly S_196884, finite and nonsimple, and its complement
of the scalar line is faithful and irreducible. This proves nonselection
from even these explicit constraints (algebraic argument). A rival must
satisfy every axiom of a specified T before it proves T does not entail
Aut ≅ M. The itinerary is not such an axiom list; specified fusion,
minimum-faithful-dimension requirements and other admissions need separate
testing. No all-17-step nonselection theorem is claimed.

**Candidate additional commitments for eliminating rivals** (each currently
does all the selecting; none is Aleph-derived):

| Added commitment | Rivals eliminated | Remaining ambiguity | Class |
|---|---|---|---|
| Full Griess product (structure constants) | All §8.3 rivals | None for `Aut` (SUPPLIED id.) | Admission + SUPPLIED |
| Majorana axis generating set + fusion law + form + dimension | Some rivals under verified global axis axioms and generation | Identification with `M` still SUPPLIED | Admission + SUPPLIED |
| VOA axioms + `V_1=0` + character `j-744` + holomorphicity-type hypotheses | Most VOA rivals | Uniqueness hard/SUPPLIED (§10 fence) | Admission + SUPPLIED |
| Golay/Leech input + FLM/Griess construction | Rivals not arising from construction | Construction correctness SUPPLIED | Admission + SUPPLIED |
| Bare stipulation "`Aut ≅ M`" | All | Everything (no construction) | Fiat; excluded |

Precision note: adjoining a specific product/fusion law/axes/VOA axioms
**plus a supplied identification theorem** is currently doing all the
selecting. Removing the identification theorem leaves an algebra whose
automorphism group is *some* group, unnamed; removing the specific
structure leaves rivals. Both halves are imported. An Aleph-native
selection would require a new witnessed obstruction (§2) that `M`
resolves and rivals provably do not, derived from commitments not
chosen by hindsight. No such obstruction is known to this paper; stating
that plainly is the paper's central result.

Boundary check: "smallest" above means smallest among packages
considered, not a proved minimum over all possible commitments.
Does not establish: that Aleph selection is impossible in principle —
only that it is impossible from commitments as they stand, by
countermodel.

---

## 12. Compression accounting

Categories charged separately; nothing hidden in imports. "Conventional"
= standard route cost (SUPPLIED literature). "Aleph" = this paper's
genesis + admissions + imports.

| Category | Conventional | Aleph (this paper) | Verdict |
|---|---|---|---|
| Primitive definitions | Group/algebra/VOA definitions | Steps 1–14 vocabulary + same definitions admitted at 11–15 | Aleph adds genesis overhead; no saving |
| Axioms / laws | VOA or Griess/Majorana axioms | Same axioms admitted at steps 15–16, plus genesis discipline | Equal at selecting layer |
| Scalar/analytic Terms | `ℂ`, `exp`, modularity as needed | Same, charged §3 step 10, §7 | Equal; Aleph makes charge explicit |
| Construction existence | FLM/Griess construction | Imported SUPPLIED, not redone | Equal (imported) |
| Identification theorem | Griess / FLM / Borcherds | Imported SUPPLIED | Equal (imported) |
| Dimension/coefficient data | `196884` etc. as outputs | Admitted as input at step 16 | Aleph *worse* if dimension admitted; honest accounting shows it |
| Rival elimination | Implicit in construction | Explicit countermodels §8/§11 | Aleph adds clarity, not compression |
| Verification | Literature proofs | `KERNEL`/`FINITE` receipts for finite fragments only (Item 8) | Finite fragments checkable; Monster-scale claims remain SUPPLIED |
| Total description length | Construction + identification | Genesis + admissions + same construction/identification imports | **No compression claimed.** Aleph's contribution is accounting and boundary location, not shorter description. |

Honest verdict: any appearance of compression in the poem
(`⟨∅⟩ → ℂ1_G → … → M`) is achieved by hiding cost in generation rules
(§6), scalar admission (§7), product admission (§8/§11), and SUPPLIED
identification (§9). Priced openly, the Aleph route is longer than the
conventional route by exactly the genesis, and equal thereafter. That
is a result, not an embarrassment: it locates where the Monster's
information actually enters.


---

## 13. Report (§14 items 1–10)

### Item 1 — Upward construction

Steps 1–17, §3. Genuine genesis through step 14 (vocabulary:
distinction, composition, unit, `ℕ/ℤ`, scalars-as-choice, structure,
`Aut`, invariants, finite-dim representations). Steps 15–17 are
admissions: nonassociative law package, Griess-distinguishing product,
SUPPLIED identification. Inequivalent extensions preserved at every
step; Monster-leading choices named as commitments (char ≠ 2, `ℂ`,
nonassociativity, Griess product).

### Item 2 — Downward analysis

§4: removal chains R0–R7 and G0–G3. Sufficient retained packages:
full Griess product, VOA structure, Majorana axes — each by SUPPLIED
identification. Insufficient for general product recovery: module data, dimensions, arithmetic. Faithful action retains the group; the moonshine-character fibre remains open.

### Item 3 — Where they meet

The meeting criterion is the typed F/U contract (§5.3).
Spin-factor rivals block full algebra selection under named constraints;
the specific moonshine-character fibre is open. Griess/axis/VOA
packages plus supplied identification are candidate bridges, not a
unique or minimal bridge. Their hypotheses need independent verification.

### Item 4 — Every additional commitment

Admission ledger (each is a commitment, not a consequence):
report type + anti-admission record; comparison `C`; sameness `S`;
witnessed non-sameness (or classical negation); irreflexivity;
apartness/decidability choice; composition operation + laws; unit +
unit laws; `ℕ` + induction; `ℤ` inverses; scalar structure choice
(`ℂ` with analytic package for Monster route; char ≠ 2); algebraic
package choice; `Aut` relative to package; invariant/quotient
constructions; finite-dimensionality; trace; dropping associativity;
commutative nonassociative law package; invariant bilinear form;
dimension `196884`; Griess product / Majorana axes+fusion / VOA axioms
(route-dependent); `V_1 = 0` and holomorphicity-type hypotheses
(route D); Golay/Leech input (route C); SUPPLIED identification
theorem (all routes). Price-of-admission analysis §6; Euler package §7.

### Item 5 — Every countermodel

| Countermodel | Refutes | Class |
|---|---|---|
| Singleton report type | `C` distinguishes from nothing | `FINITE` |
| Same `C`, two `S` verdicts | `S` determined by `C` | Argument (fibre choice); not mechanised |
| Irreflexive, non-symmetric / non-cotransitive relations | Distinctness laws for free | `FINITE` controls §6 census; `KERNEL` `Genesis.ne_of_irrefl_witness` |
| One-sided units non-unique | Unit uniqueness without two-sidedness | Argument (left projection); two-sided uniqueness `KERNEL` `Unit.unit_unique_op` |
| Char-2 scalars | P8 unconditional | Argument; char≠2 residue `KERNEL` `Scalars.neg_one_ne_one_rat` |
| `ℚ/ℝ/𝔽_p/ℚ̄` scalar rivals | `ℂ` selected from below | Mathematical fact, stated |
| Monoid without inverses (`2` in `(ℕ,·)`) | Group from composition+unit | `ARITH` |
| Bare carrier `Aut` = symmetric group | Informative symmetry without structure | Standard |
| Same invariants, non-isomorphic actions | Invariants lossless | Argument schema; not mechanised |
| Character not determining rep (general fields) | Character reconstruction in general | SUPPLIED / finite analogues |
| Non-surjective endomorphism moving unit | Unit invariance without hypotheses | §8.1 schema |
| Linear automorphism moving unit | Unit invariance for `GL` | Trivial schema |
| Zero algebra `1=0` | `ℂ1` always a line | `ARITH` |
| §8.3 rival algebras (dual vs split mechanised; componentwise, trivial-extension parametric) | Dimension+line+unitality select `G`/`M` | `KERNEL` `Rivals.dimension_unitality_line_do_not_select`; `FINITE` §1; parametric argument |
| Same character-table groups | Group from character table | SUPPLIED classical |
| Dimension/coefficient fibres R5–R7 | Reconstruction from numbers | §4 |
| Finite projection countermodels (equal reports, unequal demands) | Observational adequacy of lossy projections | `KERNEL` `LiftForget` countermodels; `FINITE` §3 counts; owner `O_blocks_factors` cited |

### Item 6 — Every justified compression

Justified (with charges): scalar-line transport of Euler identity
without global associativity (§7.2, `KERNEL` `Scalars.euler_transport`
+ `scalar_line_mul`); unit invariance from automorphism hypotheses
(§8.1, `KERNEL` `Unit.map_one_of_mul_pres_surj`); empty-generation
computation relative to stated notion (§6.2, `KERNEL`
`Unit.generated_empty` and contrasts); decomposition attribution separating `ARITH` dimension
from SUPPLIED irreducibility (§8.2); route input compression
Golay/Leech/Majorana-fusion as *input* size (§9) with machinery
charged. **Not justified:** poem-level compression `⟨∅⟩ → M`; character
as VOA compression; dimension as construction. Total verdict §12:
no net compression over conventional route.

### Item 7 — Imported dependencies

SUPPLIED/external, author/year/title level, not recomputed:
Griess 1982, "The friendly giant" (Griess algebra, `Aut ≅ M`, Monster
existence/order context); Frenkel–Lepowsky–Meurman 1988, *Vertex
Operator Algebras and the Monster* (`V♮`, character); Borcherds 1992,
"Monstrous moonshine and monstrous Lie superalgebras" (moonshine
proof); Conway–Norton 1979, "Monstrous moonshine" (conjectures);
Ivanov 2009, *The Monster Group and Majorana Involutions* (Majorana
axes); Hall–Rehren–Shpectorov axial algebras literature; ATLAS of
Finite Groups, Conway et al. 1985 (order, character data, `196883`
minimal faithful dimension context); Golay code `[24,12,8]` and Leech
lattice / Conway group standard facts; classical modular `j` expansion;
Maschke/Schur/character theory over `ℂ`; holomorphic VOA uniqueness
context §10. No page-level citations asserted.

### Item 8 — Verified Lean results

Standalone project `AlephMonster/` in this directory: core-only Lean,
**no Mathlib**, `lean-toolchain` = `leanprover/lean4:v4.35.0`, no
dependencies. Modules (8 — Genesis, LiftForget, Unit, Scalars,
Rivals, Moonshine, RoundTrip, Audit; justification in the root
header): 1,320 lines, **66 theorems**. Clean build
(`rm -rf .lake && lake build`, Lean 4.35.0): exit 0,
"Build completed successfully (11 jobs)"; also exit 0 under
Lean 4.33.0. Full log + `#print axioms` output in
`AlephMonster/BUILD_RECEIPT.txt`.
No `sorry`/`admit`/custom axioms (grep-verified; word hits are comments
stating absence). Axiom audit over 60 principal theorems: 23
axiom-free (including all 12 RoundTrip theorems), 3 `[propext]`, 1 `[propext, Quot.sound]`, 33
`[propext, Classical.choice, Quot.sound]` — the standard core
footprint inherited through core `Rat` lemmas, reported, not hidden.

Principal results by module: Genesis (4) — witnessed irreflexive
relation ⇒ distinct elements, no-unit and nonassociative finite ops.
LiftForget (7) — section/retraction, mutual-inverse ⇒ bijective,
`F∘L = id ⇏ L∘F = id`, nonunique lifts. Unit (10) — price of
admission: `generated_empty` = scalar line, zero-seeded/bare
contrasts, empty carrier admits no unital algebra, unit uniqueness,
automorphisms fix unit and (with scalar-linearity) the scalar line.
Scalars (10) — `-1 ≠ 1` in `Rat`, scalar line commutative/associative,
conditional `euler_transport` from priced `EulerTerm`. Rivals (16) —
dual vs split, `dimension_unitality_line_do_not_select`. Moonshine
(7) — graded dimension projection loses product; `196884` arithmetic
sanity labelled as such. RoundTrip (12) — typed F/U composition,
upper-edge tower iff, fibre-constant demand factorisation,
collision obstructions, complete fibre residual, FU/UF
independence witness; all axiom-free.

Exact controls `finite_witness.py` (Python 3.12.3, integers/`Fraction`
only, no floats): **44/44 PASS**, exit 0 — finite-exhaustive 21,
sampled-with-fence 21, arithmetic-sanity 1, supplied-external 1.
Receipt: `controls_receipt.txt`. Every section carries a
mutation/positive-detection control; one initial census expectation
(8/8 unit ops) failed on first run and was corrected to the enumerated
4/12 — the checker fired as designed. Sampled grid controls are
witnesses, not proofs over `ℚ²`; exact-over-`ℚ` claims rest on the
square-formula equation solving stated with those controls.

### Item 9 — Exact unresolved boundary

1. **Selection:** no Aleph-native obstruction selecting M over rivals (§11). Countermodel-exact only for named algebra constraints.
2. **Identification:** `Aut(G) ≅ M` / `Aut_VOA(V♮) ≅ M` imported;
   hypotheses verification for any Aleph-constructed object not done.
3. **Scalars:** `ℂ` admitted, not derived; analytic package priced,
   not constructed.
4. **Uniqueness:** character-level uniqueness of `V♮` fenced (§10);
   minimal sufficient package (§4.3) not proved minimal.
5. **Mechanisation:** dimension-2 rival core and finite projection
   countermodels are kernel-checked; the 196884 parametric rivals,
   same-`C`-different-`S`, same-invariants actions, and unitisation
   dimension are argument-level, labelled where used. Generic/Jordan
   rival schemas are unverified and not relied upon.
6. **Owners:** recovered at statement level (§2.1, 18 owners); PO
   manuscript body, `002_finite_obstruction_calculus` band, and
   search-only leads unfetched. Three-rule exhaustiveness is unproved
   in the estate and unclaimed here.

The Monster construction is therefore **partial**: vocabulary genesis
+ downward accounting + exact obstruction. Completion would require
either importing the selecting package openly (done, labelled) or
finding a new hindsight-free obstruction (not done, not claimed).

### Item 10 — Next smallest problem

**Recommendation:** mechanise the Majorana fusion-law interface and
the 2A-axis local algebra as a finite, exact-rational, core-only Lean
development: axis idempotence, eigenspace decomposition for a single
axis in a stated finite-dimensional model, fusion-rule closure checks
on the local algebra, Miyamoto involution from the `ℤ/2` grading —
with rival fusion tables as falsifying controls. Rationale: it is the
smallest package on the selecting side of the boundary (§9 route B)
that is finite-checkable without importing the Monster; success prices
exactly how much selection the fusion law alone performs, failure
locates the next obstruction. Alternatives, in order: (a) rival family
at arbitrary dimension `n` including `196884` with `Aut` distinction
mechanised parametrically; (b) formalise observational-adequacy
criterion for the character projection with finite countermodels.
Follow recommendation (Majorana interface) unless coordinator
reprioritises; all three are bounded and checkable.

---

## 14. Claim ledger (summary)

Full TSV: `claim_ledger.tsv` in this directory (48 data rows: poem
P1–P15, genesis G1–G17, downward D1–D9, routes R-A–R-D matching §9,
selection/compression/moonshine S1–S3; classification and
verification status as separate columns). Summary:

| ID | Claim | Relationship | Verification | Class |
|---|---|---|---|---|
| B01 | Poem P4 `196884=196883+1` | Integer identity | Recomputed | `ARITH` |
| B02 | P1 `M ≅ Aut_VOA(V♮)` | Identification | External | `SUPPLIED` |
| B03 | P2 character `= j-744` | Moonshine | External | `SUPPLIED` |
| B04 | Steps 1–14 genesis vocabulary | Construction | Argument + finite fragments | `KERNEL`/`FINITE` fragments; vocabulary owned §2.1 |
| B05 | Step 15 nonassociativity not forced | Rivals exist | §8.3 | `KERNEL` core + parametric argument |
| B06 | Nonselection from named algebra constraints | Spin-factor obstruction | §11 and F/U contract | Algebraic argument, not all itinerary axioms |
| B07 | Demand-relative loss on downward branches | Typed collisions | §4 and F/U contract | Mixed |
| B08 | Griess/VOA/Majorana packages sufficient | Identification | External | `SUPPLIED` |
| B09 | `⟨∅⟩=ℂ1` under unital generation only | Generation-relative | §6.2 | `KERNEL` `Unit.generated_empty` (Rat scalars) |
| B10 | Euler transport on scalar line, no global assoc. | Conditional consequence | §7.2 | `KERNEL` `Scalars.euler_transport` (priced Term) |
| B11 | `ℂ` not derived; char≠2 needed for P8 | Admission accounting | §3/§7 | Argument/`ARITH` |
| B12 | Unit invariant under algebra `Aut` (surjective) | Consequence | §8.1 | `KERNEL` `Unit.map_one_of_mul_pres_surj` |
| B13 | `G^M=ℂ1_G` equality | Needs irreducibility | §8.2 | `SUPPLIED`-dependent |
| B14 | `dim W=196883` | Dimension arithmetic | §8.2 | `ARITH` |
| B15 | `W` irreducible; `196883` minimal faithful | Rep theory of `M` | External | `SUPPLIED` |
| B16 | Rivals: same dim+line, different `Aut` | Non-uniqueness | §8.3 | `KERNEL` dim-2 + parametric argument |
| B17 | General character projection loss; specific moonshine fibre open | Conditional reconstruction | §10 + fence | Mixed/`SUPPLIED` |
| B18 | No net compression vs conventional | Accounting | §12 | Argument |
| B19 | Lift/Forget classification | Formalism | §5 | Definitions + `KERNEL` `LiftForget` core |
| B20 | Monster construction complete | — | **Not claimed** | — |

---

## 15. Fences

- **SUPPLIED:** every Monster/Griess/VOA/moonshine/Majorana/Golay/Leech
  fact in §§4, 9, 10, item 7. Author/year/title-level citations only;
  no page-level citation is asserted, and none should be added without
  fetching the source.
- **Unfetched:** PO manuscript body (285 KB; identity from README),
  `002_finite_obstruction_calculus` band, AuthIncompleteness
  satellites, search-only sameness/admission leads, 248's
  `finite_witness.py`. Owner absence claims bounded to fetched/
  searched scope (§2.1). Poster PNG not in commit (hash-fenced in the
  title block).
- **Unrun / argument-level:** parametric 196884 rivals, generic/Jordan
  schemas, same-`C`-different-`S`, same-invariants actions,
  unitisation dimension, `Aut`-is-a-group, definable-op automorphism
  argument — labelled argument where used, not receipts. Aggregate
  Aleph lake build / import-boundary / CI not run; the standalone
  project builds in isolation only. Monster-scale claims remain
  SUPPLIED.
- **Not established:** Monster construction complete; `ℂ` derived;
  selection from Aleph commitments; character-level uniqueness of
  `V♮`; minimality of any sufficient package; compression over
  conventional routes.
- **AuthorityEffect:** `None`. This paper authorises no state change,
  merge, retirement, or reuse. Review and integration remain with the
  coordinator and Jeremy.

---

## References (SUPPLIED, author/year/title level)

- Griess, R. L. (1982). "The friendly giant." *Inventiones Mathematicae*.
- Frenkel, I., Lepowsky, J., Meurman, A. (1988). *Vertex Operator
  Algebras and the Monster*. Academic Press.
- Borcherds, R. E. (1992). "Monstrous moonshine and monstrous Lie
  superalgebras." *Inventiones Mathematicae*.
- Conway, J. H., Norton, S. P. (1979). "Monstrous moonshine."
  *Bulletin of the London Mathematical Society*.
- Ivanov, A. A. (2009). *The Monster Group and Majorana Involutions*.
  Cambridge University Press.
- Conway, J. H., et al. (1985). *ATLAS of Finite Groups*. Oxford
  University Press.
- Hall, J. I., Rehren, F., Shpectorov, S. Axial algebras literature
  (Majorana/axial generalisation), SUPPLIED at author level.

*End. The failure point is §11: selection. It is stated, not concealed.*
