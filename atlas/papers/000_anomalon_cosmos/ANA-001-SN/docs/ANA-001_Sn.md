# ANA-001 — S(n): reports, counting, and arithmetic extensions

**Anomalon Cosmos · prepared 7 December 2026**

ANA-001 is the S(n) suite. Its purpose is to make precise when a reporting system can meet a demand using its existing resources, when a mathematical extension answers a previously impossible demand, and when a stated representation policy really requires additional symbols.

ANA-000 remains Pre-Genesis. This suite begins with explicitly supplied types, distinctions, reporting rules, and demands. It does not claim that Lean's mathematical background, the first carrier, or the first distinction has been generated from nothing. The connection from ANA-000 to these supplied interfaces remains a separate design obligation.

This document replaces the uploaded README and serves as the suite's single English explanation. The Lean files contain the definitions and proofs; `verify.py` performs a fresh build, audits theorem dependencies, and runs separately identified finite arithmetic checks. `provenance.json` records the sources and transformations. Old prompt transcripts and duplicate source copies are not needed in the active suite.

## 1. What S(n) means here

S(n) names the problem of developing a symbol system through successive reporting demands. It is not yet one universal numerical recurrence. The suite contains several precise models of that problem, and their assumptions determine their conclusions.

**MSS-N means Minimum Symbol System.** A minimum is meaningful only after specifying the task, the allowed expressions, the reader, the admissible extensions, and the cost being minimized. A minimum in one such class does not automatically remain a minimum when the class changes.

Three numbers must be kept separate:

| Quantity | Plain English meaning | Example |
| --- | --- | --- |
| Number of values or distinctions | How many different answers must remain distinguishable? | The values 0, 1, and 2 are three answers. |
| Number of glyph types | How many different marks are in the alphabet? | The alphabet `{mark, delimiter}` has two glyph types. |
| Number of glyph occurrences | How long is an expression? | `|||#` uses four occurrences of two glyph types. |

An unlimited supply of longer words can represent more values without increasing the alphabet. Conversely, a policy allowing only one glyph per answer ties the number of answers directly to the alphabet size. Neither policy should be silently substituted for the other.

The `n` in a particular tower is its stage index. It is unrelated to the `001` in the chapter identifier ANA-001. The arithmetic constructions below all belong to this ANA-001 suite; they are not assignments of later ANA chapter numbers.

## 2. The three kinds of assumptions

The suite keeps three kinds of commitments visible.

**The host mathematics.** Lean supplies types, propositions, equality, inductive definitions, recursion, natural numbers for external accounting, and quotient machinery. The proofs are checked inside that host. Some use propositional extensionality or the standard quotient soundness principle. A small dependency footprint does not mean the host itself has disappeared.

**The chosen representation.** A tally has an empty constructor and an extension constructor. Integers use pairs of tallies modulo a specified equivalence. Gaussian integers use pairs of integers. Encoders use specified alphabets and parsing rules. These are declared constructions whose consequences are proved.

**The demand and comparison class.** A task states what an answer must distinguish. A capacity law bounds the expression space. An extension class says which repairs count as admissible. Universal properties compare structures preserving specified operations and embeddings. These assumptions are part of the result, not preliminary clutter to omit from its English statement.

This separation lets us say both that a theorem is proved and that its applicability depends on a policy choice.

## 3. First reports: what is actually forced?

The starting example concerns reporting the count of an empty repertoire and then counting a repertoire that retains that report. `FirstReports.lean` supplies a report carrier, a label carrier, two distinct labels, two meaning maps, a counting readout, and an optional initial report. The words “zero” and “one” identify those supplied labels; their distinction is an assumption.

The four terms are:

1. **Report:** an initial report exists and denotes the empty-repertoire label.
2. **Retain:** that report is included in the next repertoire being counted.
3. **Preserve and distinguish:** any initial report keeps its earlier meaning; if the next repertoire contains a report, its count is the other label.
4. **Renew successfully:** a report exists for that new count.

If all four terms hold, the renewed report must differ from the retained report. The retained report stays labelled `cZero` and the renewed report is labelled `cOne`. One report cannot retain the first meaning and simultaneously serve as the distinct second meaning. The integrated library proves this as `first_four_terms_force_second_distinct_report` in `../lean4/SnArithmetic.lean`.

The theorem constrains the supplied carrier. It does not construct that carrier from emptiness. The first and fourth terms assert successful reporting, not merely requests that might remain unanswered.

### Why each term matters

The suite contains four one-term omission controls:

| Omitted term | What the example does | Result |
| --- | --- | --- |
| Initial successful report | Provides a one-element carrier but emits no initial report; its sole element can still answer the renewed empty count. | The other three terms hold without two distinct reports. |
| Retention | Keeps the initial report outside the counted repertoire. | The repertoire stays empty and the old answer suffices. |
| Meaning preservation/distinction | Rebinds the same report to the second meaning. | One carrier element is reused. |
| Renewed successful report | Retains the initial report and its meaning in a one-element carrier. | No successful report of the renewed count exists. |

The first row is a repair added in this suite. The uploaded empty-carrier example failed both the report term and the renew term. It remains the empty-carrier boundary `cm_fa_drop_report_empty`: retain and distinct hold, and both reporting terms fail. It does not isolate the report term. The one-element repair is `cm_fa_drop_report_only_singleton`: that carrier fails only the report term, while retain, distinct, and renew hold. The retain omission is `cm_fa_drop_retain_external`. It fails only retain, and it does not state that `T_report` of the empty carrier equals itself. The distinct and renew omissions are `cm_fa_drop_distinct_rebind` and `cm_fa_drop_renew_one_shot`; each fails only that one term on a one-element carrier. All five theorems are proved in the integrated `SnPresentation` module `../lean4/SnArithmetic.lean`.

These omission tests concern the four bundled terms as stated. They are not a proof that this is the globally shortest possible axiomatization.

### First admission needs its own transition rule

There is no function from an inhabited input type to an empty report type. The later `LawfulLift` contract also contains a total forgetting map from the new expression space back to the old one. Such a map cannot return an old expression when the old expression space is empty and the new one is inhabited.

The suite replaces an uploaded theorem with impossible starting premises by `empty_expr_no_lawful_lift_to_unit`. Its two stages genuinely exist because their input type is empty; nevertheless, the total forgetting requirement blocks their proposed lift at every cost. Paying for one new glyph does not repair this type-level obstruction.

The practical implication is precise: initial admission and later refinement cannot simply be assumed to share this unchanged total-forgetting contract.

## 4. Counting a growing repertoire

`Counting.lean` defines `Tally` using two constructors: an empty tally and extension of a tally. Its addition, multiplication, cancellation, and order properties are developed for that carrier. A later comparison proves agreement with Lean's natural numbers. Finite tests and accounting sections also use Lean's `Nat` and `Fin`; the whole module is not advertised as free of those host types.

A repertoire records distinct retained items. The particular consecutive tower begins:

| Stage | Retained values | Count | Is that count already retained? |
| --- | --- | --- | --- |
| 0 | Empty repertoire | 0 | No |
| 1 | 0 | 1 | No |
| 2 | 0, 1 | 2 | No |
| 3 | 0, 1, 2 | 3 | No |

The general results are `repCount_tower`, `tower_mem_iff`, and `not_mem_tower`. The count of the stage-n repertoire is n, while its members are exactly the earlier tallies. Admitting that count answers the previous repertoire's question; asking again creates the next question under this construction.

This is a property of the consecutive, preserved construction. An arbitrary repertoire need not behave that way: `{0, 1, 3}` contains three members, and its count 3 is already a member. That counterexample stays in the suite because it prevents the claim “self-counting always forces growth.”

The natural-number characterization fixes a starting point and an extension operation and requires separation from the starting point, injectivity of extension, and generation from the starting point. Within that class, the tally model is characterized by the corresponding structure-preserving maps. Without generation, for example, an unrelated extra component can remain in the carrier.

## 5. A concrete minimum that is attained

`Framework.lean` makes a reporting problem explicit. A task has a report map and a required answer map. An obstruction consists of two inputs with the same report but different required answers. A decoder receiving only that report cannot answer both correctly.

A stage declares a glyph count, an expression type, and a report map. `HasCapacity cap S` requires an injective code from the entire expression space into `Fin (cap S.glyphCount)`. This connects the claimed capacity with an actual mathematical bound. A glyph counter on its own is insufficient.

For the special policy `cap(g) = g`, a stage with n+1 glyphs cannot distinguish n+2 required answers. The finite pigeonhole proof gives a collision. A canonical stage with expressions `Fin (n+1)` can be extended to expressions `Fin (n+2)`, retaining the old expression embedding and resolving the full identity task. The exhibited cost is one. Every admissible resolving lift in that specified class costs at least one.

Thus `ch03_counting_forces_minimal_lift` gives an **attained exact cost-one result**. This is stronger than merely saying that a minimum, if one exists, would be unique.

There are two limits to its use. First, the capacity law is supplied; unrestricted words do not satisfy it. Second, `ch03_bridge_tower_exact_obstruction` bundles distinct consecutive counts, an obstruction at an arbitrary supplied stage, and a repair of a separate canonical stage. It contains no equation identifying the arbitrary stage with that canonical stage. The exact canonical repair is valid; a transport theorem repairing every arbitrary obstructed stage is still open.

## 6. Arithmetic extensions driven by specific demands

The suite develops this algebraic sequence:

\[
\mathbb{N}\longrightarrow\mathbb{Z}\longrightarrow\mathbb{Z}[i]
\longrightarrow\operatorname{Frac}(\mathbb{Z}[i])=\mathbb{Q}(i).
\]

Each arrow preserves the earlier arithmetic through an explicit embedding. Each construction meets a stated demand that the previous carrier cannot meet. The sequence is a collection of proved constructions; the package does not yet derive every arrow from one automatic MSS-N selection algorithm.

### Integers: resolve balances

Tallies cannot solve every balance equation. For example, three plus a tally cannot equal one. `Integers.lean` represents a balance by a pair `(a,b)` of opposing contributions and identifies `(a,b)` with `(c,d)` when `a+d=c+b`.

The raw records remain distinct: `(1,1)` and `(0,0)` are different records. The quotient identifies their net balances. Transitivity of the equivalence uses cancellation; the module includes a counterexample showing why an arbitrary noncancellative operation is insufficient.

The resulting `BalInt` has addition, opposition, multiplication, faithful tally embedding, normalized signed forms, and unique solutions to balance equations. Its universal property says that compatible maps into the specified target structures extend uniquely while preserving the fixed data. A comparison identifies it with Lean's integers.

One interface detail matters: `bInt_sufficient` receives an explicit inverse operation and its inverse laws. The separately named condition `I_inv` merely asserts that inverses exist. This suite does not claim that the theorem has already extracted the former data from the latter proposition without additional work.

### Gaussian integers: resolve a square root of minus one

No integer satisfies `x²+1=0`. `GaussianIntegers.lean` uses pairs of integers, written `a+bi`, and defines addition and multiplication so that the chosen `i` satisfies that equation.

It proves ring laws, faithful integer embedding, conjugation, a multiplicative norm, and absence of zero divisors. Its universal property fixes the integer embedding and the selected root. Fixing that root matters: exchanging `i` and `−i` changes the chosen structure map.

These are Gaussian integers, not the complete complex numbers. In particular, the module proves there is no Gaussian integer z with `2z=1`.

### Gaussian rational fractions: resolve nonzero division

`GaussianRationals.lean` represents fractions with Gaussian integer numerators and nonzero denominators. Two records represent the same fraction when their cross products agree. The equivalence and operations depend on the integral-domain properties already established; a zero-divisor counterexample explains the need for those conditions.

The constructed field has faithful Gaussian embedding, division by nonzero elements, conjugation, norm identities, canonical reduced representations, and a localization universal property. It supplies one half and proves that `a·z=b` has a unique solution whenever a is nonzero.

Denominator rationalization expresses each value using real and imaginary integer components over a nonzero integer denominator. This is the algebraic content behind the notation Q(i).

The field still has limits: `snGaussRat_no_sqrt_two` proves that no element squares to two. Adjoining one such algebraic root would be a further extension; it would not, by itself, produce every algebraic number or an analytic completion.

## 7. Representation policies and glyph costs

The arithmetic carrier and the syntax used to name it are different design choices. The supplied encoders make the distinction concrete.

| Representation policy | What is proved or constructed | Appropriate conclusion |
| --- | --- | --- |
| One glyph per answer | Exact finite threshold `g1_exact_threshold` | n distinct answers require at least n available glyphs in this policy. |
| Delimited unary tallies | Injective, prefix-free two-glyph encoding | Arbitrarily large tallies can use a fixed alphabet and longer words. |
| Fixed-width binary words | Width bound in the specified binary family | Available width constrains distinguishable answers. |
| Signed unary integers | Injective three-glyph encoding | An explicit representation with a sign glyph exists. |
| Paired unary integers | Injective two-glyph encoding | Integers can also be encoded without enlarging that alphabet. |
| Signed Gaussian pairs | Injective four-glyph encoding | A separator-based representation exists. |
| Paired unary Gaussian values | Injective two-glyph encoding | Additional arithmetic components do not alone force new glyph types. |
| Signed Gaussian rational forms | Injective five-glyph encoding | A fraction-separator representation exists. |
| Unary encodings of canonical rational components | Injective two-glyph encoding | The fraction field can be encoded using the same two glyph types. |

Three uploaded theorem names suggested universal zero-new-glyph impossibility. Their statements establish the narrower, useful facts that minus one is outside the tally image, i is outside the integer image, and one half is outside the Gaussian integer image. They have been renamed accordingly:

- `neg_one_not_in_tally_image`
- `imaginary_unit_not_in_integer_image`
- `half_not_in_gaussian_integer_image`

To establish a positive glyph minimum for a particular syntax policy, a further theorem must quantify over its rival encoders and readers. It must connect “zero added glyph types” to the restriction that makes the desired value unavailable. Counting the symbols in one successful encoding establishes an upper bound, not a general lower bound.

Other resources may matter alongside glyph types: word length, parsing rules, expression constructors, retained information, and permitted changes in meaning. This suite exposes examples of those tradeoffs; it does not combine them into a proved universal cost vector.

## 8. Information boundaries and tower policies

### Reports cannot recover distinctions they discard

`ReportBoundary.lean` replaces missing legacy wrappers with six direct proofs. A report collision blocks a total decoder for a differing answer. Coarsening the report cannot repair that collision. Any successful additional coordinate must distinguish the displayed collision; an additional coordinate computed only from the same old report cannot do so.

The module also proves factorization through the quotient identifying inputs with equal reports exactly when the required answer is constant on those classes. This uses the equality kernel of a function, which is a genuine equivalence relation. It does not authorize quotienting an arbitrary comparison relation.

There remains a distinction between a quotient of actual inputs and a total decoder on every element of a larger report type. Unused reports can create additional obligations. Likewise, `SigmaRepImage` in `TowerPolicies.lean` stores the original input as a witness. Its renamed `witness_carrying_image_has_decoder` simply reads that witness. It is correctly identified as a stronger input package, not a solution to report-only decoding.

### Symmetry limits invariant readers

`CarrierBoundary.lean` retains the small carrier and symmetry controls. An irreflexive relation with a witness requires distinct endpoints. A Boolean swap preserves the symmetric distinction relation. A reader unchanged by swapping the two endpoints gives them the same result.

The last result concerns an invariant reader. It does not forbid every equivariant reader: a target may itself carry a matching swap. Nor does the existence of a two-point model show that the model was generated from ANA-000.

### Extension bookkeeping must match actual capacity

`TowerPolicies.lean` includes `CertifiedStage`, tying stages to capacity witnesses, and examples showing why a numerical glyph count alone is inadequate. It distinguishes an expression retraction from a forgetting map and examines the extra compatibility assumptions needed to relate them. Agreement only on currently observed reports is weaker than agreement on every old expression.

It also preserves useful policy controls: equal immediate costs can lead to different later costs; a finite injective process can stabilize; and a diagonal predicate can exceed a proposed enumeration. None of these facts by itself supplies a universally admissible demand or a mandatory positive glyph increment.

The subset-naming family is explicitly scoped. Its `SubsetSchedule` assumes an initial value and a growth range, and defines a numerical backlog using `2^S−S`. Results about frugal and greedy schedules are results inside that family. They do not show that every symbol system has exactly that backlog or follows that recurrence.

## 9. Optional material and the analytic boundary

The main import excludes the packet and abstract-profile examples. They remain available through `Anomalon.ANA001.Optional` because they contain distinct conditional results worth keeping outside the central argument.

`PacketContracts.lean` preserves the supplied counter and packet examples. Its `LicensedLift` assumes index growth, a decreasing natural-number budget, and increasing total declared mass. Those fields are not a derivation of new mathematical structure. They do not ensure preservation of every old symbol or witness. A strictly decreasing natural-number budget also bounds a chain by its starting budget.

The packet contract compares six string fields. Soundness of successful output does not imply that an output always exists: a compiler returning `none` everywhere satisfies that implication vacuously. An authority enum is metadata, not proof of a mathematical claim.

`TowerProfiles.lean` preserves arithmetic progressions and conditional report/profile examples from `TowerZeta.lean`. A positive fixed delta gives a growing arithmetic profile because that delta is supplied. The field named `zetaAt` is an arbitrary integer-valued function, and Boolean fields with certification-related names are still Boolean fields. These definitions establish no analytic zeta function, convergence result, or Riemann Hypothesis claim.

Within the arithmetic module, `heron_step_residual` proves the exact identity

\[
H(x)=\frac12\left(x+\frac2x\right),\qquad
H(x)^2-2=\frac{(x^2-2)^2}{4x^2},\quad x\ne0.
\]

It does not prove convergence or even that the residual decreases for every nonzero starting value. For example, x=1/10 gives H(x)=201/20: the absolute residual increases from 199/100 to 39601/400. The new finite checks include this counterexample so that the identity is not silently promoted to a contraction claim.

A future analytic project must choose an order or norm, initial conditions, iteration bounds, and a completion construction. Appropriate routes include completing Q to R and then adjoining i, or completing Q(i) in a specified complex norm. A field-embedding chain Q(i)→R→C is not appropriate: the image of i would have to square to −1 in R. This suite implements neither analytic completion route.

## 10. Useful questions and their current answers

| Question worth retaining | Current answer |
| --- | --- |
| Can the first report be reused for the renewed count? | Only if at least one of the four stated terms fails; with all four, the reports differ. |
| Does counting any repertoire force another value? | No. The consecutive construction does; `{0,1,3}` is a counterexample to the unrestricted claim. |
| Is there a concrete attained S(n) minimum? | Yes: cost one for the canonical finite counting task under the stated capacity and admissibility rules. |
| Are negative, imaginary, and fractional values already in the preceding carrier? | The displayed obstruction values are absent; the constructed extensions supply them. |
| Does each new arithmetic carrier require a new glyph type? | No universal conclusion follows. Fixed two-glyph encodings are constructed. |
| Can processing a colliding report recover the missing answer? | No. A useful augmentation must separate the relevant collision. |
| Does a tower record guarantee continuing growth? | No. A stationary witness tower exists without an added demand and capacity obligation. |
| Does the fraction field supply the continuum or prove convergence? | No. It lacks a square root of two, and the Heron result is an algebraic identity. |

These are the questions and answers to retain as active knowledge. Their earlier prompt wording is unnecessary once the precise statement, proof, counterexample, and scope are preserved here and in the modules.

## 11. Next questions to ask

The next work should close interfaces between established results, with an explicit success condition for each question.

1. **What admits the first expression?** Define an initial-admission contract that can move from an empty expression carrier to an inhabited one. Exhibit an actual example and state how its laws connect to later refinement. The existing total forgetting map cannot be retained unchanged for this step.

2. **Can the counting repair target the stage it obstructs?** Either prove a transport theorem tying an arbitrary stage and its report map to the canonical construction, or state the bridge wholly for the canonical stage. An obstruction for one stage and a repair for another do not close this obligation.

3. **How do finite counting problems assemble into one evolving system?** The finite examples have growing input domains. Specify their inclusions, demand transport, stage maps, capacity certificates, and minimum certificates. Show that the stationary blind tower fails the resulting requirements.

4. **Which grammar policies justify a positive fresh-glyph minimum?** Define the permitted reader and competing encoders for the sign, imaginary-separator, and fraction-separator policies. Prove the lower bound in that class or retain a zero-new-glyph counterexample. State any word-length or parsing costs separately.

5. **What is the intended constructive integer interface?** Either include inverse operations as explicit data in the comparison structures or bridge the existential inverse proposition to the required data. Make the theorem's assumptions and the advertised demand basis coincide.

6. **When is an actual report-only decoder available?** Extend the quotient result to the intended realized-report interface, with explicit assumptions for selecting representatives or constructing outputs. If a total decoder on unused reports is required, state and meet that obligation too. A stored original input does not count as recovered information.

7. **Which analytic extension, if any, belongs in a later chapter?** Only after the finite interfaces are settled, choose a seed and norm/order for Heron iteration and prove well-definedness, quantitative bounds, and convergence in the chosen completion. Keep that work separate from the algebraic identity already proved.

## 12. File map and how to use the suite

All substantive Lean declarations live under `Anomalon.ANA001`. Familiar child namespaces such as `FirstAdmission`, `SnNat`, `SnInt`, and `SnGaussRat` remain so that the proof organization is recognizable.

| File under `Anomalon/ANA001/` | Responsibility |
| --- | --- |
| [Prelude.lean](Anomalon/ANA001/Prelude.lean) | Shared apartness interface. |
| [FirstReports.lean](Anomalon/ANA001/FirstReports.lean) | Four reporting terms, the two-report theorem, and omission controls. |
| [Framework.lean](Anomalon/ANA001/Framework.lean) | Tasks, stages, lawful lifts, capacity, pigeonhole reasoning, and the attained canonical minimum. |
| [Counting.lean](Anomalon/ANA001/Counting.lean) | Tallies, finite repertoires, consecutive self-counting, natural arithmetic, and encoders. |
| [Integers.lean](Anomalon/ANA001/Integers.lean) | Balance quotient, integer operations, inverse demands, and presentations. |
| [GaussianIntegers.lean](Anomalon/ANA001/GaussianIntegers.lean) | Chosen root of minus one, Gaussian arithmetic, norms, and encoders. |
| [GaussianRationals.lean](Anomalon/ANA001/GaussianRationals.lean) | Fraction field, normal forms, nonzero division, square-root obstruction, and Heron identity. |
| [TowerPolicies.lean](Anomalon/ANA001/TowerPolicies.lean) | Capacity certificates, information preservation controls, and scoped schedules. |
| [CarrierBoundary.lean](Anomalon/ANA001/CarrierBoundary.lean) | Small-carrier and swap-invariance controls. |
| [ReportBoundary.lean](Anomalon/ANA001/ReportBoundary.lean) | Collision, quotient factorization, coarsening, and augmentation theorems. |
| [PacketContracts.lean](Anomalon/ANA001/PacketContracts.lean) | Optional packet and counter contracts. |
| [TowerProfiles.lean](Anomalon/ANA001/TowerProfiles.lean) | Optional arithmetic profiles and conditional wrappers. |

For the archived central development, import `Anomalon.ANA001`. To include the optional examples, also import `Anomalon.ANA001.Optional`. That archived suite was compiled with Lean `4.33.0` and has no Mathlib dependency. The integrated `SnPresentation` library in `../lean4` assigns `ANA-001` to `S(n)` and is pinned to `leanprover/lean4:v4.35.0`. `verify.py` supplies the recorded build and audit procedure for the archive.

After extracting the package and making the pinned Lean compiler available, run:

```bash
python verify.py --lean /path/to/lean
```

The verifier uses Python's standard library. Its receipt separates kernel-checked Lean proofs from bounded executable arithmetic checks. Consult its command-line help for the supported finite-only and output options. A finite-only run must not be reported as a successful Lean verification.

The input-to-output dispositions are:

| Uploaded file | Disposition |
| --- | --- |
| `SnArithmetic.lean` | Split into eight core modules; selected statement, naming, and explanation repairs are recorded in provenance. |
| `SnTower.lean` | Preserved as `CarrierBoundary.lean`, with the invariant-classifier name corrected. |
| `SnTower_legacy.lean` | Omitted as a normalized duplicate of `SnTower.lean`. |
| `ShadowFactorization.lean` | Six ideas proved directly in `ReportBoundary.lean`; missing legacy dependencies removed. |
| `PrimitiveDifference(4).lean` | Omitted: the attachment contains only an import of an unavailable implementation. Its absent contents are not claimed to have been reconstructed. |
| `SLevel.lean` | Preserved as optional `PacketContracts.lean`. |
| `TowerZeta.lean` | Preserved as optional `TowerProfiles.lean`, with its import resolved and its scope explained. |
| `verify_sn_arithmetic(1).py` | Reworked as the suite verifier, with actual coverage checks and honest finite-test labels. |
| `sn_arithmetic_receipt.json` | Used as historical input, superseded by this suite's fresh, source-bound verification receipt. |
| Uploaded README | Superseded by this single guide. |

The uploaded originals were left intact. The package is a new organized deliverable; it does not claim to have deleted or committed files in the GitHub repository.

## 13. Verification record

The final recorded result is in [verification/receipt.json](verification/receipt.json). It identifies the compiler, source hashes, module build results, theorem inventory, dependency footprints, and finite checks. The audit covers public theorem declarations throughout both the central and optional modules, including same-line attributed theorems; it is not limited to the uploaded selection of 203 names.

The uploaded arithmetic file contains 348 public theorem declarations. Reorganization alone does not change what their proofs establish. The changes described above add a genuine first-term independence witness, replace the vacuous empty-stage control, and make several names or interfaces match their actual conclusions. The integrated retain omission `cm_fa_drop_retain_external` does not state that `T_report` of the empty carrier equals itself. The direct report-boundary proofs replace wrappers whose implementations were absent from the uploads.

**Fresh run status: PASS.** The archived sources recorded in this guide were compiled sequentially with Lean `4.33.0`, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`, and warnings treated as errors. The integrated library in `../lean4` is a separate pin, `leanprover/lean4:v4.35.0`.

| Verification item | Recorded result |
| --- | --- |
| Modules compiled from fresh suite outputs | 14: twelve substantive modules and two aggregate imports. |
| Explicit public source theorems | 416, all present as theorem declarations in Lean's environment and all dependency-audited. |
| Additional nonprivate theorem constants generated by Lean | 492, also dependency-audited; these are generated support facts, not 492 additional independent research results. |
| Total audited theorem constants | 908. |
| Private source theorems | 35, compiled with their modules and excluded from the public theorem count. |
| Custom source-module axiom declarations | None found by the environment inspection. |
| Unexpected axioms, `sorryAx`, or `Classical.choice` in audited dependencies | None. |
| Exact finite Python check groups | Seven passed, including the repaired one-term first-report control and the Heron residual-increase example. |

Among the 416 explicit public source theorems, 201 have no reported axiom dependencies, 39 use only `propext`, 42 use only `Quot.sound`, and 134 use both. The permitted dependency set is those two standard principles. The environment and footprint inventories, generated `Audit.lean`, raw logs, and hashes are included so these counts can be checked and reproduced.

Compilation verifies proof terms for their exact statements and assumptions. Finite Python checks provide reproducible arithmetic examples and regressions; they do not establish universal results. Neither kind of verification establishes that these supplied mathematical interfaces are the unique possible design of the Anomalon Cosmos.
