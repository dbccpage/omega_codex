# Genesis Reconstruction

## A working notebook for Jeremy, ChatGPT, Codex, Gemini, and Grok

**Edition:** 0.2 — November 27, 2026 (incorporating PR #610 seed review updates over Edition 0.1)  
**Source:** [`dbccpage/19L57G1`](https://github.com/dbccpage/19L57G1/tree/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation)  
**Pinned revision:** `f7bc4af97ed616c9f03c791dc038ae65146bd9ff`  
**Pinned toolchain:** `leanprover/lean4:v4.33.0`  
**Canonical packet directory:** `education/4_genesis_primitives/omega_codex_eschaton/`  
**Scope of this edition:** the first comparison, agreement, quotient, and descent lessons; a reviewed extension about retaining maps after closure; runnable `lesson_checks.py` and `machine_context.json` companions; and links to the reproducible Lean `v4.33.0` replay (`_ow/oc_eschaton/replay_three_point.py`). The complete sealed reconstruction remains in progress.

## 1. What we are reconstructing

Jeremy's motivating question is:

> What must already hold on terms between the parties for something and nothing to constitute distinguishable alternatives?

Our mathematical work proceeds one explicit step at a time. At each step we ask: what terms are supplied, why are they useful, what follows from them, and which stronger conclusion remains unsupported?

Reconstructing on explicit terms means making every dependency visible, including the formal host language in which the argument is expressed. Lean supplies types, functions, propositions, equality, and proof rules. A particular theorem then uses particular data and hypotheses (`holds_on`). A physical interpretation adds another claim about what those mathematical terms represent.

For example, writing `X : Type` supplies an input type for a mathematical interface. It does not establish that Cosmos is contained in an external set of already existing objects. Nor does the declaration by itself say that `X` has an inhabitant or two distinct inhabitants. We record the formal term without silently turning it into a physical assertion.

At the pinned revision, `lean4/Derivation/` contains **75 Lean files**: `lean4/Derivation.lean` directly imports **62 modules**, `G1Class` additionally imports `Derivation.LocalStrategy`, and `lean4/ParkedAudit.lean` covers **12 parked modules** (alongside **483 Lean files** across **102 Lean-bearing folders** within **127 immediate folders / 2,915 tracked files** under `research/`). Those are metadata inventory counts, not a claim of completed review. This packet's [`machine_context.json`](machine_context.json) lists all 62 umbrella imports in exact source order together with `LocalStrategy` and the 12 parked modules. Their complete dependency graph and full educational coverage are reconstructed slice by slice under [`EPIC_OMEGA_CODEX_ESCHATON.md`](EPIC_OMEGA_CODEX_ESCHATON.md).

The first teaching route is a small self-contained entrance through `DiffInterface` and `ObsDescent`, which we have already discussed. Its order is pedagogical; it is not presented as the import order of the entire estate.

## 2. The documentation pattern

Every reconstructed step should answer the following questions in one place.

| Part | Required content |
|---|---|
| Question | What do we want to compare, preserve, recover, or change? |
| Terms | Types, functions, predicates, data, and proof obligations actually used. |
| Construction | The exact definition, with every symbol explained. |
| Result | The quantified mathematical statement and exact Lean identifier. |
| Reason | A readable derivation, followed by a walkthrough of the proof when useful. |
| Example and counterexample | A small model that works and a specific tempting inference that fails. |
| Verification | Source revision, finite Python check, Lean execution status, and reported axiom dependencies. |
| Boundary and next question | What has not followed, and the next choice for us to examine. |

A source definition, a mathematical consequence, a finite example, a new proposal, and a physical interpretation receive distinct descriptions. A model should be able to reuse a result without importing a broader claim accidentally.

In particular, a **proof field** is not a newly declared global axiom. To construct an instance of a Lean structure, its proof fields must be filled with proofs. A theorem about every instance may use those proofs. We must show where each concrete instance obtains them.

## 3. Lesson 000 — Before an observer: a comparison and a verdict

### The question

What must we supply to say that two inputs have zero difference under a specified rule?

### The terms

\[
\delta:X\to X\to R,\qquad \operatorname{Zero}:R\to\mathrm{Prop}.
\]

| Symbol | Meaning |
|---|---|
| `X` | Type of inputs. |
| `R` | Type of comparison results. |
| `delta x y` | Result produced by comparing these inputs. |
| `Zero r` | Proposition that result `r` counts as zero. |
| `ZeroRel O x y` | The source's name for `O.Zero (O.delta x y)`. |

Define agreement under the supplied comparison by

\[
x\sim y\quad:\!\iff\quad \operatorname{Zero}(\delta(x,y)).
\]

There is no subtraction in this definition. There need not be a distinguished numerical zero. Multiple comparison results may satisfy `Zero`.

There is also no general computational decision procedure in these two types. `Zero : R → Prop` does not itself provide `Decidable (Zero r)`. Our Python examples use computable predicates on explicit finite domains; that is part of those examples.

### A comparison result and its zero verdict carry different information

Supply the report function

\[
v(A)=\mathrm{red},\quad v(B)=\mathrm{red},\quad v(C)=\mathrm{blue}.
\]

The source's `kernelObs` uses

\[
\delta(x,y)=(v(x),v(y)),\qquad
\operatorname{Zero}(u,w)\iff u=w.
\]

Then

\[
\delta(A,B)=(\mathrm{red},\mathrm{red})\ne
(\mathrm{blue},\mathrm{blue})=\delta(C,C),
\]

although both results satisfy `Zero`.

```python
view = {"A": "red", "B": "red", "C": "blue"}

def delta(x, y):
    return view[x], view[y]

def zero(result):
    return result[0] == result[1]

assert delta("A", "B") != delta("C", "C")
assert zero(delta("A", "B")) and zero(delta("C", "C"))
```

**Reading:** The reports agree under this rule. That statement does not say that every piece of information about the inputs agrees.

### What has not yet followed

An arbitrary `delta` and `Zero` need not make agreement reflexive, symmetric, or transitive. Those are separate requirements.

| Relation on a supplied finite domain | Reflexive? | Symmetric? | Transitive? |
|---|---:|---:|---:|
| Always false, on `{0}` | No | Yes | Yes |
| `x ≤ y`, on `{0,1}` | Yes | No | Yes |
| `abs(x-y) ≤ 1`, on `{0,1,2}` | Yes | Yes | No |

Each is expressible as a raw comparison: let `delta(x,y)=(x,y)` and let `Zero` apply the indicated relation to the pair. They cannot be installed unchanged as `DiffObs` instances because each lacks one required law. The script in this packet checks all three examples.

### The next construction: a lawful observer

The source requires:

```lean
structure DiffObs (X R : Type) where
  delta : X → X → R
  Zero : R → Prop
  zero_refl : ∀ x, Zero (delta x x)
  zero_symm : ∀ {x y}, Zero (delta x y) → Zero (delta y x)
  zero_trans : ∀ {x y z},
    Zero (delta x y) → Zero (delta y z) → Zero (delta x z)
```

The first two fields supply the comparison. The remaining fields supply proofs of its agreement laws. `zeroRel_equivalence` assembles those proofs into an `Equivalence` witness. It does not derive the laws for every imaginable comparison.

For `kernelObs v`, the proofs come from equality of reports: reflexivity of equality, reversal of an equality, and composition of equalities. No separate empirical assertion about all observers is needed to prove this mathematical construction.

**Source:** `DiffInterface.DiffObs`, `ZeroRel`, `zeroRel_equivalence`, `kernelObs`, `kernel_zeroRel` in [DiffInterface.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/DiffInterface.lean).

**Question for Jeremy:** Which of these laws belongs to the distinction you have in mind, and which becomes necessary only when you want to replace inputs by agreement classes?

## 4. Lesson 001 — What may we forget?

### Quotient

With the equivalence proof available, `obsSetoid O` packages the relation and its laws; `ObsQuotient O` forms its quotient. In the example, the classes are

\[
\{A,B\},\qquad\{C\}.
\]

`ObsDescent.obsQuotient_mk_eq_iff` establishes

\[
[x]_O=[y]_O\iff x\sim_O y.
\]

Forming a quotient does not delete the source type or destroy an existing database table. The recoverability question concerns a downstream operation given only the class. If additional source data remain available, that is additional input to the operation and must be represented explicitly.

The SQL analogy is precise when stated this way:

```sql
SELECT report FROM cards;
```

The result retains `red, red, blue` as an unordered SQL multiset but omits card identity from its columns. It is not itself the one-object-per-class quotient: SQL projection retains duplicates here. The query also does not delete the original table.

### Descent

A question is a supplied function `q : X → A`. The exact condition for answering it from a class alone is

\[
\operatorname{ClassConstant}(O,q)
\iff
\forall x,y,\ x\sim_O y\Longrightarrow q(x)=q(y).
\]

Let `π(x)=[x]`. The existence and uniqueness results together give

\[
\bigl(\exists!\,\bar q:X/{\sim_O}\to A,\quad
\bar q\circ\pi=q\bigr)
\iff\operatorname{ClassConstant}(O,q).
\]

Why necessary? Equal classes are the same input to `q̄`, so their answers must agree. Why sufficient? Define `q̄([x])=q(x)`; class-constancy makes this independent of the representative. Why unique? Every quotient element has a representative.

“Is the card red?” descends. “Is the card A?” does not: it would require the same class to return both `True` and `False`.

**Source:** `ObsDescent.ClassConstant`, `descend_exists_iff`, `descend_unique`, and `obsQuotient_mk_surjective` in [ObsDescent.lean](https://github.com/dbccpage/19L57G1/blob/f7bc4af97ed616c9f03c791dc038ae65146bd9ff/lean4/Derivation/ObsDescent.lean).

> You may forget which card it was,  
> provided every question you keep  
> agrees within its pile.

### The maintained observer

Lay out three cards. A and B are red, C is blue. Cover the letters. Which questions can someone answer from the visible piles?

| Card | Report | Is red? | Is A? |
| --- | --- | --- | --- |
| A | red | yes | yes |
| B | red | yes | no |
| C | blue | no | no |

For “is red?”, write **yes** on the red pile and **no** on the blue pile. For “is A?”, the red pile would need both labels. A and B alone disprove the existence of that decoder.

| Lean declaration | What you supply and what follows |
| --- | --- |
| `Observer`, `Observer.mk` | Supply the input and comparison types, then fill five fields. The native types may live in different universes. |
| `Observer.delta`, `Observer.Zero` | Give a two-input comparison and a predicate on its result. A proof that the result counts as zero can be used without an algorithm deciding zero. |
| `Observer.zero_refl`, `zero_symm`, `zero_trans` | Supply a proof for self-comparison, a proof that zero survives reversing the two inputs, and a proof that successive zero comparisons compose. Arbitrary comparisons need not satisfy these laws. |
| `kernelObs view`, `kernel_zeroRel` | Give only a reporting function. The constructor compares the ordered pair of reports and uses equality for zero. The three laws come from equality. The theorem identifies its zero pairs exactly with equal reports. |
| `ZeroRel O`, `obsSetoid O` | Apply the zero predicate to the comparison. Package this relation with the three supplied laws as an equivalence relation. |
| `ObsQuotient O`, `project O` | Form Lean’s quotient by this equivalence. Project each card to its pile. These wrappers reuse Lean core’s quotient and projection. |
| `ClassConstant O f` | Define the obligation for the chosen question. Every two zero-related inputs must give the same answer. |
| `descend O f h`, `descend_project` | Supply the agreement proof `h`. Reuse Omega’s `unaryFactor` to define the answer on piles. Applying it to a card’s pile computes the original answer by definition. |
| `descends_iff` | Specialize Omega’s `unary_descends_iff`. A factor exists exactly when the question satisfies the agreement obligation. |
| `factor_unique` | Specialize Omega’s `unaryFactor_unique`. A candidate factor agreeing on every projected card equals the constructed function on the entire quotient. |

Now remove all three cards. There are zero classes, including when the declared color type still contains red and blue. Every question on the empty input satisfies agreement vacuously. There is exactly one function from the empty quotient to any answer type, even an empty one. Giving answers to unused colors on a separate report type is a different task.

The declarations above form the maintained unary observer. The Python card exercise checks the displayed finite case. Lean proves the criterion for every observer on the stated terms. At the frozen interface’s `Type 0`, the compatibility proof translates observers in both directions, checks both round trips, and identifies the relations, setoids, quotients, projections, constancy, lifts and report constructors by reduction. The old S1.1 bridge remains the record of the earlier correspondence.

[Native definitions and proofs](../../../lean4/OmegaCodexEschaton/Observation.lean) · [Frozen comparison](../../../lean4/OmegaCodexEschaton/ObservationCompat.lean) · [Native compiler receipt](verification/observation.json) · [Compatibility compiler receipt](verification/observation_compat.json)

From this lesson directory, replay each source closure with `python verify_obs_descent.py --target native` and `python verify_obs_descent.py --target compat`. Both use Lean 4.33.0. The hosted core job builds three other targets. To verify the existing handout, use `python generate_handout.py --check` with PyMuPDF installed in that interpreter.

### What the archive already proved

Give each card two tests, one returning a color and one returning a number. Cover the letters. Two cards share a **profile** when they agree on every test. A letter question can still separate cards with the same profile. Each test gets its own answer type.

| Archived declaration | Maintained construction and consequence |
| --- | --- |
| `SameProfile`, `profileSetoid`, `Observed`, `profileClass` | `SameProfile` compares reports at every index. `profileObs` supplies the three laws using equality at each index. Apply `obsSetoid`, `ObsQuotient` and `project` to this observer. |
| `task_descent_iff` | A task factors through profile classes exactly when equal profiles give equal task answers. Reuses native unary descent. |
| `task_descent_unique` | Two factors computing the task at every projected input agree everywhere on profile classes. |
| `collapsed_quotient_barrier` | Two equal profiles with different required answers rule out every decoder on those classes. |

Run `python verify_archived_profiles.py` here to compile the two pinned archive files in a temporary directory and ask Lean to use the maintained proofs at the three original theorem statements. The archive pins Lean 4.35.0. This selected comparison also passes on Eschaton's 4.33.0. The adjacent report-image proof chooses a representative with `Classical.choose`. Image factorization belongs to the next lesson. [Archived quotient proofs](https://github.com/dbccpage/omega_codex/blob/13ddfcd35f68b350af528a77ce3a2f2431b28e2c/atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Observation.lean#L10-L62) · [Archived image proof](https://github.com/dbccpage/omega_codex/blob/13ddfcd35f68b350af528a77ce3a2f2431b28e2c/atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean#L7-L34)

### Read the bridge in Lean

Cover the card letters and leave the colors visible. Predict the answer to “red?” for A and B. Then try “A?” on the same two cards. The two questions use exactly the same piles.

| Symbol | Type or meaning | Supplied or constructed |
| --- | --- | --- |
| `X, R, Y` | card, comparison value, answer types | supplied at `Type 0` in the frozen interface |
| `O.delta, O.Zero` | `X → X → R`, `R → Prop` | supplied, with proofs of reflexivity, symmetry and transitivity for zero comparison |
| `S, π` | `obsSetoid O`, sending a card to its class | constructed from those fields |
| `f, h` | question `X → Y`, proof that it agrees on zero pairs | supply the question. For a factor to exist, establish the agreement |
| `F` | answer function on classes | constructed by quotient elimination, unique on the whole quotient |

`ObsDescentBridge.toKernel` reuses all five fields. The maintained `Kernel` allows independent type universes. Its symmetry and transitivity fields take the endpoints explicitly. The adapter passes them to the frozen proofs implicitly. The raw comparison, zero predicate and induced relation agree by reduction.

1. `classConstant_iff` unfolds both terms to the same claim about every zero pair.
2. `descends_iff` specializes `unary_descends_iff` at the frozen setoid itself. If the factor exists, A and B have the same input class and must get the same answer. Conversely agreement permits defining the answer on a class by any representative.
3. `factor_unique` applies `unaryFactor_unique`. Quotient induction reduces equality on an arbitrary class to equality on its card. The frozen `descend` and maintained `unaryFactor` compute the same function. For an empty carrier the quotient is empty, and uniqueness still holds. On a larger report type, an unused color can receive different answers. A section giving a card for every report is extra data.

countermodel: “A?” gives opposite answers for the two red cards. A second control, `same_zeroRel_different_descent`, uses two Boolean kernels with the same single class. Only the constant raw comparator factors through it.

obstructs: Two observers can have the same zero relation while only one raw comparator descends. No rule for how cards evolve has entered this argument.

**Try it.** From the repository root run `python education/4_genesis_primitives/omega_codex_eschaton/lesson_checks.py`. The three-card check recovers red ↦ true and blue ↦ false for “red?” and rejects “A?”. Teach it back by explaining why no chosen card per pile is needed in the Lean proof. Lesson 002 supplies a retained demand before asking about repair.

[Compiled bridge](../../../lean4/OmegaCodexEschaton/ObsDescentBridge.lean) · [Compiler receipt](verification/obs_descent_bridge.json) · [DER-05 dossier](../../../dag/derivations/01_pregenesis/der_05_n28_n33_zero_equivalence_and_residual_quotient.md) · [DAG node](../../../dag/v2/nodes/3a/der-05.json) · [Coverage ledger](coverage_ledger.json)

### Three different compatibility questions

| Intended operation | Exact requirement |
|---|---|
| Recover `q(x)` from `[x]` | `x ∼ y → q(x) = q(y)` |
| Apply a supplied `T : X → X` to classes | `x ∼ y → T(x) ∼ T(y)` |
| Recover a binary value `k(x,y)` from two classes | `x ∼ x′` and `y ∼ y′` imply `k(x,y)=k(x′,y′)` |

The transition criterion is an instance of `descendMod_exists_iff`, using the observer's setoid as target. Recovering only a future answer requires class-constancy of `q ∘ T`. For a question that itself descends to the target quotient, recovering only its next answer can require less than recovering the whole output class.

The source's `DeltaConstant O` is the third condition specifically for `k=O.delta` and the relation of that same `O`. It has no second observer parameter. In Nemotron's example, `DeltaConstant O2` is true, while recovering `O2.delta` from `O1` classes fails. The Python check makes both facts explicit.

The finite-domain compression dictionary also needs care: the global theorem corresponds to factorization over **every** represented list `D`. A successful test on one list is insufficient for the all-list statement. See `descend_iff_factorsOn_all` and `fiberConstant_fixed_D_not_classConstant`.

## 5. Lesson 002 — A demand is another term

The stage supplies four fields: `live`, `retained`, `guarded`, and `obs`. Its active-obstruction definition is

\[
\operatorname{Active}(x,y)=
\operatorname{Retained}(x,y)\land
x\sim_Oy\land
\operatorname{Guarded}(x,y).
\]

An agreement becomes this kind of obstruction when it concerns a retained pair whose separation is protected. Agreement alone does not introduce a protection requirement. Neither liveness nor `x ≠ y` occurs in this conjunction.

`ClosureStep` separately supplies a demand predicate `D`, proofs that demanded pairs are active and off-diagonal, saturation of `D` under exchange and declared maps, and a refined observer that discharges those demands.

`Refines O' O` means

\[
\sim_{O'}\ \subseteq\ \sim_O.
\]

Equality is permitted: refinement is not necessarily strict. A same-carrier closure changes the observer while retaining the original carrier and result type. The type does not assert that a closure exists for every possible stage or that its demand predicate is nonempty.

**Source:** `DiffInterface.Stage`, `ActiveObstruction`, `Refines`, `StageMaps`, `MapSaturated`, and `ClosureStep`.

## 6. Worked extension — Repair and continuation

This is the new experimental module `ThreePointMapInvalidation.lean`, importing the sealed `DiffInterface`. It is an extension developed in our current conversation. This notebook does not claim novelty relative to every other module or research project in the repository.

Supply three points, Nat-valued views, and a map:

| Point | Old view | Refined view | `g` |
|---|---:|---:|---:|
| 0 | 0 | 0 | 0 |
| 1 | 0 | 0 | 2 |
| 2 | 0 | 1 | 1 |

Let all points be live, all pairs retained, and the guarded pairs be exactly

\[
D=\{(1,2),(2,1)\}.
\]

Both observers are `kernelObs`, with common result type `Nat × Nat`. The declared map list is `[id,g]`. The old agreement relates all nine pairs, and `g` exchanges the two demands. The new observer refines it and distinguishes the demanded pair. Therefore these data supply the actual `Stage`, `StageMaps`, and `ClosureStep` structures.

After closure, the classes are `{0,1}` and `{2}`. Every active obstruction has disappeared because protection was exactly `D`. Nevertheless,

\[
0\sim'1,\qquad g(0)=0\not\sim'2=g(1).
\]

The underlying function `g` still exists. Its action on the new classes is ambiguous: the class containing 0 and 1 would have two different image classes. The result concerns that quotient action, not destruction of a function or a physical event.

### The exact additional obligation

The module adds the optional predicate

\[
C.\mathrm{PreservesMaps}\iff
\forall g\in G.\mathrm{maps},\ \forall x,y,\quad
S.\mathrm{live}(x)\land S.\mathrm{live}(y)\land
x\sim_{C.\mathrm{obs'}}y
\Longrightarrow g(x)\sim_{C.\mathrm{obs'}}g(y).
\]

It establishes

\[
C.\mathrm{PreservesMaps}
\iff
\exists H:\mathrm{StageMaps}(C.\mathrm{apply}),\quad
H.\mathrm{maps}=G.\mathrm{maps}.
\]

The proof is constructive and simple: only the observer changes, so the old identity-membership, liveness, retention, and protection proofs remain usable. The displayed condition supplies the new zero-preservation field. Conversely, a new bundle with that same list supplies the condition through its `zero_pres` field.

The counterexample therefore forbids retaining this entire old list after this repair. It does not forbid every map bundle; an identity-only list is possible.

### Why keeping the map requires one more class

For this three-point example, suppose a new equivalence relation preserves `g` and separates 1 from 2. If it related 0 to 1, applying `g` would relate 0 to 2. Symmetry and transitivity would then relate 1 to 2, a contradiction. Relating 0 to 2 produces the same contradiction. Thus the relation must be equality.

| Requirement in this example | Minimum classes |
|---|---:|
| Discharge the demand | 2 |
| Discharge it while preserving `g` | 3 |

The three-class option exists with view `(0,1,2)` and the same `Nat × Nat` result type. This is a finite class count, not a claim about computational complexity or physical entropy.

**Teaching question:** If I tell you only “the card is in `{0,1}`,” can you tell me which class it will be in after `g`? What additional distinction makes that answer possible?

## 7. What the verification record establishes

The committed experimental module ([`ThreePointMapInvalidation.lean`](../../../_ow/oc_eschaton/ThreePointMapInvalidation.lean)) agrees with the Lean block in Sol's response and Gemini's summary after newline normalization. No `sorry`, `admit`, or newly declared axiom occurs in this module.

In Edition 0.1, the initial review sandbox lacked a Lean executable and the separate audit/Lake files had not yet been bundled alongside the notebook. In Edition 0.2 on this branch, both the preserved original host artifacts and a standalone clean-checkout replay procedure are committed under [`../../../_ow/oc_eschaton/`](../../../_ow/oc_eschaton/README.md):

1. **Preserved original host evidence:** [`AuditThreePoint.lean`](../../../_ow/oc_eschaton/verification/AuditThreePoint.lean), [`lean_build_output.txt`](../../../_ow/oc_eschaton/verification/lean_build_output.txt), and [`lean_verification_receipt.json`](../../../_ow/oc_eschaton/verification/lean_verification_receipt.json).
2. **Reproducible Lean `v4.33.0` replay:** [`replay/lakefile.toml`](../../../_ow/oc_eschaton/replay/lakefile.toml), [`replay/lean-toolchain`](../../../_ow/oc_eschaton/replay/lean-toolchain), [`replay_three_point.py`](../../../_ow/oc_eschaton/replay_three_point.py), and [`lean_replay_receipt.json`](../../../_ow/oc_eschaton/verification/lean_replay_receipt.json). Run `python _ow/oc_eschaton/replay_three_point.py` from the repository root with Lean `v4.33.0` installed to stage a clean ephemeral workspace, compile `Derivation.ThreePointMapInvalidation`, execute `#print axioms` via `Derivation/AuditThreePoint.lean`, and verify both receipts.
3. **CI build-status boundary:** `_ow/oc_eschaton/` is an opt-in reproducible seed experiment; CircleCI's root Lean job currently builds `PrimitiveDifference`, `MirrorNonIdentification`, and `ZeroEquivalence`, so CI green status alone does not cover `_ow/oc_eschaton/` until promoted into `lean4/OmegaCodexEschaton/`.

The finite Python checks in [`lesson_checks.py`](lesson_checks.py) (and the narrow [`check_three_point.py`](../../../_ow/oc_eschaton/check_three_point.py) script) run with the Python standard library only. Together they check the raw-comparison vs. `Zero` distinction, the three non-equivalence counterexamples, unary quotient descent and transition descent, `DeltaConstant O2` vs. cross-observer failure on `O1` classes, the fixed-list vs. all-list compression quantifier gap, the three `ActiveObstruction` gates, the positive-rational ratio quotient, and exhaustive enumeration over all $2^9 = 512$ binary relations on `Fin 3` (5 equivalence relations; equality as the unique `g`-preserving relation separating `1` and `2`).

The reported `#print axioms` census for the six principal theorems is:

| Declaration | Reported transitive axioms |
|---|---|
| `ClosureStep.preservesMaps_iff_exists_stageMaps` | None |
| `ThreePoint.no_active_after` | `propext` |
| `ThreePoint.g_zero_pres_counterexample` | `propext` |
| `ThreePoint.not_preservesMaps` | `propext` |
| `ThreePoint.no_same_list_stageMaps` | `propext` |
| `ThreePoint.eq_of_preserves_g_and_separates` | `propext`, `Quot.sound` |

The whole module should not be labeled axiom-free. `propext` is propositional extensionality; `Quot.sound` identifies related representatives in the quotient. These belong to Lean's core logical foundation, and their reported use remains explicit. See Lean's [Axioms and Computation](https://lean-lang.org/theorem_proving_in_lean4/Axioms-and-Computation/). Model API receipts under `_ow/oc_eschaton/prompt_0001/` and `prompt_0002/` document model calls; they are distinct from the Lean compiler receipts above.

## 8. How we continue together

We keep the sealed revision as a reference while reconstructing each argument. A changed definition needs an explicit statement of how its meaning relates to the original. An extra requirement such as `PreservesMaps` is labeled as an extension rather than inserted into the old contract without explanation.

Each completed lesson should let Jeremy explain its question in his own words, locate each term in Lean, execute its finite example, and identify one inference it does not justify. The machine-readable companion records the same scope using exact declaration names and verification labels.

The next work is:

1. Walk through the `DiffObs` constructor and its three law fields one line at a time.
2. Reconstruct the quotient and descent proofs from the representative-independence question.
3. Reconstruct the three-point module from its supplied data through every proof field.
4. Compare the extension with nearby sealed modules, including `ClosureSymmetry`, before making any estate-wide novelty or integration claim.
5. Extend the source inventory into an actual import/declaration dependency map as we read the remaining modules. Do not infer dependencies from filenames.

### Questions for our discussion

- Which distinction are we promising to preserve, and what question expresses that promise?
- When a new report makes another distinction, must the old operations remain valid, or may the next stage revise them?
- Where does the intended interpretation require an actual witness, rather than only a type or a conditional theorem?

### Our question to Penrose

> Across a proposed continuation, which questions and operations must remain well-defined on the relations retained by the boundary description?

That is our question, not a quotation or an attributed answer. Applying the mathematics requires specifying the proposed physical data and operations. The finite classroom example supplies a precise test of compatibility once those terms have been given.

## 9. Packet use

Run the complete finite checks and SHA-256 packet audit from `education/4_genesis_primitives/omega_codex_eschaton/` (or pass the relative path from the repository root):

```sh
python lesson_checks.py
```

The script requires only the Python 3 standard library and makes no network calls. Its deterministic JSON output is committed at [`verification/local_python.json`](verification/local_python.json), and `lesson_checks.py` verifies both the finite checks and every SHA-256 digest recorded in [`machine_context.json`](machine_context.json) against the committed files on disk.

The pinned Genesis reference files (`DiffInterface.lean`, `ObsDescent.lean`, `Compression.lean`, `PrimitiveCore.lean`) and the experimental module (`ThreePointMapInvalidation.lean`) live in [`../../../_ow/oc_eschaton/`](../../../_ow/oc_eschaton/README.md). To replay the Lean `v4.33.0` compilation and `#print axioms` audit in an isolated temporary Lake workspace from the repository root, run:

```sh
python _ow/oc_eschaton/replay_three_point.py
```

Note that `ObsDescent.lean` and `Compression.lean` are reference snapshots from `19L57G1` (`f7bc4af97ed616c9f03c791dc038ae65146bd9ff`, also registered in the root `lakefile.toml` under `RecoveryRegime`); the standalone `_ow/oc_eschaton/replay/` Lake configuration scopes specifically to `Derivation.DiffInterface` and `Derivation.ThreePointMapInvalidation`.

[`machine_context.json`](machine_context.json) records claims, LF-normalized SHA-256 digests, verification scope, and the 75-file `Derivation/` inventory (62 direct umbrella imports + `LocalStrategy` + 12 `ParkedAudit` modules). Its `teaching_prerequisites` describe the pedagogical lesson order, not a graph of Lean declaration dependencies. The raw-comparison definition in Lesson 000 is marked as a teaching unpacking: `DiffInterface.ZeroRel` itself takes a completed `DiffObs` with its proof fields. Neither this inventory nor the present notebook marks any entire sealed module as reconstructed; the campaign advances one reviewed slice at a time under [`EPIC_OMEGA_CODEX_ESCHATON.md`](EPIC_OMEGA_CODEX_ESCHATON.md).
