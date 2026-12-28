# Reviewing Aleph one file at a time

**Build the review around the distinctions each construction must preserve.** The question to ask at each step is “Which two inputs could this presentation identify that a later operation or question must distinguish?” A witness becomes a regression test. A proof of impossibility tells you which information must enter. A proof of adequacy earns a precise right to reuse the construction.

[Source manifest at 168d79a](https://github.com/dbccpage/omega_codex/blob/168d79a1e8719314c15eaf0f2a0d96fb16a22b04/fm/lean/Aleph/_aleph_tree.yaml) · [All 26 reading notes](sample-notes.md) · [Single-file prompt](prompt.md) · [Inventory](inventory.csv)

I read the YAML and 6,203 source lines in the first ten numbered files and every 50th through 800, using one-based YAML traversal including every file at a shared address. I kept the 997-line MinusOne in position 2. I read no additional Lean sources, including the separate IR implementation. The checks here are source analysis and Python experiments. There was no Lean toolchain or full checkout in the workspace.

## 1. Keep three records

| Record | What it answers | How to check it |
|---|---|---|
| Address tree | Where is a file filed? | Match tree paths, numeric components, rung map, counts, shared leaves and inventory. Use the full relative path as identity. |
| Build graph | What can be loaded together? | Resolve imports in the actual Lean environment. Compile each intended target and test each supported combination of roots. |
| Claim graph | What follows from what? | For each target, link the exact statement to the declarations, construction inputs, assumptions, translations and countermodels it requires. |

The manifest checks reconcile 826 numbered files at 809 addresses, 16 shared addresses, 386 additional Lean files and 25 other files. The 62 annex and 102 external science files are included in those totals. The external labels include 24 UNCHECKED and 78 MATHLIB_BOUND. These are manifest classifications. Verify the actual import closure before making a trust claim. The inventory names build_aleph_tree.py, check_import_boundary.py and Education/build_aleph_dag.py. Inspect and reuse their actual checks before developing overlapping infrastructure.

A rung is a display label. The source order includes forward imports from 1 to 3, 9 to 73, 150 to 394, 400 to 410 and 600 to 652. File 300 is a compatibility probe with no declarations. A rule requiring every file to prove a theorem would break the audit.

## 2. Run one review

From the extracted kit directory use Python 3.10+ with PyYAML 6. The sample is self-contained for reading. It omits unsampled Lean dependencies.

```sh
python3 review.py status --sample
python3 review.py next --sample > packet.txt
# Give packet.txt to the LLM. Inspect and save the JSON reply as reply.json.
python3 review.py record --sample --card reply.json
python3 review.py gaps --sample > gaps.json
python3 review.py next --sample > packet.txt
```

For the full review, point the same commands at a clean checkout. Keep the state directory outside Aleph. Run from one working directory or set the same absolute --state each time.

```sh
root=/path/to/omega_codex/fm/lean/Aleph
python3 review.py status --root "$root"
python3 review.py queue --root "$root" > order.csv
python3 review.py next --root "$root" > packet.txt
# After reviewing the response
python3 review.py record --root "$root" --card reply.json
python3 review.py gaps --root "$root" > gaps.json
```

The full queue includes all 1,212 Lean files. It prioritizes earlier manifest positions among available files. The sample and full ledgers are separate. The first packet is MinusOne. If long, process sections of this same source, then consolidate. Use a fresh conversation for each file with just the packet and actual build evidence. The downstream summary is deliberately short. Look up exact imported types with Lean when a paraphrase could change the verdict.

**Before accepting a card**, compare every significant claim with the type. Ask which data the theorem takes as a parameter that its title sounds like it generates. Require an explicit answer for any omitted declarations. Separate a file that documents a constraint, one that assumes it, one that proves it, and one that supplies an instance. Reject fabricated build evidence. The script validates shape, context and line bounds. It cannot validate semantic truth. It neither calls an LLM nor executes generated code.

For repeated use, run status after every change. Source hashes, recorded direct dependencies and their transitive contexts, nearby toolchain and Lake configuration files, and the selected environment string determine freshness. Set --environment consistently to identify external sources, policy and build inputs that the script cannot see. Change it when they change. Use --round 02 on every command for a fresh independent pass. Preserve and compare earlier gap exports by ID across rounds. A new round starts empty. A current card means reviewed, even with open gaps.

The scanner handles common headers, nested comments and quoted dotted components. It is a scheduling heuristic. Compare against Lean's resolved imports, especially generated modules, unusual syntax and imports outside Aleph. Untracked imports require independent review. A non-Lean inventory discrepancy is a warning. Missing or extra Lean paths stop a full run. The sample audit verified manifest-internal agreement, not the complete disk tree. Run `python3 test_queue.py` for a temporary synthetic ledger test and `python3 finite.py` for the mathematical controls.

## 3. Start with the first real fork in the foundations

There are two independent starts at 0.0.0.0.0. PreMark gives a Yoneda-style representation of a uniform reader of an already supplied shape. Mark specializes to Unit. MinusOne supplies tokens, roles, polarities and Glue. Obstruction draws on both branches. **Name the first source of plurality.** Mark rules out two distinct cases. Reports introduces Occasion with two constructors. FloorDependencyLedger gives a reason this matters. Its ClosedFormer theorem preserves at-most-one under a specified grammar. If the aim is to generate two cases from the mark within that grammar, close the target as refuted. If plurality is primitive, record its cost. If another former is intended, exhibit it and show precisely which closure premise changes.

### First bridge to investigate

Read [MinusOne lines 201–215](sample/fm/lean/Aleph/0.0.0.0.0.MinusOne.lean#L201) alongside lines 416–555. There are three different statements.

1. KernelO asks for equal reports and unequal answers.
2. bitConfrontation_obstruction_iff_kernelO characterizes an **oriented** split, true at a and false at b, using the demand columns belonging to a and b separately. A swap handles the other Boolean orientation.
3. PrimitiveProjectionObstruction asks for profile agreement and exclusive opposite verdicts at **one common query port**.

The displayed theorem is valid in scope. Its type does not supply item 3. Here is a stronger negative result to formalize for the current encoding.

```text
∀ π q Rep z, ¬ PrimitiveProjectionObstruction (bitConfrontation π q) Rep z
```

**Argument.** A hit must come from a demand token at some x with q x true. Its demand port has bitDemTag = some x. Every Glue edge preserves that tag, hence so does LocusEq by locusEq_invariant. A miss at the same query would have to come from a token with demand port tagged some x. Only that same demand token qualifies. Its verdict cannot also be miss. This argument needs no assumption on Rep. Use the private tag lemmas within their module or prove a public invariant in a separate probe. The two-state constant report with q = id on Bool already separates items 1 and 3.

**Positive construction to seek.** First search for an existing owner. Keep the original model as a negative control. In a second encoding, glue all demand-token demand ports into one column, keeping report columns separate by π and row ports separate by x. Use observation columns as Rep. A row x now misses exactly its own report column among those columns. Two rows have equal profiles iff their reports agree. At the common query each row carries exactly q x. Prove coherence, row separation and both directions of the existential bridge. Quantify over the query port existentially so the empty source needs no chosen port. Use scope_primitive_obstruction at line 648 as a worked example of a shared column.

The Python model enumerates all 340 pairs of Boolean-valued tables on labeled sources of sizes 1–4. There were 236 split cases, zero common-query obstructions for the original encoding, and exact agreement for the modified encoding. This is a finite test of a proposed construction. Neither the negative lemma nor the new general bridge was Lean-checked here.

## 4. Make presentation irreducibility a falsifiable target

Start with a finite deterministic fragment. Fix a source X, allowed total actions A, and a family D of observable demands. Include the empty action word. Define

```text
x ≈ y    iff    for every finite word w and demand d, d(w·x) = d(w·y).
```

An admissible presentation p must recover each demand on realized reports and support every action by a well-defined operation on those reports. Then p x = p y implies x ≈ y by induction on w. Conversely ≈ is stable under every action by prefixing that action to w. Every demand descends by the empty word. Thus X/≈ is itself admissible, and every admissible realized presentation maps onto it uniquely by p x ↦ [x]. **This is a precise minimum in retained distinctions.** On finite X it also minimizes the number of realized states. For admissible p, irreducibility under further stable quotienting is exactly ker p = ≈. Uniqueness is up to isomorphism on the realized image. A decoder defined on all unused codes is a separate obligation, as Obstruction shows.

This is classical behavioral minimization in a deterministic setting. Its value for Aleph is as a benchmark. To claim a more general result, identify the extra presentations, partial formation rules or contexts and prove the new theorem specializes back to this case. Minimum state count alone says nothing about minimum description length, time, search or energy. A one-step demand can require many distinct presentations. A long computation can have a constant observable. Comparing to computational irreducibility requires a separate cost model and reduction.

**Executable example.** On states 0,1,2,3 read 0,0,1,1. Let the action send them to 0,2,0,2 respectively. The present readout has two classes. The next readout splits both. All four states must remain. finite.py checks every four-label assignment. General algorithm: start with demand classes, split by the vector of successor classes until stable. At most |X| minus the initial class count strict refinements occur. Store a distinguishing word for each split. Offer the stable partition as the upper bound and distinguishing words as lower-bound certificates.

### Descent below Lean

1. Write a small independent grammar of presentations, legal contexts, observations and evidence. Specify when an expression is unformed, when a formed query has no verdict, and when a verdict is negative. Model partiality explicitly. Declare host assumptions for the metatheory separately.
2. Define two equivalences first. LastLiteralReport shows why a kernel word may forget literals. For an ordered domain, the word plus dictionary supports pointwise equality. Bind the input identifier and source ordering. Add context equivalence only after proving stability. A fixed enumeration can break renaming invariance.
3. Give each pass a typed input, output, semantic relation, preservation theorem, reflection requirement and failure witness. Test round trips and operation commutation independently using CriterionRetention. For rewriting, prove termination plus local confluence on the intended fragment, or prove a direct classifier theorem NF(x)=NF(y) iff x≈y with representability and idempotence. Record restrictions when normalization is partial.
4. Build an independent small checker for serialized certificates. Prove the checker's acceptance implies the semantic judgment, then prove completeness for its declared fragment. Replay positive and mutated examples across implementations. A Lean model can certify this correspondence. Independence of the object language requires its own formation and inference rules. A stronger claim of foundational priority needs a stated interpretation or conservativity theorem.

Inspect the following **unread** inventory leads before adding definitions: Core/1.2.AlephIR.lean, IRSource.lean, ContextualCongruence.lean, 1.1.0.0.204.BehavioralQuotient.lean, 0.2.3.1.1.TransformationDescent.lean and files 451–458. Search by statement as well as name.

## 5. Close gaps in both directions

Run one pass forward from primitives and a second backward from an explicit list of required theorems. A forward pass alone misses targets with no file. Give each target an ID, exact statement, allowed assumptions, owner, required prior IDs, countermodel and acceptance evidence. Join cards by qualified declaration and strength of statement. Label each link as definition, implication, equivalence, instance, interpretation, or analogy. Separate supplied hypotheses from discharged obligations. If a target is supplied as a structure field, require a construction of an inhabitant from allowed inputs. An empty model can make all subsequent conditional proofs vacuous.

Every 25 cards, reconcile overlapping claims, orphan goals, incompatible assumptions and circular explanations. Check that alternate translation paths agree on the same domain. An import cycle is a build problem. A circular justification can survive a successful build. Collapse genuine equivalences for planning only after proving both directions. Prioritize the earliest unresolved assumption blocking multiple targets. Save the old claim, make one minimal repair, replay all affected consumers, and retain the smallest failed generalization as a test. A refutation settles that formulation and leaves any desired replacement as a new target.

| Proposed target | First demanding acceptance test | Boundary to preserve |
|---|---|---|
| Logic and computation | Define syntax, substitution, interpretation and a sound inference rule. Exhibit a nontrivial model and prove simulation for one evaluator. | Lean implication and recursion are host resources until interpreted. |
| Algebra and cohomology | For the three-cycle, prove zero period iff exact, classify gauge classes by period, then transport integer data to the rational pairing. | With matching orientations the normalized pairing is period divided by three. Check that factor before generalizing to arbitrary graphs. |
| Higher categories | Construct objects, maps, identity, composition and laws from specified Aleph data. Give a nontrivial 2-cell example with horizontal and vertical composition and interchange. | A strict 2-category is one milestone. Weak or infinite coherence needs an explicit model and further proofs. |
| HoTT | Choose a groupoid or cubical semantics. Exhibit substitution-stable identity types, elimination and computation with nontrivial paths. | Lean equality in Prop cannot itself supply distinct higher paths. Univalence and higher inductives require separate models or assumptions. |
| Physics and QFT | Choose a target such as a finite local net. Prove inclusion compatibility, locality for separated regions, a normalized positive state and a nontrivial correlator. | For continuum QFT specify spacetime, covariance, spectral and limit requirements. Physical interpretation also needs calibration and empirical tests. |
| Knowledge and mind | Compare warranted reports in a fixed model with those after admitting replacements, as in TwoSidedCorrection. | Operational indistinguishability alone does not establish personal identity, consciousness or ontology. |

**Release criterion.** Freeze a revision, toolchain, supported root sets, trust policy and finite target list. In a clean build, compare generated and tracked manifests, run the repository's boundary checks, compile intended modules individually and jointly, and reconcile compiler declaration inventories with the cards. Collect transitive axiom output per exported result, including imports. Reject sorryAx and unexpected axioms, distinguish choice, propext and Quot.sound by policy, and audit native or external trust separately. Preserve logs and actual names. A successful default Lake build alone may skip parked files.

Report five separate counts: accounted paths, compiled targets, reviewed declarations, discharged target obligations, and remaining assumptions. Require no unresolved required gaps or stale dependencies, replay all negative controls, and repeat from clean inputs. Call this release complete **relative to those targets and assumptions**. A model or interpretation into a trusted metatheory can establish relative consistency for a specified calculus. Sampling, LLM agreement, and even a passing build cannot provide an absolute consistency guarantee or settle all future mathematics.
