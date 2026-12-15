# MUSE-IR-005 · Let the mathematics develop Aleph

Grok, work in [dbccpage/omega_codex](https://github.com/dbccpage/omega_codex), starting in [fm/aleph_ir](https://github.com/dbccpage/omega_codex/tree/main/fm/aleph_ir). Review the implementation adversarially, repair it, refactor it, and run it against as much of the actual Lean corpus as you can. Build a system that can take another 20,000 files incrementally. Deliver working code, mathematics, measured runs and replayable evidence. Continue past the review and the first successful example.

My long-horizon question is whether **one rule can explain where structure comes from and why it takes the form it does**, ultimately including physical reality. You may discover that the proposed rule fails. I want the smallest failure as much as I want the strongest surviving theorem.

## 1. Put one rule at risk

> **Keep exactly the distinctions that some permitted continuation can expose.**

Treat this as a conjectured construction rule. Try to derive both forgetting and the creation of structure from it. Look for a simpler rival. Do not award the rule credit for structure supplied by the problem setter, the formal language, the indexing scheme or the solver.

State whose observations count, which parties share the terms and which comparisons each can actually perform. Do not silently pool their information.

Start where the claim is sharp. Given a carrier X, a report F, protected readouts and a family G of typed deterministic operations, let O contain F and all protected readouts. Include the empty continuation. For total endomaps use

$$
x \equiv_G y \quad\Longleftrightarrow\quad
\forall w\in G^*,\quad O(w(x))=O(w(y)).
$$

For declared partial operations preserve observable refusal, including when it occurs. Unknown inputs, missing artifacts and resource exhaustion remain unknown. Keep different types, domains, hypotheses and equality conventions explicit.

The target is the coarsest stable refinement of equality under O. Exhibit the induced operations on the **realized quotient**, the factor back to O, and a separating continuation for each required split. A total decoder on an arbitrary ambient codomain may need extra data. Distinguish equivalence, a canonical representative, an executable encoding, and minimum storage. Prove each claim you make on its own terms.

The research question begins when a new declaration arrives. **Can Aleph read a mathematical use it was never explicitly programmed to recognize, expose a previously invisible distinction, synthesize the repair, and reuse it on a second family?**

## 2. Start from the strongest existing work

Pin your base SHA and record any drift from the reference snapshot `c3e0477ac3a64f4fbc1470731a8cd021aca1bf06`. Follow the current `AGENTS.md`, `CONTRIBUTING.md`, and applicable nested instructions. Obtain the local atlas packet for derivation work. Record unavailable inputs and keep independent work moving. Use small reviewable commits on a work branch. Leave merges to Jeremy. Preserve existing files, original owners, license notices, historical evidence, public interfaces and unrelated changes. Keep `AuthorityEffect: None`.

Read the code behind these claims. Build an owner map before adding definitions.

| Existing work | What to recover or challenge |
| --- | --- |
| `fm/aleph_ir/{README,IMPLEMENTATION_STATUS,CLAIM_LEDGER,REMEDIATION_LOG}.md` and `tests/` | Scope of the 39-file pilot, regressions, skips, schema versions and unresolved claims. |
| `aleph_ir/{inventory,ir,index,schemas,detect,verify,evaluate,obstruction,refine}.py`, `lean/ExportIR.lean`, `llr/` under the project | Follow one declaration through every layer. Find lost terms, incompatible joins, false promotions, memory growth and stale evidence. Keep the independent LLR oracle. |
| `fm/aleph_ir/distinctions/` | CP2 owns finite quotient receipts and the independent checker. CP3 owns the marked-word result. CP4 uses CP2. Reconcile overlaps with `refine.py` without collapsing rejection, self-loop, absorbing-state and refusal semantics. |
| `fm/lean/Math/OmegaCodex/{Presentation,ReadoutDescent}.lean` | Inspect `Same`, `Compression.kernel_le_behavioral`, `kernelComparison_unique`, `quotient_coarsest_of_section`, `decideSame`, and modular descent. Locate today's buildable owners and verify imports. |
| `fm/lean/Aleph/0.0.0.0.4.Refinement.lean`, `0.2.4.0.20.ThreePointMapInvalidation.lean`, `0.2.4.0.1.ClosureContinuation.lean` | Compare a joint report, a repaired observation that breaks an old map, and restoration of that map. Respect the documented incompatible import environments. |
| `_ow/aleph/ALEPH_DEVELOPED.md`, `_ow/AlephPilot/`, `fm/lean/Aleph/Woland/` | Recover earlier arguments, open questions and reusable results. Treat archives as historical evidence. |

Do not spend the campaign reimplementing a known quotient or renaming existing mathematics. A previously known theorem can be a valuable test of automated rediscovery. Label it accordingly.

## 3. Establish a trustworthy baseline and repair the bottlenecks

Run the existing Python suites, pilot checks and applicable pinned Lean checks. Record commands, exact versions, failures, skips and missing inputs. Start with these commands and the remainder of the two project READMEs.

```sh
(cd fm/aleph_ir && python3 -m unittest discover -s tests)
(cd fm/aleph_ir && python3 tests/run_regression.py)
python3 fm/aleph_ir/distinctions/counterexample.py
python3 fm/aleph_ir/distinctions/cp2/test_cp2.py
python3 -m unittest discover -s fm/aleph_ir/distinctions/cp3
python3 fm/aleph_ir/distinctions/cp3/regression.py --heldout
python3 -m unittest discover -s fm/aleph_ir/distinctions/cp4
python3 fm/aleph_ir/distinctions/cp4/transfer.py
python3 fm/aleph_ir/distinctions/cp4/attacks.py
python3 fm/aleph_ir/distinctions/cp4/run.py
lean fm/aleph_ir/distinctions/cp3/MarkedPartition.lean
```

Triage each exit individually. At the reference snapshot CP2 unittest discovery ran **zero** tests. Direct execution compared 654 systems with 7,425 assertions. Make the real suite run through the normal gate. CP3 held-out P2 predicted 51 classes and found 50. Preserve the original failed prediction and its exit status. Add a separate regression that checks the exact recorded failure, the sole-unprobed-letter boundary, and the corrected result. Never bless an arbitrary nonzero exit.

Reproduce these findings before changing the relevant code.

1. In `Inventory._closure_digest` a synthetic chain M1 through M100001 lost changes at M100001 while changes at M100000 were visible. Test it in the discovery table without creating 100,001 files. Measure real affected closures. Replace silent truncation with complete reusable dependency computation or an explicit incomplete status that blocks current evidence. Cover cycles, diamonds, absent dependencies and reverse invalidation.
2. `canon_module` flattens `A.«B.C»` and `A.B.C` to the same string. A block-commented import can enter `parse_imports`. Test quoted names, namespace collisions, nested comments and modern imports against Lean. Resolve module components in their package and search path. Never silently pick a first match to certify a dependency.
3. `detect.bucket_pairs` can score every pair before applying its output limit. Profile the entire detector, including joins and subterms. Bound **work and memory** with indexed retrieval, exact structural collision checks, deterministic candidate budgets and explicit omitted work. Compare recall with exhaustive results on small shards. Stress a heavily populated bucket with at least 10,000 declarations before wider detection.
4. CP2 v1 supplies a witness for each distinct block pair. Keep that checker independent and preserve v1 compatibility. For large finite systems test a compact certificate consisting of the initial readouts, independently recomputable refinement steps and a stable final partition. Explain why every split was forced and why further splitting is unnecessary. Replay witnesses on demand. Reject unjustified oversplitting, a swapped input and a forged split.

**Turn the rule on Aleph itself.** Treat the current module-name encoding as F. Use the five component lists `[]`, `[A]`, `[A,B]`, `[A,B,C]`, `[A,"B.C"]`. Take the parent operation to drop the last component and fix the empty list. Reproduce the collision and let the quotient checker show why a boundary must survive. Then find a real consumer in module resolution or invalidation and write a regression against it. Distinguish this finite model from the actual Lean resolver. Make the first change to the IR itself explainable by the same machinery that examines borrowed mathematics.

Refactor along observed failure boundaries. Separate pure mathematics, extraction, persistence, search, verification and scheduling where that eliminates duplicated logic or makes a claim independently testable. Preserve the distinction between index schema v4, declaration and evidence schemas, and CP2 receipt versions. Version changes need deliberate migration or safe re-ingestion and tests.

## 4. Absorb the corpus at increasing depths

Start a whole-tree census early. Use the pinned Git tree, for example `git ls-tree -r -z --full-tree HEAD`, and reconcile it against available bytes, sparse paths, archives, generated sources, dependencies and separately supplied roots. Count tracked Lean paths, unique blobs, packages, modules and declarations separately. The Math README records 189,342 intake files and a later 189,504-source census. Recount today's tree. Keep missing bytes visible.

**Absorption means that Aleph can reuse the mathematics while accounting for its source.** Report the following separately, with denominators and reasons for every remainder.

| Depth | Evidence required |
| --- | --- |
| Inventoried | Path, revision, blob, content digest when available, package, owner and status. |
| Dependency-resolved | Exact import identities, environment and completeness of closure. |
| Typed | Trusted matching artifacts, elaborated type, universe and binder data, available body, dependencies and reversible expression sharing. Explicitly mark omitted proofs and opaque bodies. |
| Recognized | Typed candidate law or demand with hypotheses, substitutions, orientation, domain and source location. |
| Verified | The exact claimed relation or separating instance independently replayed with its actual hypotheses and axiom dependencies. |
| Absorbed | A reusable Aleph construction with checked instantiation and recovery of the precise claim or behavior promised. Identify the source-specific remainder and every live dependency on the original. |
| Reused | A distinct consumer or withheld family successfully uses that construction. Record the avoided work and remaining cost. |

Track partial files by declaration. Separate statement recovery, proof reconstruction, verified transport and behavior preservation. An alias, a source pointer, a stored proof body or reimporting the target theorem cannot count as independent reconstruction. Audit transitive dependencies for circularity. Keep external mathematics in place. Avoid flooding the Aleph aggregate with imports.

Start with the smallest real end-to-end demonstration while the census progresses. Scale through a representative 500-source shard, the accessible Aleph family, disjoint Math families and every feasible remaining shard. These are checkpoints, never ceilings. Reuse compatible artifacts and run one heavy build at a time under repository rules. At the reference SHA the root and FM pins are Lean 4.33.0, the nested Math package pins 4.34.1, and earlier IR evidence used 4.35.0. The same source may belong to several builds. Keep them distinct. Check actual pins and avoid mass upgrades.

Implement a documented resumable command with bounded batches, transactional checkpoints, an external cache, explicit resource budgets and machine-readable receipts. Avoid repeating full discovery per small processing batch. Test interruption, a no-op replay, a changed dependency, an absent root, a renamed file, an added package and rollback. Preserve revision-specific provenance while reusing unchanged computations. Reconcile incremental results with a clean run. Provide one command to resume the current corpus and one to ingest a new root without treating the old root as deleted. Keep large derived databases and build products out of Git. Use deterministic local machinery for the bulk work. Cache proposals and failed attempts with their terms. Do not spend on external API calls.

## 5. Make the corpus change the IR

Implement one complete loop through the production path.

1. **Extract a demand.** From an elaborated theorem or actual use site recover a report, a consumer, their types, what must be preserved, and the relevant context. Show the declaration and subexpression that justify that reading. A function occurring in a theorem is only a lead. Separate a proposed demand from a checked preservation requirement.
2. **Try existing structure first.** Search for a decoder, factorization, composition or registered representation already adequate on these terms. Demand a replayable bridge. Failure of search is unresolved. A pair with equal reports and different required answers disproves every deterministic decoder of that report.
3. **Derive the missing distinction.** Generate candidate observations by pulling a protected readout back along the separating context. Try smaller components, existing expressions and symbolic simplifications. At first you may use the entire composite. Then remove redundant information with evidence. Avoid storing raw states as a universal repair.
4. **Close under use.** Repeat until stable or record the precise frontier. Emit a proposed report, operations on its image, an old-report decoder and the proof obligations. Show necessity and sufficiency separately. A separating pair proves that some repair is required. It does not prove this particular repair is minimal.
5. **Generalize and reuse.** Abstract typed parameters and common hypotheses across different sources. Register a versioned executable schema with a recognizer, constructor, checker, examples, counterexamples and invalidation conditions. On fresh input the saved schema must change what Aleph can do without changing its source code or asking the model again. Disable it and measure the difference.
6. **Try to erase the repair.** Remove each added component, weaken a hypothesis, add an operation, then retract it. Recompute from original evidence when distinctions can merge again. On fixed terms check idempotence, independence of insertion order and equality of incremental and batch fibres. Give the projection from the new quotient to the old one when applicable.

For open or infinite domains, use symbolic Lean proofs, explicit bounded experiments or an honest unresolved result. For binary operations test both argument positions with all permitted fixed contexts. For dependent terms require typed transports. Never infer a unique coarsest repair for arbitrary constraints without proof.

## 6. Run four experiments

**A. Known results.** Recover the LLR append obstruction and the marked-partition theorem. Distinguish actual unbounded append from the four-state absorbing fixture. Replay the three-point example directly from its owners. Test a demand that changes nothing, a demand that forces refinement, a separation visible only after composition, and a demanded repair that invalidates an earlier operation. Compare actual fibres, including retained merges.

**B. A guided transfer into arithmetic.** Read `fm/lean/Aleph/1.1.0.0.161.ShadowPhaseBlindDescent.lean`, especially `hadamard_not_descends`. Use its integer report and mixer as the source of a new question. For each n from 2 through 12 use the complete carrier and operations

$$
X_n=(\mathbb Z/n\mathbb Z)^2,\qquad
F(x,y)=(x^2,y^2),\qquad H(x,y)=(x+y,x-y).
$$

Derive a single symbolic candidate for the least information required by arbitrary repetitions of H. Record the derivation, rejected rivals, exact terms and predicted fibres **before** comparing with exhaustive refinement. Save `predictions.json` as one object keyed by the decimal strings "2" through "12". Each value is a list of n² integer class labels in order n·x+y, with 0 ≤ x,y < n. Freeze a digest and revision. Keep any separately supplied answer key closed until then. Run CP2 independently, compare every pair, preserve surprises and attempt a general Lean proof. Test the role of cancellation and the coefficient domain. This problem was supplied, so it cannot satisfy experiment C.

**C. Unscripted discovery.** Freeze a deterministic selection procedure, search budget, allowed grammar and comparison metrics. Mine actual consumers from the corpus. Find at least one demand and repair outside the examples, files and specific laws named in this prompt. Require a baseline miss, a replayable witness, a generated repair, and an independent check of the newly enabled operation. Then apply the frozen schema to a different import family. Hide target solutions, proof bodies, duplicates, translated copies, aliases and dependent leaks during discovery. Record exactly what the engine, the human and the model each supplied. Count a lookup table for one finite system as a local repair. A general schema must predict results on inputs absent from its construction. If no case qualifies, report the strongest near miss and keep broadening the search within budget.

**D. Try to break the one rule.** Start with a constant readout and only total endomaps. Prove what the rule can generate. Introduce a single extra term, then erase it. Separately take a constant report on three states with lawful answer sets {p}, {p,q}, {q}. Determine whether there is a unique coarsest refinement admitting a common answer per block. Also test the three pairwise-intersecting sets {p,q}, {q,r}, {r,p}. Explain what these examples force you to distinguish between deterministic observation, lawful choice and the origin of a demand.

## 7. The next 20,000 files are a prospective test

Reserve whole families now. Before the next delivery, freeze the engine, learned schemas, split manifest, metrics and resource budget. Rehearse incremental intake with a withheld shard. When new sources arrive, score the frozen system first. Only then permit adaptation. Measure which representations survive, split, become redundant or fail. Compare cold and incremental results. Report duplicate leakage separately. Do not wait for future files to finish today's campaign.

Compare name search, normalized trees, current typed detection with Lean replay, the new engine with its learned schemas disabled, and the full engine under comparable budgets. Report verified reuse, attempted and confirmed false promotions, abstentions, missed known bridges, coverage, cost per checked reuse, peak memory, elapsed time and persistent bytes. Include schema, residual, decoder, proof and receipt costs in any compression claim. Charge for tables, exceptions and any retained source needed for replay. Report distinct classes, encoded bytes and execution cost separately. One false promotion stops promotion in the affected path until repaired and replayed. Continue independent work.

## 8. What I want back

Deliver tested changes, reproducible commands, a current census, a compact evidence ledger and a restart checkpoint. If interrupted, persist the last completed shard, the first outstanding obligation and the exact resume command. On resumption verify the checkpoint and continue. Capture every substantive run by revision, inputs, environment, command, measured result and unresolved work. A partial environment fingerprint cannot certify provenance. A failed `rfl` proves no inequality. Reject mismatched contracts, hidden hypothesis loss, `sorryAx`, stale evidence, tampered receipts and vacuous promotion. Report exact theorem statements and `#print axioms` outputs. Distinguish **PROVED**, **FINITELY CHECKED**, **MEASURED**, **CONJECTURED**, **REFUTED** and **OPEN**.

Give me one page a mathematician can read without opening the code. Identify the source use, what Aleph previously forgot, the smallest witness you found, the representation it constructed, why each added distinction was required, what it still forgets, and where the same construction worked a second time.

End with the shortest surviving rule and an account of everything it still takes for granted. Include the carrier, the first contrast, admissible contexts, comparison, demand, witness and any selection principle. For each, attempt erasure or give the smallest countermodel you found. Separate a description of existing structure from a mechanism that generates it. If two inequivalent worlds satisfy the same rule, exhibit them and identify what the rule leaves undecided. Any proposed physical consequence needs an explicit interpretation and a discriminating observation.

**The decisive question is whether Aleph can explain why a distinction had to come into existence, on precisely which terms, and why no further distinction was needed.**
