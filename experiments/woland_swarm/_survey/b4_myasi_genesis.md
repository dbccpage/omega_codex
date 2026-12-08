# B4 survey: MYASI and genesis controls

AuthorityEffect: None
authorized_by: None

## Terms

holds_on: lines opened in this pass from `experiments/myasi/myasi.py`, `experiments/myasi/Myasi.lean`, `experiments/myasi/test_myasi.py`, `experiments/myasi/PROPOSAL.md`, `experiments/myasi/README.md`, `experiments/myasi/READING.md`, `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md`, `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean`, `experiments/0_u0_u1_genesis_results/code/five_controls.py`, `experiments/0_u0_u1_genesis_results/lean4/FiveControls.lean`, `experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md`, and the on-disk glyph packet `experiments/0_u0_u1_genesis_results/03_glyph-growth/` (`prompt.md`, `astra.md`, `fugu.md`, `nemotron.md`). Those myasi paths and the indexed genesis paths appear in `experiments/anomalon/MASTER_FILE_LIST.tsv`. A search of that TSV for `03_glyph-growth` returned no row. The glyph packet is on disk and outside the 35-row genesis slice of the index.

supplies_terms: this survey only. It is not a DAG landing, not a Lean kernel, and not a Python grade.

Receipt: each losing item cites lines opened with `read_file`. This pass did not re-run `python` or `lean`. Counts below are exact integers taken from those lines. No float, NaN, or Inf is used as a hash, price, rank, or grade.

## What this pass supports

Ten losing items. Six are exhibited by the MYASI one-step machine or by the S(2) to S(3) notes. Four are rule labels `O017`, `O018`, `O030`, and `O047` present in the Woland solver text. No separate countermodel file under those four names was found in the trees searched.

## What this pass does not support

It does not support a claim that `experiments/myasi/test_myasi.py` failed, that `Myasi.lean` failed to elaborate, or that the four O-labels are Lean declarations. It does not support a homology rank for `s_n`. It does not edit `experiments/0_u0_u1_genesis_results/`.

## Narrowest claim

On the opened lines, the identity copy, the two-vertex loop, the cancelled triangle boundary, the demand-set cardinality, the open S(2) to S(3) glyph bridge, and the caller-supplied judge bit are recorded failures or open gaps. The four O-labels are sentences in one solver file, not located countermodel modules.

## Next test

A later seat can add a falsifier that passes a non-bool judge flag and a lone `joint_witness` set true, and can look for O-label bodies outside the trees named in the unread list. This seat did not run that falsifier.

## Losing items

finding_count: 10

### B4-01 Identity lift does not discharge

The losing move is to treat the identity lift as a repair that clears an obstruction.

Witness. `identity_obstruction_after` returns the bit it was given (`experiments/myasi/myasi.py:68-70`). On discharge, repair `"identity"` stores that bit and refuses with `identity_keeps_obstruction` when the bit stays true (`experiments/myasi/myasi.py:280-287`). The opened test expects that reason, both obstruction bits true, and `authorized` false (`experiments/myasi/test_myasi.py:36-51`). The proposal records the same counterexample (`experiments/myasi/PROPOSAL.md:34`, `experiments/myasi/PROPOSAL.md:81`).

Scope gap. `Myasi.lean` defines `obs` as the constant true map on `Unit`, then states `obs () = true` and `obs (id ()) = true` (`experiments/myasi/Myasi.lean:39-42`). That statement holds because the predicate is constantly true. It does not exhibit a nontrivial section. The Python refusal is the narrower witness: a copied true bit.

What it does not support: that every endomorphism keeps every obstruction, or that a non-identity section was checked.

Next test: a two-point carrier whose identity endomorphism is refused and whose non-identity transport is a separate case.

Winning replacement on disk: the refusal code in `one_step`. A general section calculus is not in this folder. PROPOSED_NEW_ARTIFACT.

### B4-02 A loop does not repair a disconnection

The losing move is to count a loop as lowering the number of undirected components.

Witness. On vertices `("a", "b")`, the empty edge list and the loop `(("a", "a"),)` both return component count 2, and the edge `(("a", "b"),)` returns 1 (`experiments/myasi/myasi.py:124-141`). `component_count` unites endpoints only when they differ (`experiments/myasi/myasi.py:124-126`). The test expects `empty == 2`, `loop == 2`, `edge == 1` (`experiments/myasi/test_myasi.py:66-72`). The proposal states the same two-vertex case (`experiments/myasi/PROPOSAL.md:36`, `experiments/myasi/PROPOSAL.md:77`).

Scope gap. `componentsAfterLoop` is definitionally the identity on `Nat`, and `componentsAfterEdge` is subtraction of 1 (`experiments/myasi/Myasi.lean:56-63`). `loopPreserves` is `rfl`. `edgeLowers` is `Nat.sub_lt` for every positive `Nat`. Those statements do not take a vertex set or an edge. They do not separate a loop, an intra-component edge, and an edge between distinct components. The Python fixture is only the two named vertices.

What it does not support: a component theorem for every finite graph, or a Lean graph object.

Next test: three vertices, a loop on one component, and an edge inside an already joined pair, with the Lean statement quantified over that graph.

Winning replacement on disk: `graph_component_report` for the two-vertex fixture. A graph-carrying Lean statement is PROPOSED_NEW_ARTIFACT.

### B4-03 A zero boundary sum is not an empty fiber

The losing move is to read a cancelled boundary as an empty fiber, or as the zero cycle.

Witness. The triangle cycle `(1, 1, 1)` has boundary `(0, 0, 0)` (`experiments/myasi/myasi.py:90-103`). The record sets `zero_sum_is_empty_fiber` to the constant `False` and sets `admits_retraction` by comparing the cycle, not the boundary, to `(0, 0, 0)`. The test expects that constant and a false retraction (`experiments/myasi/test_myasi.py:54-63`). Lean states `triangleBoundary (1, 1, 1) = (0, 0, 0)` and `(1, 1, 1) ≠ (0, 0, 0)` (`experiments/myasi/Myasi.lean:48-54`). The proposal separates a cancelled boundary from an empty fiber (`experiments/myasi/PROPOSAL.md:34`, `experiments/myasi/PROPOSAL.md:90`).

Scope gap. `triangle_obstruction` never calls `fiber_descent`. The empty-fiber side is a written constant, not a computed fiber. The shared key `admits_retraction` is a different predicate on the two-point record: there it is `boundary == (0, 0)` after `edge_boundary(0, 1, 2)` returns `(-1, 1)` (`experiments/myasi/myasi.py:73-87`). Lean's two-point statement is only `(-1, 1) ≠ (0, 0)` (`experiments/myasi/Myasi.lean:44-46`). No fiber type appears in `Myasi.lean`.

What it does not support: a homology computation, an Ext group, or a derived comparison between this boundary and `fiber_descent`.

Next test: build an empty report fiber and a zero-boundary cycle as two values in one record, and stop using one key for both retraction predicates.

Winning replacement on disk: the constant flag plus the nonzero cycle. A paired fiber object is PROPOSED_NEW_ARTIFACT.

### B4-04 `s_n` is not `dim H`

The losing equation is to identify the stage demand count with the dimension of a homology group.

Witness. `demand_account` sets `s`, `d`, `b`, and `s_next` to `len` of the previous set, the discharged set, the births, and the next set, and refuses unless `s_next == s - d + b` (`experiments/myasi/myasi.py:31-65`). The opened test uses previous `{"a", "b", "c"}`, discharged `{"b"}`, born `{"d"}`, and expects `s_next == 3` (`experiments/myasi/test_myasi.py:13-18`). Lean `nextCount` is `previous - discharged + born` on a `Nat` structure (`experiments/myasi/Myasi.lean:10-27`). The proposal says `s_n` is not the size of a homology group, and that the two-point and triangle fixtures are not simplicial homology or Ext (`experiments/myasi/PROPOSAL.md:24-26`, `experiments/myasi/PROPOSAL.md:108`). The whole of `myasi.py` and `Myasi.lean` was opened. Neither file defines a homology rank.

What it does not support: a Betti-number calculation, or a match between the historical ledger `0, 1, 2, 2, 4, 5, 6` and a glyph cost. That ledger is prose in `PROPOSAL.md:26`. The machine does not compute it.

Next test: none inside this folder until a homology carrier is supplied. Until then the equation stays refused.

Winning replacement on disk: the set-cardinality account. A homology comparison is PROPOSED_NEW_ARTIFACT and is not required for the demand check.

### B4-05 The S(2) to S(3) glyph bridge stays open

The losing move is to treat the response-item minimum `(2, 1)` as a closed fresh-glyph increment.

Witness in MYASI. The proposal leaves the bridge open: spell the unary mark in the inherited alphabet, or show that every cheaper spelling fails. It says the S(3) item minimum of two items is not yet a glyph-count entry (`experiments/myasi/PROPOSAL.md:26`, `experiments/myasi/PROPOSAL.md:118`). The folder README records the same open bridge (`experiments/myasi/README.md:19`).

Witness in the indexed reading note. `TFQ-0514` stays open until a spelling and a reader policy are fixed (`experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md:85`). The same note lists `MSS-2 = S(2)` under refuted labels and names `mss2_ne_s2_base` (`experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md:83`, `experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md:98-99`). This pass did not open that Lean symbol.

Witness in the glyph packet, which is on disk and absent from `MASTER_FILE_LIST.tsv`. The prompt asks for the actual S(2) to S(3) separation, two ledgers, and whatever remains before a positive glyph increment (`experiments/0_u0_u1_genesis_results/03_glyph-growth/prompt.md:5-7`). Astra's framed replay records fresh types none and increment 0, and says the two-item floor does not supply the glyph lower bound (`experiments/0_u0_u1_genesis_results/03_glyph-growth/astra.md:42-52`). Fugu records item count 2 and arity component 1, then leaves a positive primitive-glyph increment open for the native grammar (`experiments/0_u0_u1_genesis_results/03_glyph-growth/fugu.md:172-184`, `experiments/0_u0_u1_genesis_results/03_glyph-growth/fugu.md:248-267`).

Losing row inside the same packet. Nemotron's ledger B lists fresh glyph types 1 for unary form `U` (`experiments/0_u0_u1_genesis_results/03_glyph-growth/nemotron.md:70-77`). Later in the same file the increment is not forced until a spelling convention and a lower bound over every permitted encoding are supplied (`experiments/0_u0_u1_genesis_results/03_glyph-growth/nemotron.md:117-131`). The ledger row loses against that later fence and against the zero-fresh framed encodings in the other two notes.

What it does not support: that any of the three notes ran Lean or Rust in this pass, or that a native parser was checked here. Astra says the supplied span contains locators rather than Lean bodies and that the hand replay was not a Lean run (`experiments/0_u0_u1_genesis_results/03_glyph-growth/astra.md:7`).

Next test: one fixed inventory, one reader, one price for framing, and a lower bound that rules out every cheaper permitted encoding, including the length encoding.

Winning replacement on disk: the open-bridge sentences in `PROPOSAL.md` and `reading_path/01_one_report_two_futures.md`. A closed glyph spelling is PROPOSED_NEW_ARTIFACT.

### B4-06 A caller boolean is not an outside judge

The losing move is to let the caller supply the judge bit that unlocks a move, or to copy a caller bit into `holds_jointly`.

Witness. `StepRequest.external_judge` defaults to false (`experiments/myasi/myasi.py:223`). `_admit` refuses `self_authorization` when `not req.external_judge` (`experiments/myasi/myasi.py:269-270`). After that gate, discharge, build, and enlarge copy `req.joint_witness` into `holds_jointly` (`experiments/myasi/myasi.py:292`, `experiments/myasi/myasi.py:302`, `experiments/myasi/myasi.py:316`). `one_step` then sets `authorized` to false, `proposal_is_execution` to false, and `actually_ran` from `bool(req.execute)` when the move is not refuse (`experiments/myasi/myasi.py:320-331`). The opened file has no `type(... ) is bool` test. The proposal says the outside judge arrives as a boolean the caller supplies, that the bit does not name the judge, and that it does not set `authorized` (`experiments/myasi/PROPOSAL.md:46-52`, `experiments/myasi/PROPOSAL.md:118`). The README says the same (`experiments/myasi/README.md:19`, `experiments/myasi/README.md:46`).

Opened tests. `external_judge=False` yields `self_authorization` and `authorized` false (`experiments/myasi/test_myasi.py:99-109`). `external_judge=True` with `joint_witness=False` can pass locally while `holds_jointly` is false and `authorized` is false (`experiments/myasi/test_myasi.py:134-154`). The whole of `test_myasi.py` was opened. No test sets `joint_witness` true, and no test passes a non-bool judge flag. This pass did not execute such a payload. The source still keys move acceptance on the truth of the caller field and copies the joint field.

What it does not support: that a caller can set `authorized` through `one_step`. The function overwrites that field to false. What it does not support: that the overwrite checks who the judge is.

Next test: reject a non-bool `external_judge`, reject `joint_witness=True` from a single caller, and keep `actually_ran` from following the caller execute flag alone.

Winning replacement on disk: the forced `authorized: False` line. A party-identified judge Receipt is PROPOSED_NEW_ARTIFACT.

### B4-07 `O017` pairwise template

The label exists at `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:79`. The losing move named there is to force gluing, temporal or horizon, destructive-policy, and verifier-replay obstructions into one pairwise template without a compatibility adapter.

Search. The label string was not found under `experiments/myasi/`, the other opened genesis controls, `atlas/**/*.md`, or `dag/**/*.md`. The only other markdown hit in `experiments/anomalon/` was the consolidation prompt that names the label. No countermodel module named `O017` was opened. PROPOSED_NEW_ARTIFACT for that body.

Related machine fact, not a discharge of the label. MYASI's collision check is one report map and one answer map (`experiments/myasi/myasi.py:144-164`). It does not encode a horizon pair or a destructive-policy pair. `five_controls.obstructs` is the same collision shape on a pair of integer pairs (`experiments/0_u0_u1_genesis_results/code/five_controls.py:52-54`). That is one template. It is not an adapter across the families named in the solver sentence.

What it does not support: a finite countermodel stored under the name `O017`.

Next test: locate or write the missing countermodel body, then cite it. This survey does not invent the carrier.

### B4-08 `O018` host bookkeeping

The label exists at `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:21`. The losing move is to treat host `Nat`, equality, or finite enumeration as structure generated by the object, or to treat a host index of a tower as a derivation of the natural numbers.

Search. Same absence as B4-07 for a separate countermodel file. PROPOSED_NEW_ARTIFACT for that body.

Related machine fact. `Demand.previous` is host `Nat` (`experiments/myasi/Myasi.lean:10-17`). `StepRequest.stage_n` is a caller `int` defaulting to 0, and enlarge writes `stage_n + 1` (`experiments/myasi/myasi.py:214`, `experiments/myasi/myasi.py:313`). The proposal says the index `n` names a stage and is not a symmetric group and not the glyph total (`experiments/myasi/PROPOSAL.md:5`). The folder does not derive `Nat` from glyphs. The losing equation is the derivation the label forbids. The machine does not contain that derivation, and it also does not contain a separate host-assumption record under the name `O018`.

What it does not support: that stage arithmetic in `Myasi.lean` is an object-level construction of the naturals.

Next test: a receipt field that lists host `Nat` as a host assumption, distinct from the glyph inventory.

### B4-09 `O030` constant fiber versus executable elimination

The label exists at `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:90`. The losing move is to treat fiber constancy (`Resolves`: a total decoder on the realized image) as executable total decoding (`Eliminable`).

Search. No separate countermodel file under that name. PROPOSED_NEW_ARTIFACT for that body.

Related machine fact. `fiber_descent` returns a dict on the image when answers agree on equal reports, and returns no decoder when they split (`experiments/myasi/myasi.py:144-164`). The test expects `{"r": "a"}` in the constant case and `None` in the split case (`experiments/myasi/test_myasi.py:75-81`). The proposal says a decoder of a constant realized image is still not an authorization (`experiments/myasi/PROPOSAL.md:52`). `one_step` can refuse `split_fiber` when the judge reads that report (`experiments/myasi/myasi.py:272-275`). The machine has no flag named `Resolves` and no flag named `Eliminable`. The dict is a lookup on keys already in the image. That is closer to the solver's decoder-on-the-image clause than to a further executable elimination bit. Collapsing those two statuses loses. The opened code keeps `authorized` false and does not record the two statuses as distinct fields.

Lean records a different finite obstruction: equal reports and unequal answers leave no function of the report that reproduces the answers (`experiments/myasi/Myasi.lean:29-37`). That statement does not mention `Eliminable`.

What it does not support: that the Python dict is an authorization, or that this pass found an `O030` module.

Next test: two receipt fields, one for a decoder on the realized image and one for executable elimination, with a case where the first is present and the second is absent.

### B4-10 `O047` a silent finite prefix does not certify absence

The label exists at `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/0_woland_retinue_solver.md:33`. The losing move is to treat a silent prefix or an incomplete search as certifying absence, unless the search is complete for the class under the declared terms.

Search. No separate countermodel file under that name in the trees searched. PROPOSED_NEW_ARTIFACT for a file that carries the label.

Related finite check, not labeled `O047`. `OpenTerms.Witness.cannot_certify_exhaustion` states that a policy which returns true only on exhausted modes does not return true on the sealed source at any finite fuel (`experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean:177-186`). `opposite_futures` records agreement for `D` calls between the sealed source and a live source that still recovers (`experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean:264-269`). Those statements were not rebuilt in this pass. They are a finite witness in the indexed genesis tree for the silence pattern the `O047` sentence names. `inspect` can return true on the sealed source when a bound `D` is part of the policy (`experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/OpenTerms.lean:190-210`). That is a different terms package: the bound is supplied. It does not turn an unbounded silent prefix into a certificate.

What it does not support: that `cannot_certify_exhaustion` is the body of `O047`, or that its axiom list was printed in this pass. The `#print axioms` lines sit later in the same file and were not executed here.

Next test: run the axiom print already written at the bottom of `OpenTerms.lean`, and either attach the label `O047` to that theorem on a new record or keep the label unmatched.

## Claim hygiene for the ten items

1. Supports: the six MYASI or glyph failures above, plus four solver labels whose separate countermodel files were not found.
2. Does not support: a rebuilt Lean kernel, a failed test run, a homology identification, a closed S(2) to S(3) glyph increment, or an authority effect other than None.
3. Narrowest claim: on the opened lines, those ten moves lose or stay open, and `one_step` still overwrites `authorized` to false.
4. Next test: the non-bool judge falsifier, the three-vertex loop, the paired empty-fiber record, and a search for O-label bodies outside the unread list.

## Files not opened

MYASI paths present in the tree and not opened with `read_file`:

- `experiments/myasi/reports/F5_CORRECTION.md`
- `experiments/myasi/reports/README.md`
- `experiments/myasi/reports/adversary-interpretation.md`
- `experiments/myasi/reports/adversary.md`
- `experiments/myasi/reports/antibody_transport.md`
- `experiments/myasi/reports/application.md`
- `experiments/myasi/reports/counterexamples.md`
- `experiments/myasi/reports/glyphs-separation.md`
- `experiments/myasi/reports/glyphs.md`
- `experiments/myasi/reports/partial-domains.md`
- `experiments/myasi/reports/prover-fibres.md`
- `experiments/myasi/reports/prover.md`
- `experiments/myasi/reports/checks/check_tasks.py`
- `experiments/myasi/reports/checks/check_tasks_results.txt`
- `experiments/myasi/reports/checks/orchestrator_check.py`
- `experiments/myasi/reports/checks/orchestrator_results.txt`
- `experiments/myasi/reports/lean/ReportMinimum.lean`
- `experiments/myasi/reports/lean/ReportObstruction.lean`
- `experiments/myasi/reports/lean/lean_compile.txt`
- `experiments/myasi/reports/new_evidence/NEW_EVIDENCE_REPORT.md`
- `experiments/myasi/reports/new_evidence/NewEvidence.lean`
- `experiments/myasi/reports/new_evidence/bisim_checker.py`
- `experiments/myasi/reports/new_evidence/bisim_checker_results.json`
- `experiments/myasi/reports/new_evidence/new_evidence_lean_compile.txt`
- `experiments/myasi/reports/new_evidence/test_bisim_checker.py`
- `experiments/myasi/reports/intervention_indistinguishability/CORRECTION_AND_SCOPE.md`
- `experiments/myasi/reports/intervention_indistinguishability/README.md`
- `experiments/myasi/reports/intervention_indistinguishability/check_observations.py`
- `experiments/myasi/reports/intervention_indistinguishability/decider.md`
- `experiments/myasi/reports/intervention_indistinguishability/indistinguishability-check.md`
- `experiments/myasi/reports/intervention_indistinguishability/indistinguishability-run.txt`
- `experiments/myasi/reports/intervention_indistinguishability/opposer.md`
- `experiments/myasi/reports/intervention_indistinguishability/proposer.md`
- `experiments/myasi/reports/intervention_indistinguishability/swarm-record.md`
- `experiments/myasi/reports/intervention_indistinguishability/test_check_observations.py`

Indexed genesis paths not opened with `read_file`:

- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/README.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/README.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/asi_prompt.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/astra6_2_max.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/deepseek.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/fugu.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/fugu_asi_limits.md`
- `experiments/0_u0_u1_genesis_results/0_jeremys_insanity/ASI/nemotron.md`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/astra.md`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/fugu.md`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/nemotron.md`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/prompt.md`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/receipts/astra-01.json`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/receipts/fugu-01.json`
- `experiments/0_u0_u1_genesis_results/06_woland-receipt/receipts/nemotron-01.json`
- `experiments/0_u0_u1_genesis_results/code/test_five_controls.py`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/FiniteRecords.lean`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/README.md`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/history.csv`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/history.rs`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/recorder.rs`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/replay.rs`
- `experiments/0_u0_u1_genesis_results/finite_record_controls/tensor.rs`
- `experiments/0_u0_u1_genesis_results/reading_path/00_who_is_in_scope.md`
- `experiments/0_u0_u1_genesis_results/reading_path/02_whose_answer_reached_me.md`
- `experiments/0_u0_u1_genesis_results/reading_path/03_when_two_endings_agree.md`
- `experiments/0_u0_u1_genesis_results/reading_path/04_one_repair_for_every_completion.md`
- `experiments/0_u0_u1_genesis_results/reading_path/05_what_survives_a_loop.md`
- `experiments/0_u0_u1_genesis_results/reading_path/06_what_the_model_supplies.md`
- `experiments/0_u0_u1_genesis_results/reading_path/check_slices.py`

`OpenTerms.lean` was opened only through the header, `cannot_certify_exhaustion`, `inspect`, and `opposite_futures`. The rest of that file was not opened. `0_woland_retinue_solver.md` was opened through the O030 sentence, not through the later tape. `FiveControls.lean` was opened through `scalar_after_charge`, not past that theorem. `01_one_report_two_futures.md` was opened from the S(n) track through the stage-1 status, not from the start of the file. `READING.md` was opened in full and is not in the unread list.

Other on-disk genesis directories were listed and not opened, except the four glyph-packet files named above: `01_mark-and-reader/`, `02_finite-completion/`, `04_read-and-update/`, `05_who-answered/`, `07_mub-leaf/`, `08_frozen-genesis/`, plus `GENESIS.md`, `NAMING_CONVENTION.md`, `source_catalog.yaml`, `test_verify.py`, and `verify.py`. Receipts under `03_glyph-growth/receipts/` were not opened.
