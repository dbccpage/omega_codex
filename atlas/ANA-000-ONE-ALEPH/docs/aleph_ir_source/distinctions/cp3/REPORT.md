# REPORT — MUSE-IR-004 Checkpoint 3

Marked partition math + regression targets + proof + Lean bridge.
Work confined to `~/workspace/muse_ir004/cp3/`. Not pushed.
AuthorityEffect: None. Exact Python stdlib; Lean core-only.

## Deliverables

- `marked.py` — K relation, first/last label presentations, canonical
  marked encoding (probed `('P',p)`, unlabelled `('U',rank)`), induced
  append with stated domain/terms, singleton + suffix profiles, fibres,
  decoder under threshold.
- `test_marked.py` — 20 unittest tests, all pass (exit 0): presentations
  incl. `[7,9,7]`, empty word, renamings preserving probe identity,
  repeated/missing probes, reordered occurrences, changed-P
  invalidation, append domain, threshold/fresh failure, fibre equality.
- `regression.py` — recomputation from scratch; `--heldout` mode.
- `HELDOUT.md` — predictions pre-registered before any computation;
  unedited after running.
- `PROOF.md` — inspectable proof, tagged PROVED / FINITELY CHECKED /
  ASSUMED / REFUTED / OPEN, open obligations O1–O5.
- `MarkedPartition.lean` — core-only bridge, compiles exit 0.

## Regression verdicts (main)

A={7,8,9}, inputs lengths 0..4 (121 words), all 8 subsets P, suffixes
lengths 0..3 (outputs longer than 4 included). Fibres compared as actual
partitions; reference partition from explicit suffix enumeration of K
alone, no self-loop substitution. Fibre equality
marked = singleton = suffix≤3 holds for every P under relation,
first-label, and last-label presentations.

| Target (supplied) | Recomputed | Verdict |
|---|---|---|
| probes0: 1 subset, 23 classes, 282 merged pairs | 23, 282 | VERIFIED |
| probes1: 3 subsets, 63 classes, 58 merged | 63, 58 each | VERIFIED |
| probes2: 3 subsets, 121 classes, 0 merged | 121, 0 each | VERIFIED |
| probes3: 1 subset, 121 classes, 0 merged | 121, 0 | VERIFIED |

`python3 regression.py` exit 0.

## Held-out verdicts

A={7,8,9,10}, lengths 0..3 (85 words), all 16 subsets P
(`python3 regression.py --heldout`, exit 1 because one pre-registered
prediction is refuted — that is the recorded outcome, not a code error):

- P1 fibre equality (all P, both conventions): VERIFIED.
- P2 class counts 9/23/51/85/85 for |P|=0..4: REFUTED at |P|=2 —
  actual 50, not 51. Cause: hand count allowed a length-3 partition
  with 3 unlabelled classes, impossible with only 2 unprobed literals
  (markings of a b-block partition need b−k ≤ |A∖P| unlabelled classes).
  Corrected count: length-3 contributes 36, total 50.
- P3 merged pairs |P|=1: 153 VERIFIED; |P|=3,4: 0 VERIFIED;
  ranges |P|=0: 558 > 153, |P|=2: 35 ∈ (0,153) VERIFIED.
- P4 non-injectivity witness for |P|≤2: VERIFIED.
- P5 append determination as pre-registered ("report alone iff no
  unlabelled class"): REFUTED as stated / refined — 180 cases with no
  finite witness, all sole-unprobed-literal cases. With the known-
  alphabet term priced in (`A∖P={a}`), append is determined; the
  A-aware refinement is VERIFIED on all cases, and every remaining
  undefined case has a finite witness in the input set. `marked.py`
  now takes the optional `A` term explicitly.

## Proof summary

`M_P(x)=M_P(y) ⟺ K(x)=K(y)` + probed marks agree `⟺ x ~_P y ⟺`
singleton profiles equal, via old-old / old-new / new-new pair
classification. Universal property: any K-refining, probed-append-stable
report identifies at least as much as marked; marked is adequate, hence
coarsest adequate — cost minimized is distinctions (the partition), not
bits or computation; dictionary representation is not a storage lower
bound. Induced append ops exist uniquely on the realized image;
extension beyond the image / decoder requires a priced choice/section
term. Threshold: on A* with fixed finite known A, injectivity iff at
most one unprobed literal; min distinct fixed named probes
`= max(0,|A|−1)`, empty alphabet (A*={ε}, min 0) and singleton alphabet
(P=∅ injective, min 0) checked. Adaptive probing, unknown alphabet, and
encoding distinctions separated; fresh-unprobed smallest counterexample
`[c]` vs `[d]`, c≠d∉P. Full statements/dependencies/terms/tags and open
obligations O1–O5 in `PROOF.md`.

## Lean bridge assessment

Inspected staging `~/workspace/aleph_ir/work/baseline/src/fm/lean/Aleph/Discovery/`
(`cp1/owners/` was empty; no fetch needed, no 429 exposure):
`PartitionAppendObstruction.lean` proves recovery from K + append
observations for ALL literals (`append_observations_eq_iff`,
`adequate_partition_refinement_injective`, `word_context_equiv_iff`) and
the unmarked append obstruction. No probe subset P, no marked report, no
~_P characterization exists there; `ObservationalAdequacy.lean` is
generic transformation-descent machinery. The marked characterization
was missing, so `MarkedPartition.lean` is new, not a duplicate.

Formalized in full (not just key lemmas), on `List Nat`, P as membership
list, unlabelled classes named by first-occurrence index (encoding
variant of Python's rank naming; equivalence FINITELY CHECKED, formal
equivalence OPEN O1):

- `marked_eq_iff_all_futures`, `marked_eq_iff_singleton` — characterization
- `marked_determines_append_probe`, `marked_refines_k`
- `k_alone_not_determine` — K alone insufficient, `[7]` vs `[8]`
- `universal_coarsest` — universal property
- `injective_of_at_most_one_unprobed`, `fresh_unprobed_failure` — threshold
- `firstLabels_eq_iff` — first-label presentation of K

Compile: `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
MarkedPartition.lean` exit 0, no imports, no sorry (grep count 0).
`#print axioms`: all listed theorems depend only on `[propext,
Quot.sound]` (`k_alone_not_determine`: `[propext]`); no sorryAx, no
Classical.choice. Not formalized: last-label presentation (O2),
rank↔first-index encoding equivalence (O1), induced-op/decoder extension
beyond image (proved non-canonical in PROOF.md; no Lean statement).

## Fences

- Finite checks cover stated bounds only; general claims rest on
  PROOF.md / Lean, not enumeration.
- Held-out P2/P5 refutations stand as recorded; HELDOUT.md unedited.
- No push, no authority exercised. AuthorityEffect: None.
