# MUSE-IR-004 Checkpoint 1 + owners inspection

AuthorityEffect: None. No push. Work only in `~/workspace/muse_ir004/cp1/`.
Staging: `~/workspace/aleph_ir/omega_engine_one_aleph_ir/` (PR #1273 head `1e2478cb` incl.
`llr/`, per brief; reference merge `06242533` supplied, not re-derived).
Repo fetches: sequential `get_file_contents` on current `main` of
`dbccpage/omega_codex`, copies + blob SHAs in `owners/` / `fetch_log.txt`
(21 fetches). One detector false alarm: naive substring `429` matched
directory JSON; fixed to parse the error structure, then that path fetched
successfully — no rate-limit response was ever received.

## Strongest surviving / failed

**Surviving.** (1) Staging consolidation reproduces: 194-test Python suite
OK, strict pilot regression 27/27, LLR reference sweep passes identically as
script and module. (2) The Lean owners already prove the unmarked
partition/append characterization (`partition_eq_iff_literal`,
`append_observations_eq_iff`, `word_context_equiv_iff`,
`adequate_partition_refinement_injective`) and LLR combine laws
(`combine_normalizeColumn`, `combine_reconstructs`, `combineChecked_*`).
(3) Executable K counterexample passes in the actual machinery
(`counterexample.py`, exit 0).

**Failed / stale.** (1) GOAL-LLR-APPEND-002's expected theorems
`combineLLROption_normalizeLLR`, `combineLLROption_rejects_oob` do not exist
in the fetched owners, and even `partition_append_obstruction` is not among
the target file's `#print axioms` lines, so the host verifier as written
would report all three missing (REJECTED) on a successful compile.
(2) `campaigns.py` `verified_theorems` list names 7 of 9 theorems that do
not exist under those names in `PartitionAppendObstruction.lean`.
(3) Three of five LLR audit scripts cannot run from staging (no `lake`, no
`fm/lean` tree) — fenced, not faked. (4) Staging is behind main: main has
the final-review repair (schema v4, 196 tests/193 pass/3 skip) and the
#1283/#1284 LLR consolidation; staging has schema v3 and no
`test_llr_integration.py`.

**Smallest witness.** `K([7]) = K([8]) = (0,)` but append 7 separates:
`K([7,7]) = (0,0) ≠ (0,1) = K([8,7])`. Marked boundary: `P={7}`,
`K_P([8]) = K_P([9])` under all P/fresh suffixes, but suffix `[8]` separates.

## (a) Docs read; atlas packet gap

Staging `README.md` (110 lines), `claim_ledger.md` (IR-01..IR-21),
`implementation_status.md`, `remediation_log.md` (423 lines), `llr/README.md`
read. Fetched from main: `AGENTS.md` (5,536 B), `CONTRIBUTING.md`
(23,018 B; root Lean pinned `leanprover/lean4:v4.33.0`, line 43), and
`omega_engine_one_aleph_ir/{README,CLAIM_LEDGER,IMPLEMENTATION_STATUS,REMEDIATION_LOG}.md`
— `omega_engine_one_aleph_ir/` **is on main now** (no gap). Subsequent changes vs staging
(diffed): final merge review 2026-12-13 — structural identity recomputed
from exported trees (caller `same_body` demoted to `claimed_same_body`),
index schema v4 (axiom audit in edge identity, pre-v4 DBs refused),
superseded evidence excluded from current queries, ten verify classes,
196-test suite 193 pass / 3 missing-pilot skips, hosted-CI failures
inherited (missing Rust/TS paths); LLR consolidation #1283/#1284 (19 files
from `fm/aleph_llr/` at `cc4b1c4f`, `test_llr_integration.py`, module
invocations `python3 -m llr.<script>`, import walk takes explicit root).
Staging README's "88 tests" and "removal of fm/aleph_llr/ is a separate
deletion" are superseded on main.

Atlas: guide located via `AGENTS.md` ("atlas guide" =
`omega_engine_applications/omega_codex_apps/codex_search/atlas/README.md`, fetched, 8,490 B) and
`atlas/documentation/README.md` fetched (atlas.md itself is 1.9 MB, not
fetched). **Packet gap:** generating a packet needs a repo checkout plus
PostgreSQL/SQLite DAG sync (`omega_memory.py sync-dag`/`build-packet`),
unavailable in cp1 scope; no packet was produced. Exploratory/atlas work
stays separate, per brief.

## (b) Owners inspected; exact signatures

Python (staging): `obstruction.py` (`find_obstructions`,
`partition_word` first-occurrence labelling L350, `llr_append_example`
L388), `refine.py` (`refine_partition`, `llr_append_refinement` L343),
`detect.py` (law patterns, `IncompatibleJoin`), `verify.py` (elaborated
contract validation, `DEFAULT_LEAN` = 4.35.0 toolchain L159-160),
`index.py` (schema v3 staging), `evaluate.py`, `aleph_ir/llr.py`
(`reference_sweep()` accessor loading `llr/reference_sweep.py` by path;
oracle `canonical` = last-occurrence, `decode`, `conflicting`).

Lean (main, copies in `owners/`; line numbers in fetched copies). The `Discovery/` paths below are the pre-retirement module paths. The declarations now live in the numbered owners of `fm/lean/verification/aleph_discovery_crosswalk.tsv`. The line numbers were not re-measured:

- `fm/lean/Aleph/Discovery/PartitionAppendObstruction.lean`
  (ns `Aleph.FiniteReport.IR`, imports TransformationDescent +
  `0.8.1.0.7.LastLiteralAppend`; `partitionWord w := (normalizeColumn w).word`
  L15 — **last-literal word**, unlike Python first-occurrence
  `partition_word`; same induced relation, different labels in general):
  - L23 `theorem partition_eq_iff_literal (w : List Nat) (i j : Nat) (hi : i < w.length) (hj : j < w.length) : (partitionWord w)[i]'(…) = (partitionWord w)[j]'(…) ↔ w[i] = w[j]`
  - L51 `theorem append_observations_eq_iff (u v : List Nat) : (partitionWord u = partitionWord v ∧ ∀ a, partitionWord (u ++ [a]) = partitionWord (v ++ [a])) ↔ u = v`
  - L71 `word_context_equiv_iff : BehavioralEquiv partitionWord WordContextFamily u v ↔ u = v`
  - L82 `theorem adequate_partition_refinement_injective {R : Type} (report : List Nat → R) (refines : ∀ u v, report u = report v → partitionWord u = partitionWord v) (append : ∀ a : Nat, Adequate report (· ++ [a])) {u v} (eq : report u = report v) : u = v`
  - L88-100 `partition_append_obstruction`, `partition_prepend_obstruction`,
    `no_partition_append_decoder`, `no_partition_prepend_decoder` (by decide /
    obstruction_blocks_descent). `#print axioms` L102-105: only
    partition_eq_iff_literal, append_observations_eq_iff,
    word_context_equiv_iff, adequate_partition_refinement_injective.
- `fm/lean/Aleph/Discovery/TransformationDescent.lean`
  (ns `Aleph.Discovery.TransformationDescent`):
  - L61 `theorem behavioralEquiv_coarsest {X R S : Type} (p : X → R) (Tfam : (X → X) → Prop) (rho : X → S) (href : ∀ a b, rho a = rho b → p a = p b) (hadeq : ∀ t, Tfam t → Adequate rho t) : ∀ a b, rho a = rho b → BehavioralEquiv p Tfam a b`
  - Also `Descends`/`Adequate`/`BehavioralEquiv` defs L26-38,
    `WordContextFamily f := ∃ l r, f = fun w => l ++ w ++ r` L140,
    `profile_eq_iff`, `quotientStep_unique`. `#print axioms` L242-249
    (behavioralEquiv_coarsest not printed).
- `fm/lean/Aleph/Discovery/ObservationalAdequacy.lean`
  (ns `Aleph.Discovery.ObservationalAdequacy`): `induced_iff_factors`,
  `coarsest_adequate_refinement` L127, `finite_stabilization_bound` L440,
  `stabilized_eq_behavioralEquiv` L540; `#print axioms` L553-570.
- `fm/lean/Aleph/0.8.1.0.5.LastLiteralCanonical.lean`
  (ns `Aleph.FiniteReport.IR`): `LLR.Structural` 4-condition def L28,
  `structural_iff_decode_normalize` L194, `structuralCheck_exact` L231,
  `boundLLRCheck_reconstructs` L217, `normalizeColumn_word` L172.
- `fm/lean/Aleph/0.8.1.0.6.OccurrenceSelection.lean`:
  `OccurrenceSelection n m := Fin m → Fin n` L13,
  `OccurrenceSelection.select_comp` L33, `selectOccs_iff` L72,
  `restrictCert_indices` L86.
- `fm/lean/Aleph/0.8.1.0.7.LastLiteralAppend.lean`
  (ns `Aleph.FiniteReport.IR`):
  - L44 `theorem combine_normalizeColumn (u v : List Nat) : combine (normalizeColumn u) (normalizeColumn v) = normalizeColumn (u ++ v)`
  - L58 `theorem combine_reconstructs {a b : LLR} (ha : a.Structural) (hb : b.Structural) : (combine a b).Structural ∧ decode (combine a b).word (combine a b).dict = (do let u ← decode a.word a.dict; let v ← decode b.word b.dict; pure (u ++ v))`
  - L88 `def combineChecked (left right : LLR) : Option LLR := if structuralCheck left && structuralCheck right then some (combine left right) else none`
  - L91 `combineChecked_normalizeColumn (u v) : combineChecked (normalizeColumn u) (normalizeColumn v) = some (normalizeColumn (u ++ v))`
  - L96 `combineChecked_spec (left right out) : combineChecked left right = some out ↔ left.Structural ∧ right.Structural ∧ combine left right = out`
  - L102-113 concrete rejects (duplicate dict, out-of-bounds,
    noncanonical numbering) + accept-overlap, by decide.
    `#print axioms` L115-116: combineChecked_spec, combineChecked_normalizeColumn.
- `omega_engine_applications/omega_codex_apps/codex_search/discovery/{campaigns,host_verifier}.py` fetched;
  see (d).

**Marked-partition relevance:** no marked/protected-literal (`P`) version
exists in any fetched owner (grep: no hits). Already proved and directly
reusable: `partition_eq_iff_literal` is the relation characterization of
the unmarked report; `append_observations_eq_iff` /
`adequate_partition_refinement_injective` give injectivity only under
*all* one-literal appends — exactly what fails for `P`-restricted demand
(witness `[8]` vs `[9]`, `P={7}`).

## (c) Consolidation checks reproduced (staging copy)

Toolchains present (`ls ~/.elan/toolchains`): v4.10.0, **v4.33.0**,
**v4.35.0**. Root/repo pin is 4.33.0 (`CONTRIBUTING.md:43`, LLR receipts);
IR staging checks run Lean **4.35.0** (`verify.py` DEFAULT_LEAN, labelled
toolchain-upgraded). No `lake` on PATH; no `fm/lean` tree in staging.

| Command (cwd `~/workspace/aleph_ir/omega_engine_one_aleph_ir`) | Exit | Result |
|---|---|---|
| `python3 -m unittest discover -s tests` | 0 | **194 tests OK** (414 s, contended machine; log `suite.log`) |
| `python3 tests/run_regression.py` | 0 | pass=27 fail=0 skip=0 |
| `python3 tests/run_regression.py --strict` | 0 | pass=27 fail=0 skip=0 (pilot+baseline present locally) |
| `python3 -B llr/reference_sweep.py` | 0 | RESULT pass; inputs 7381, consistent 1765, conflicting 5616 skipped, 7/7 candidate mutations distinct |
| `python3 -B -m llr.reference_sweep` | 0 | identical output (namespace package; no `llr/__init__.py` in staging) |
| `python3 -B llr/import_audit.py` (+ module form) | 1 | entry `fm/lean/Aleph/0.8.1.0.4…` missing under staging root; files 0, missing 1 — unavailable here, fenced |
| `python3 -B llr/differential_check.py` | 1 | FileNotFound `…/aleph_ir/fm/lean/Aleph/0.8.1.0.2…` (Lean/lake-dependent) — fenced |
| `python3 -B llr/canonical_check.py` | 1 | FileNotFound `lake` — fenced |
| `python3 -B llr/compiler_audit.py` | 1 | FileNotFound `lake` — fenced |

Note staging suite count 194 ≠ README "88" (stale) and ≠ main 196
(193 pass/3 skip; staging pilot evidence present, so no skips here).

## (d) Stale campaign audit (GOAL-LLR-APPEND-002)

`campaigns.py:676-686` expects, for target
`PartitionAppendObstruction.lean`, theorems `partition_append_obstruction`,
`combineLLROption_normalizeLLR`, `combineLLROption_rejects_oob`.
`host_verifier.py:200-205` parses only `#print axioms` output of the target
file and matches `th == t or th.endswith("." + t)` (suffix matching exists
in the mechanism; not used as a substitution here). The target prints only
the four theorems listed in (b). Therefore all three expected names would
be reported missing → disposition REJECTED even if compilation succeeds.
`combineLLROption*` / `normalizeLLR` occur nowhere in the fetched Lean
owners.

Binding without conjunct removal / suffix match / weaker substitution:
- `combineLLROption_normalizeLLR` (presumed: checked combine of normalized
  columns = some normalized append) — **actual owner, different name and
  file**: `Aleph.FiniteReport.IR.combineChecked_normalizeColumn`
  (`0.8.1.0.7` L91, exact proposition in (b)), with `#print axioms` receipt
  line in that file. Missing implication for campaign use: none
  mathematically, but the campaign must name this theorem and target/print
  it in a file the verifier runs; as configured it is **unresolved**.
- `combineLLROption_rejects_oob` — nearest actual: `combineChecked_spec`
  (L96, iff characterization: `some out` iff both Structural and combine)
  plus concrete `combineChecked_reject_out_of_bounds` (L105,
  `combineChecked ⟨[9],[7]⟩ (normalizeColumn [8]) = none`). Neither is the
  general "rejects any out-of-bounds input" proposition; that follows from
  `combineChecked_spec` + Structural def but is not a named theorem.
  **Unresolved as stated**; missing implication: derive
  `¬left.Structural ∨ ¬right.Structural → combineChecked left right = none`
  (one step from spec) and name/print it, or restate the expectation to the
  concrete/spec propositions.
- `partition_append_obstruction` exists (L88, `O partitionWord (fun w =>
  partitionWord (w ++ [7])) [7] [8]`) but has no `#print axioms` line, so
  the verifier cannot see it. Fix is adding the print (owner change,
  Jeremy's call), not renaming expectations.

`verified_theorems` audit (`campaigns.py:263-273`, in
`build_llr_bqnf_report`): of 9 entries, only `partition_append_obstruction`
and `partition_prepend_obstruction` exist under those names. Absent:
`K_singleton_eq`, `K_prepend_ne`, `K_append_ne`,
`no_partition_only_prepend_decoder`, `no_partition_only_append_decoder`
(actual: `no_partition_prepend_decoder` / `no_partition_append_decoder`),
`llr_separates_singletons`, `llr_combine_concrete`. The list is stale
draft-era naming; it is a hardcoded report field, not verifier-checked.
Also `used_premises` for GOAL-002 (`campaigns.py` outcome2) cites
`K_singleton_eq`, `K_append_ne`, `relabel_map_checked` — likewise absent
from fetched owners.

## (e) Executable counterexample

`counterexample.py` (assertions, exit 0; run from staging root). Uses
actual `partition_word`, `llr_append_example`, `find_obstructions`,
`llr_append_refinement`, and `aleph_ir.llr.reference_sweep().canonical`.

1. `K([7])=K([8])=((0,),((True,),))`; append 7: `K([7,7])` labels `(0,0)`
   vs `K([8,7])` `(0,1)`; last-literal word agrees on separation;
   labels↔relation agreement asserted on samples; existing machinery:
   0/729 word-only append decoders, obstruction found.
2. `P={7}`: `K_P([8])=K_P([9])` under 36 enumerated suffixes (alphabets
   `{7}` and `{7,10}`, length ≤4), for both first- and last-literal words.
   Reasoning: transposition `8↔9` fixing all other literals (incl. 7 and
   fresh literals) maps `[8]+s` to `[9]+s` for `s` avoiding 8,9; `K` and
   P-marks are invariant under P-fixing relabelling — all lengths, not just
   ≤4. Boundary asserted: suffix `[8]` separates, so indistinguishability
   is relative to P/fresh demand, not unrestricted append.
3. 4-state absorbing fixture distinguished: `llr_append_refinement`
   carrier `[(7,),(8,),(7,7),(8,7)]`, `append_7` absorbing on post states,
   refinement injective there; true append sends `(8,7)→(8,7,7)` with
   `K` changing `(0,1)→(0,1,1)`, orbit unbounded — fixture injectivity does
   not transfer to the unbounded append system.

## Changed paths (this checkpoint)

Created only under `~/workspace/muse_ir004/cp1/`: `REPORT.md`,
`counterexample.py`, `fetch.py`, `fetch_log.txt`, `owners/` (21 fetched
copies/listings), `suite.log`, `regression{,_strict}.log`,
`llr_*.log` (7). Nothing in staging or repo modified; no push.

## Next open obligation

Restate/bind GOAL-LLR-APPEND-002 expectations to actual owners
(`combineChecked_normalizeColumn`, `combineChecked_spec` + derived
reject-none, `partition_append_obstruction` with a `#print axioms` line)
or record them unresolved — campaign/verifier edit is the owner's call.
Then the marked-partition characterization itself: no `P`-marked owner
exists; smallest next theorem is the `K_P` kernel characterization under
P-append demand, with `[8]`/`[9]`, `P={7}` as the separating boundary
against the all-append injectivity of `append_observations_eq_iff`.

## Fences

- Lean owners read as source on main; not compiled here (no lake, no repo
  checkout) — theorem status is as-written + `#print axioms` lines present,
  axiom contents not re-observed. Root 4.33.0 vs IR 4.35.0 kept distinct.
- Atlas packet unobtainable in scope (needs checkout + DAG store).
- LLR differential/canonical/compiler/import audits unavailable from
  staging; historical receipts in `llr/evidence/` not re-verified.
- Staging ≠ main (schema v3 vs v4 etc.); checks above are staging-copy
  results, main results are as documented in fetched main docs.
- Finite Python evidence (counterexample, sweep) establishes only its
  enumerated scope plus the stated relabelling argument.
