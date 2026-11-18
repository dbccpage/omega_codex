# Finite to continuum integration, 2026-11-11

Source: `atlas/archive/030_finite_to_continuum` (11 sources, each with a `.contract.score.yaml`).
Result: 8 DERIVED nodes (F1 to F8), 4 OWED nodes (G1 to G4), 23 edges, 6 core-only Lean modules
(103 theorems, 49 statement mutants), 3 stdlib Python checks (16 tests). Ids as assigned against main c63603b with DER-173
reserved for PR #40: see `ids.json`.

| Slice | Id | Carrier | Lean theorems | Python |
|---|---|---|---|---|
| F1 Finite cyclic duality | DER-174 | `FiniteToContinuum.FiniteCyclicDuality` | 27 | |
| F2 Exact character orthogonality | DER-175 | `FiniteToContinuum.CharacterOrthogonality` | 17 | |
| F3 Dyadic character stabilization | DER-176 | `FiniteToContinuum.DyadicCharacterStabilization` | 27 | |
| F4 Dyadic dual threads | DER-177 | `FiniteToContinuum.DyadicDualThreads` | 12 | |
| F5 Cochain symmetry | DER-178 | `FiniteToContinuum.CochainSymmetry` | 7 | |
| F6 Interval enclosures | DER-179 | `FiniteToContinuum.EnclosureAlgebra` (anchor) | 6 | `check_ftc_interval_calculus.py` |
| F7 Defect carriers | DER-180 | same anchor | 5 | `check_ftc_discretization_defect.py` |
| F8 Neville extrapolation | DER-181 | same anchor | 2 | `check_ftc_neville_extrapolation.py` |
| G1 Integer selection on the dyadic dual | OWE-47 | admissions `dyadic_integer_thread_selection_admission`, `integer_thread_discrete_topology_admission` | | |
| G2 Circle dual and Haar integral | OWE-48 | `circle_haar_integral_admission` | | |
| G3 Primitive 2^n-root tower | OWE-49 | `primitive_dyadic_root_tower_admission` | | |
| G4 Declared regularity constants | OWE-50 | `declared_regularity_constant_admission` | | |

Derivations: `docs/ftc_finite_to_continuum.md`. OWED table: `FTC_OWED.md`.

## Main finding

The compatible character threads of the dyadic tower are the 2-adic integers. No finite level separates
the integer threads from the others: the inverse-of-three thread is a thread of no integer, yet
every finite prefix of it is a natural number's (F4). So the finite tower does not select Z, and "the dual is Z, hence its dual is the
circle U(1)" is a priced input (G1), not a consequence. Stage 2 of the legacy programme already
called it a modelling declaration; F4 states exactly what is declared.

## Change from the agreed plan

F6 to F8 were planned as Python-only nodes. The audit generator accepts a Python-only DERIVED
node only for DER-20 (hard-coded), so instead of editing the generator a small Lean anchor
module, `EnclosureAlgebra`, carries the exact algebra the three checks rely on (interval
sum, difference, product, outward rounding; defect enclosure and refinement; the trapezoid error
`1/(6 N^2)` on `x^2` by induction; Neville two-node exactness). No generator source was edited.

## Review

Three independent readers (one per group of slices) read every module, check and node text
against the legacy sources. They found no unsound enclosure (fuzzed against a 120-digit
oracle). Fixed after review: F3 claimed eventual equality of unnormalized sums (only the
normalized sums are constant; normalized statements added); the pi checks could not detect a
shifted pi and the host witness was vacuous (independent reference digits added); the trapezoid
sum was not defined in Lean and two anchor fixtures were bare numerals (now defined, and both
statements are general); the cochain symmetry zero law was redundant and is now derived;
two-dimensional duality lacked its injective half and the converse construction (added); an
integer thread was not a `Thread` (added); refinement and one refusal count were vacuous
(tightened); mutants killed only by name resolution were replaced, and the test now rejects
them; two thematic edges without an import were dropped; node texts were corrected where they
said more than the Lean.

### Second review (Jeremy, 2026-11-11), all addressed

- G1 now separates the discrete route (dual Z_2, integers a proper subgroup, bidual A) from the
  topological route (circle topology, continuous dual Z, completion U(1); A is not locally
  compact, so reflexivity does not apply to A).
- `refine` refuses carriers of different declared observables (counterexample: [-1, 1] about 0
  and [1, 3] about 2 meet in {1}); the Lean `refinement_encloses` already assumed one value.
- `neville_at_zero` validates p (int >= 1, no float, Fraction or bool), exact values, and one
  value per length; 8 new refusals.
- F1-F5 carry `evidence_class: FORMALLY_CORRESPONDENT`, F6-F8
  `LEAN_ANCHORED_COMPUTATIONAL_CHECK`; the audit generator passes the field through and names
  the anchored nodes (the only generator change).
- Each Lean mutant compile has a 300 s limit; a timeout fails the test as INCONCLUSIVE.
- A combined #41 + #42 test merge was built and run locally (see the PR).

### Third review (external review of #43, 2026-11-11), all addressed

- SK-01: `trapezoid()` defaulted every integrand to one observable name, so `x^2` at N = 1 and
  `x^3` at N = 2 (each valid) were refined to `[1/3, 7/16]`, which misses `1/4`. The observable
  is now mandatory and is a `PolynomialIntegral`, an immutable specification of the integrand by
  exact coefficients that the rule itself evaluates; the counterexample is a refused claim.
- SK-02: `F(m2) / 12` turned `m2 = 0.1` into its binary approximation and `n = True` was one
  panel. `n` goes through `ri.exact_int` (and must be >= 1), `m2` through `ri.exact` (and must
  be >= 0). F7 refusals: 10 -> 16.
- ASK-03: `neville_at_zero()` returns an immutable `Extraction` (value, status
  `UNCERTIFIED_EXTRACTION_PROXY`, assumptions, provenance), never a bare value; the check counts
  48 labelled extractions. F8 refusals: 13 -> 15.
- ASK-04: `evidence_class` is constrained by `scripts/dag_evidence_class.py` (two values, with
  witness conditions on the node's Lean receipt and computational checks). The DAG validator
  refuses an unwitnessed class and the audit generator no longer copies it on trust.
  `tests/test_dag_evidence_class.py` promotes F7 to `FORMALLY_CORRESPONDENT` and expects refusal.
- RL-05: in G1, selecting `Z` inside `Z_2` and giving it the discrete topology are two
  admissions. With the inherited 2-adic topology the dual of `Z` is `A = Z[1/2]/Z`; with the
  discrete topology it is `U(1)`. OWE-47 now defines both admissions, with separate discharges.
- `register_ftc_nodes.py --in-place` rewrites these rows' texts keeping the ids of `ids.json`
  and their positions; after #41 merged, a strip and re-append would have renumbered G1 to G4.

### Fourth review (external review of #43 at `1fd6994`), addressed

- Finding 1 (P1): `Carrier` was mutable, so `a.observable = X3` after `trapezoid(X2, 1, 2)`
  re-opened the `[1/3, 7/16]` false refinement. `Carrier` is now an immutable value object
  (slots, no `__setattr__`/`__delattr__`); its enclosure is fixed at construction; a solver-made
  carrier records its inputs (`n`, `M2`, `m2_source`) and `refine` re-derives it from them and
  refuses any difference. Past the guard (`object.__setattr__`) a retargeted carrier is still
  refused: at N >= 2 its value differs from the recorded computation; at N = 1 the x^2 and x^3
  rules agree (1/2), and what refuses it is that a declared M2 below max |f''| on the grid
  x = i/8 is false (f''(1) = 6 > 2 for x^3). F7 refusals: 16 -> 19; 9 mutations refused.
- Finding 2 (P1): `build_audit` now runs `validate_dag_data(data, root=root)` first, so a Lean
  source edited after its receipt (source or direct-import hash) refuses the audit. The
  evidence-class schema also compares the receipt's `source_sha256` and direct-import hashes
  with the files on disk. `tests/test_dag_evidence_class.py` edits a Lean source in a shadow
  root and expects both the validator and the generator to refuse.
- Finding 3 (P2): a `python_checks` entry is computational unless `CHECK_ROLES` declares another
  role (`dag_meta` for `check_primitive_difference.py`, `lean_mutation` for
  `test_ftc_lean_mutations.py`), wherever the file lives. Moving the F7 computation to `tests/`
  no longer promotes it. The classes of F1-F8 are pinned in the test.
- Finding 4 (P2): `Extraction` checks its provenance at construction: exactly
  (method, script, p, lengths, values), this module's method and script, and a value equal to
  the tableau apex recomputed from the recorded inputs. `labelled()` compares the full record
  with the call. F8 refusals: 15 -> 19.
- Certified M2: `PolynomialIntegral.m2_bound = sum_{j>=2} j (j-1) |c_j|` (from
  0 <= x^(j-2) <= 1 on [0, 1]) and `trapezoid_certified(f, n)` use it in place of a declared
  bound. It equals the declared bound on x^2, x^3, x^4, and the certified carriers enclose the
  exact integral for N = 1..64 on those and on x^3 - x^2 (256 checks). This is a finite
  certificate of the constant for polynomial integrands on [0, 1] only; OWE-50 stays OWED for
  the programme's observables, and the declared-bound path is kept.

### Fifth review (external review of #48 at `5752992`), addressed

- Finding 1 (P1): `trapezoid(X2, 4, 0, m2_source="certified")` built a carrier labelled certified
  whose enclosure `[11/32, 11/32]` misses 1/3. Certification is now checked at construction
  (`certified_m2_mismatch`), the public `trapezoid()` takes no certification label, and
  `trapezoid_certified()` is the only public path to a CERTIFIED carrier.
- Finding 2 (P1): every carrier has a computed `evidence`: CERTIFIED only from
  `trapezoid_certified`, DECLARED otherwise (all hand-made carriers). `refine` returns a
  `Refined` (enclosure, evidence, conditions) with the weaker evidence of its inputs, so the
  reviewer's hand-made constant-0 carrier gives `[1/2, 1/2]` reported DECLARED with that
  condition, never CERTIFIED. F7 refusals: 19 -> 21; 6 certified and 7 conditional refinements.
- Finding 3 (P1): for each LEAN_ANCHORED_COMPUTATIONAL_CHECK node the audit generator runs its
  computational checks on the current bytes and records COMPUTATIONAL_CHECK_EXECUTED_AND_BOUND
  with the SHA-256 of each check and of the scripts/ modules it imports (taken before and after
  the run). A failing check refuses the audit; a test checks the committed audit's hashes are
  current, so a later change to a check or helper is caught. Other `python_checks` entries are
  COMPUTATIONAL_CHECK_REGISTERED (listed, not executed by the generator).
- Finding 4 (P2): an `Extraction` must carry exactly `ASSUMPTIONS`. F8 refusals: 19 -> 20.
- Finding 5 (P2): the test shadow root falls back from symlinks to directory junctions on
  Windows and to copies for files.
- Not done: a Lean proof-carrying enclosure `(O, N, v, B, pi)` with `Verify(pi, ...)`. It is a
  separate slice.

## Legacy defects found and fixed in the ports

1. `interval_calculus.py` `ln_interval_around_one` with order 1 returns `[0, 0]` for `ln(3/2)`.
2. Same function, `-1 < u < 0`: the lower end is an upper bound. On a point the constructor
   raises; on an interval such as `[-1/2, 1/2]` it returns a false enclosure with no error.
3. `CharacterOrthogonality.lean` and `continuous_haar_limit.py` loops that never evaluate a
   character; `discrete_sum_at_level` returns the indicator `[k = 0]` by definition.
4. `continuous_haar_limit.py` and `meron_wilsonian_bridge.py` do not import as shipped.

## Source files and their coverage (for the delete decision)

Deleted on 2026-11-11 with the owner's approval (16 files: 8 sources and their custody yaml).
The source paths named in the ports' docstrings and in the node texts refer to the files as they
were at main 100541f, the last commit that has them:

| File | Carried by |
|---|---|
| `code/pontryagin_duality.py` (+ yaml) | stages 0, 1: F1, F2; stage 2: F4 + G1; stage 3: G2; stage 4 normalization: G2; stage 5 host amplitudes: F6 (HOST_VALUE). Stage 6 (experimental float host for alpha, refused by the file itself) and the prose line on R being self-dual are not carried. |
| `code/coda_2d_pontryagin.py` (+ yaml) | F1 (two factors), F6 (9/pi^2 host value) |
| `code/continuous_haar_limit.py` (+ yaml) | F3, G2, G3 |
| `code/discretization_defect.py` (+ yaml) | F7, G4. Not carried: `Discrete1DHamiltonianSolver`, whose remainder formula has no derivation in the file. |
| `code/interval_calculus.py` (+ yaml) | F6 (port with defects 1 and 2 fixed) |
| `code/wilsonian_extrapolator.py` (+ yaml) | F8, G4 |
| `lean4/CharacterOrthogonality.lean` (+ yaml) | F2 (core-only, premise made explicit) |
| `lean4/finite_presentation.lean` (+ yaml) | F5 |

Kept (6 files):

| File | Why |
|---|---|
| `lean4/circle_haar.lean` (+ yaml) | The only machine-checked statement of the Haar integral (Mathlib). G2 points to it until G2 is discharged. |
| `code/meron_source_response.py`, `code/meron_wilsonian_bridge.py` (+ yaml) | Not carried: they need a Meron model module that is not in the folder. They belong with the WDP Meron material. |

## Re-running after another merge

1. Check out main's `dag/derivation_dag.json` and `scripts/wdp_adversarial_critiques.py` (or
   merge main), then
   `python3 research/integration/finite_to_continuum_2026-11-11/register_ftc_nodes.py --reserve <ids held by open PRs>`.
   The script removes its own earlier rows and block first, so it is safe to re-run.
2. Regenerate: `python3 -W ignore scripts/generate_tripartite_correspondence_audit.py`, then
   `python3 -W ignore scripts/generate_test_gap_catalog.py`; restore CRLF on the files that
   have it on main.
3. If #41 merged first, its receipts carry an `import_closure` field that the validator requires:
   run `python3 research/integration/computation_2026-11-11/add_import_closure.py` (or rebuild the
   six `docs/ftc_*_verification.json` receipts with the new checker). Avoid OWE-62 and OWE-63 too.
4. Update the count literals in the six DAG test files and the module count in
   `.github/workflows/verify-genesis.yml`, then run local CI.
