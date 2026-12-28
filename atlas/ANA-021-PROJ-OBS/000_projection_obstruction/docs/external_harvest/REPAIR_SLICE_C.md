# PR #1512 repair, Slice C — ownership, build registration, axiom audit

AuthorityEffect: None. Base for receipt data: `f1a65822` (supplied by
coordinator; not re-fetched in this slice — every repo-state claim below
that depends on the base tree is labelled SUPPLIED or FENCED).
Staged base audited: `~/workspace/po_external_harvest/stage` (26 files).
Nothing pushed. No manuscript, ledger, or Zenodo deposit overwritten;
all integration material is snippet/addendum form.

## 1. Axiom audit — all new Lean theorems (recomputed)

Method: for each of the 5 staged Lean modules, stripped existing
`#print axioms` lines, appended `#print axioms <fully-qualified name>`
for **every** `theorem`/`lemma` declaration (141 total), compiled with
`~/.elan/toolchains/leanprover--lean4---v4.33.0/bin/lean`
(Lean 4.33.0, commit `d8b18978322de05a8f3dba51ef03cf5461676c17`).
All 5 exit 0, empty stderr. Full per-theorem table:
`AXIOM_AUDIT.tsv` (141 rows, this directory).

| module | theorems | axiom-free | axioms used (subset) |
|---|---:|---:|---|
| `lean4/LinearProjectionCore.lean` (ANA-008) | 42 | 38 | propext, Quot.sound |
| `lean4/SignedGraphGauge.lean` (004 sign) | 17 | 4 | propext, Quot.sound |
| `lean4/MajoranaPfaffianProjectionCore.lean` (005) | 47 | 12 | propext, Classical.choice, Quot.sound |
| `docs/external_harvest/locality_finite_qm/LocalDescentBorn.lean` | 17 | 5 | propext, Classical.choice, Quot.sound |
| `docs/external_harvest/unification_separation/DescentSeparation.lean` | 18 | 11 | propext, Classical.choice, Quot.sound |
| **total** | **141** | **70** | propext-only 20; propext+Quot 15; Quot-only 1; all three 35 |

(Counts recomputed from `AXIOM_AUDIT.tsv`, which is authoritative.)

No `sorryAx`, no declared `axiom`, no `sorry`/`admit` in code (the only
grep hits are in header comments). No imports in any module (Init/core
only, no Mathlib, no Std). Joint co-import control: concatenation of all
5 modules (minus `#print axioms`) compiles exit 0 on 4.33.0 — no
declaration-name collisions **among the staged five**. This does not
establish collision-freedom against the base tree at `f1a65822`
(FENCED: base not re-fetched; see §2 risks, esp. top-level names).

Corrections to staged receipt counts (see `ledger_corrections.md`):
Majorana module has **47** theorems, not 48; DescentSeparation has
**18** (receipt gave no count); total new theorems **141**, not the
receipt's implied ~140.

Python checkers re-run in this slice, all exit 0, exact arithmetic:
`linear_projection_core.py` 679, `fermion_sign_checks.py` 1873,
`majorana_pfaffian_projection_check.py` 841, locality `checks.py` 17,
separation `models.py` all asserts. Counts match receipt §8 as of the
pre-repair base; merged Slice A+B final counts supersede them in
receipt §8 (710 / 1873 / 885 / 24 / 76).

## 2. Ownership / duplicate risks

Verdicts: KEEP = genuinely new residue, staged home is right;
CITE = existing canonical owner exists, staged text must cite it and
not restate as new; FIXTURE = kernel-checked arithmetic/finite fixture,
evidence class must not be upgraded; RELOCATE = wrong home for
registration. Relationship and verification status kept separate.

### ANA-008 (Projection Obstruction, PO-000)
- `LinearProjectionCore` block algebra (`ProjStarRing.*`: `star_phq`,
  `commutator_eq`, `phq_zero_iff_qhp_zero`, `commute_iff_phq_zero`,
  `block_decomp`, `ph_sq_p`, `phqhp_star_form`) — **KEEP**. No staged
  evidence of an existing owner; existing `lean4/ProjectionBounds.lean`
  (Mathlib, head read in Slice A) and `LocalityBridge.lean` (per ledger
  EP-LOC, SUPPLIED) are different concerns. Residual risk: full
  declaration diff against ANA-008 `lean4/` at `f1a65822` still owed.
- Descent section of the same file — **CITE + downgrade** (see ANA-051):
  `Descent.descends_iff` is the section-form (surjective `q` with
  explicit section `s`) of ANA-051's canonical
  `fiberConstant_iff_factors`; `descends_unique` ↔ `decoder_unique`;
  `joint_descends_iff` ↔ `joint_kernel`/`fiberConstant_joint_*`.
  Not identical statements (section data vs `Image R`; codomain `Y`
  vs `Image R`), so not a byte duplicate, but it is the same theorem
  in a second home. Landing state must cite ANA-051 as owner and
  present LPC descent as the structured residue (linear/algebra/
  graded/partial/dynamics), or delete the set-level trio. No shim.
- `linear_descends` / `algebra_descends` / `graded_descends` prove
  **sufficiency only** (kernel condition + section ⇒ descended map),
  not the iff the ledger addendum LPC-6 claims. Necessity is not
  stated in Lean. Ledger corrected in `ledger_corrections.md`.
  `operator_descends_iff`, `partial_descends_iff`,
  `dynamics_descends_iff`, `descends_iff`, `joint_descends_iff` are
  genuine iffs (all under explicit-section hypothesis).
- `Mat2.sharp_example` — **FIXTURE**: block entries of the sharpness
  example only; sharpness of constant 1/2 is written + exact-checker,
  not Lean. Ledger LPC-3 already grades this correctly.

### Finite QM (010 theory of finite QM / 011 sheaf-Born crosswalk)
- `LocalDescentBorn.lean` sits under ANA-008 `docs/external_harvest/`
  but its claims belong to 010/011/006_mub — **RELOCATE before
  registration** (proposal §3); do not register from `docs/`.
- Duplicate risk **HIGH / FENCED**: 010 `lean4/` declaration diff still
  owed (1000-entry listing cap in harvest; receipt §7 already fences
  this). 011 `SheafBornCausalCore.lean` exists in base (SUPPLIED via
  harvest raw listing); statement-level diff against `born_*`,
  `bell_/mix_reduction_*`, `triangle_no_global`,
  `sign_cocycle_no_trivialisation` is owed before any 010/011 snippet
  is inserted. Snippets file already says "insert only after
  duplicate-owner diff" — keep that gate.
- Evidence downgrades (**FIXTURE**): `born_tv_counterexample` is the
  disconnected arithmetic identity `49/50 − 1/50 = 24/25 ∧ 0 = 0`;
  the TV/Lipschitz conclusion is written + Python, Lean proves only
  the `normSq` entries (`born_proportions_collide`,
  `born_mixed_separate`). `dephasing_kills_joint_witness` proves two
  entry values, not a channel map. `mub_d2_cross_overlap` proves two
  norms, not unbiasedness; `hadamard4_rows_orthogonal` is one inner
  product. `sign_cocycle_no_trivialisation` is one degenerate sign
  pattern, subsumed by `SignedGraphGauge` (004) and SliceE triangle
  fixtures — three homes for the triangle obstruction; canonical
  general owner should be 004 `SignedGraphGauge`, the other two
  labelled fixtures citing it.

### Sign (004 sign problem fermions)
- `SignedGraphGauge` — **KEEP as general owner** beside existing
  `FiniteSignCore` / `NormalFormLaws` (SUPPLIED names from harvest;
  bodies not re-read in this slice — statement diff owed).
  Ledger snippet's relationship column ("generalizes triangle
  instance in FiniteSignCore") is the right shape; verification:
  Lean proves the **complete-graph triangle criterion**
  (`gaugeable_iff_triangle`, `stoquastic_gaugeable_iff_triangle`,
  `phase_gaugeable_iff_triangle`) and closed-walk holonomy
  invariance for arbitrary walks. The sparse-graph cycle criterion
  in the ledger statement column is prose + exhaustive Python only —
  corrected row in `ledger_corrections.md`.
- Namespace `SignedGraphGauge` already correct for registration.

### Majorana (005)
- `MajoranaPfaffianProjectionCore` (47 theorems) — **KEEP residue**,
  with the staged ledger snippet's own fence: abstract CAR/parity and
  JW covariance remain owned by `MajoranaCliffordParity.lean` and
  `FermionicCovarianceCore.lean` (SUPPLIED; 36/38 bodies unfetched in
  harvest — declaration diff **owed**, receipt §7). Overlap surface to
  diff first: `gamma1/2_self_adjoint`, `gamma_anticomm`,
  `parity_*`, `covGamma_*` (2×2 covariance admissibility is stated
  as owned by `FermionicCovarianceCore` in MAJ-PF-05).
- SliceE `parity_flips_gamma` / `gamma_sq` / `gamma_trace_zero`
  duplicate this module's parity facts as Int fixtures — **FIXTURE,
  cite 005**, do not register as a second parity owner.
- General-`n` Pfaffian congruence: Lean 2×2/4×4 universal over `Int`
  only; `n ≤ 6` Python; general `n` imported Term. MAJ-PF-02 grades
  this correctly; keep.

### ANA-051 (PFP / symbol game)
- Canonical owner of set-level descent: `ProjectionFidelity.lean`
  (`fiberConstant_iff_factors`, `decoder_unique`, `joint_kernel`,
  `obstruction_excludes_decoder`; read directly in local mirror
  `ana051_repair/work_b/kernel/`). LPC `Descent.*` and SliceE
  `label_factors`/`step_separates` must cite it. `label_factors`
  proves only `q3 0 = q3 1` — **FIXTURE**, not a factorization theorem.
- No staged file should be registered into ANA-051; interface is
  citation only. (ANA-051 reconstruction state per memory: PR #1508
  unmerged, 6,907 unported — do not entangle this PR with it.)

### ANA-666 (One and Aleph)
- Owner of stable quotient / kernel: `One.Kernel` + `FutureKernel`
  (`Stable`, `Mergeable`, greatest stable equivalence; header read
  via harvest inventory). LPC.6 joint-report text cites
  `joint_eq_iff`/`joint_least` — those names are Aleph
  `0.0.0.0.4.Refinement.lean` per ANA-666 paper pointer (SUPPLIED);
  LPC must not restate them as ANA-666 theorems without the
  elaboration ANA-666's own paper fences. SliceE dynamics fixture
  (`q3`/`step3`) is a separation fixture citing FutureKernel, not a
  second `Stable` owner — keep labelled as such.
- Rewrite fixtures `nonconfluent`/`nonterminating` sit beside
  ANA-666 `NormalFormCountermodels`/`RepairBoundaries` — **FIXTURE**;
  diff owed if ever promoted.

### Aleph
- No staged module imports or restates Aleph declarations; Aleph
  independence (no Mathlib, direct or transitive) is preserved by
  construction (zero imports). Risks are citation-level only:
  LPC.6 "Aleph IR joint law" and separation REPORT mechanism 4 must
  keep proposed-relationship vs verification separate, and must not
  claim `joint_least` minimality for LPC's `joint_descends_iff`
  (which proves descent-through-joint, not leastness). Corrected
  wording in `ledger_corrections.md`.
- External `fm/lean/External` packages: nothing copied (receipt §2
  stands); FermionicLean etc. remain bridge-external, Mathlib-side.
  No registration proposal touches them.

### Cross-cutting name-collision risks (registration blockers)
- `LocalDescentBorn.lean`: **no namespace** — top-level `sgn`,
  `normSq`, `ptraceB`, `bellDensity`, `triangle_no_global`, … will
  collide or pollute any aggregate. Wrap in `namespace
  LocalDescentBorn` before registration.
- `LinearProjectionCore.lean`: top-level `ProjStarRing`, `Descent`,
  `QModule`, `LinMap`, `QAlgebra`, `AlgMap`, `Mat2`,
  `algebra_descends`. `Mat2`/`LinMap`/`Descent` are generic names
  with high base-tree collision probability. Wrap in
  `namespace LinearProjectionCore` (or rename) before registration.
- `DescentSeparation.lean`: namespace `SliceE` is a slice label, not
  a durable owner name; `SliceE.Mat2`/`SliceE.gamma`/`SliceE.Sym`
  rename to `DescentSeparation.*` if registered at all (proposal:
  register only as fixture module, §3).
- `SignedGraphGauge`, `MajoranaPfaffianProjectionCore`: namespaces
  already durable; nested `Mat2`/`Mat4I`/`GQ` are qualified. KEEP.

## 3. Build-target registration proposals (not executed)

Base-tree lakefile/census state at `f1a65822` is SUPPLIED, not
re-fetched; each proposal is conditional on confirming the target
shape at the landing head. No proposal adds Mathlib imports; all five
modules are Init-only and must stay out of any Mathlib aggregate's
dependency closure claim (they may be *listed* beside Mathlib modules
only if the target already mixes, as ANA-008 `lean4/` reportedly does).

1. **ANA-008** `lean4/LinearProjectionCore.lean`: after namespace
   wrap, register in the existing ANA-008 lean4 target/census
   (`projection_axiom_census.json`, `MANIFEST.sha256`, `SHA256SUMS`
   regeneration owed — Slice A integration note). Add 42-theorem
   axiom rows from `AXIOM_AUDIT.tsv`. Do not regenerate manuscript
   PDF/TeX or deposit hashes in this PR.
2. **004** `lean4/SignedGraphGauge.lean`: register beside
   `FiniteSignCore`/`NormalFormLaws` in 004's existing lean4 target
   (shape FENCED); 17 axiom rows. Sparse-graph mechanization remains
   an open obligation, not a registration blocker.
3. **005** `lean4/MajoranaPfaffianProjectionCore.lean`: register
   beside `MajoranaCliffordParity`/`FermionicCovarianceCore` **only
   after** the owed declaration diff (36/38 bodies); 47 axiom rows.
4. **LocalDescentBorn**: relocate from `docs/external_harvest/` to
   its claim home (010 `lean4/` proposed; 011 if diff shows
   `SheafBornCausalCore` adjacency wins), namespace-wrap, then
   register; 17 axiom rows. Until relocated+diffed: **do not
   register**, snippets stay gated.
5. **DescentSeparation**: fixture module; either register under
   ANA-008 `lean4/` as `DescentSeparation` (renamed namespace) with
   header citing ANA-051/ANA-666/004/005 owners, or keep unregistered
   beside REPORT.md. Recommendation: register renamed — fixtures
   that compile in CI cannot rot — but only with the owner citations
   in the header (already present) and FIXTURE grading in ledger.
6. Python checkers: no build target; keep as exact checkers with
   counts in receipt. `code/tests/` unittest package init still not
   added (direct-file run only) — owed if CI discovery is wanted.

## 4. Receipt data (base `f1a65822`)

- Base supplied by coordinator: `f1a65822`. Harvest inventory ref was
  `e47dfa4f` (external packages); staged receipt does not name a base
  commit — **correction owed**: receipt should record base
  `f1a65822` and that external inventory was at `e47dfa4f`.
- Receipt §7 corrections: Majorana 47 theorems (not 48);
  DescentSeparation 18 theorems; total 141; axiom-free 70/141;
  remainder subset of {propext, Quot.sound, Classical.choice};
  no sorryAx. "Several axiom-free" → 70.
- Receipt §3 item 1 "Lean, axiom-free" for LPC invariance/Gram:
  verified (`phqhp_star_form`, `commute_iff_phq_zero` axiom-free).
  Analytic D(t) bounds remain written-only — receipt already fences.
- Receipt §9 fences stand and are extended by §2/§5 here:
  duplicate-owner diffs owed for ANA-008 lean4, 010 lean4, 011
  SheafBornCausalCore, 004 FiniteSignCore/NormalFormLaws bodies,
  005 (36/38), ANA-666 NormalFormCountermodels adjacency.

## 5. Open obligations

1. Declaration-level duplicate diffs at `f1a65822`: ANA-008 `lean4/`,
   010 `lean4/` (listing-cap fence), 011 `SheafBornCausalCore`,
   004 `FiniteSignCore`/`NormalFormLaws`, 005
   `MajoranaCliffordParity`/`FermionicCovarianceCore`.
2. Namespace wraps (LocalDescentBorn, LinearProjectionCore) and
   SliceE rename before any aggregate registration; re-run axiom
   audit after rename (names change, axioms should not).
3. Lakefile/census/manifest registration per §3 at landing head;
   confirm target shapes there (SUPPLIED here).
4. Analytic D(t)/repeated-projection bounds: written proof only;
   Mathlib mechanization owed if claimed as Lean anywhere.
5. Sparse-graph gauge criterion and U(1) phase criterion: prose/
   Python only; Lean is complete-graph triangle + Int phases.
6. General-n Pfaffian congruence Lean proof owed (2×2/4×4 done).
7. Haag-duality finite net (D-13) OPEN, not constructed.
8. Manuscript/ledger integration of snippets (this slice supplies
   ANA-008 Gram/sharp/repeated snippet + corrected ledger rows);
   insertion, renumbering, Zenodo/version bump are Jeremy's.
9. External packages: compilation/census/sorry-scan unverified;
   bridge modules (Mathlib side) not started.
10. Merge decision: Jeremy's. This slice pushed nothing.
