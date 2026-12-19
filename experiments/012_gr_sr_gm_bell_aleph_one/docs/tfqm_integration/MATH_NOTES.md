# Paper012 Child B — Math Notes (finite QM kernel)

Scope: finite, exact (`Int`/`Rat` in Lean core v4.33.0; `Fraction` in
Python). No GitHub fetch. Local context only: `~/workspace/observer-qm/`
(terms ledger Q-14/Q-19/Q-28/Q-29/Q-30 align with §1–2 below).
`AuthorityEffect: None`. Nothing here derives QM; every theorem states
what a supplied structure does and does not force.

Scaling convention: concrete Lean values are Int-scaled (amplitudes
(3,4) at scale 5 = (3/5,4/5); table [[1,0],[0,1]] at scale 2 =
[[1/2,0],[0,1/2]]; signed weights ×16; PR table ×4). Concrete `Rat`
arithmetic does not kernel-reduce in core Lean (gcd is well-founded),
and `native_decide` would import `Lean.ofReduceBool`, so `Rat` is used
only abstractly. This is a representation choice, fenced, not hidden.

Axiom receipts (`#print axioms`, in `receipt_lean_python.txt`): no
`sorryAx`, no user axioms, no `sorry`/`axiom`/`admit` declarations.
Several theorems depend on no axioms at all (`chsh_det_bound`,
`signed_pr_receipts`, `collision_blocks_decoder`, …); `omega`-proved
ones depend on `propext, Quot.sound`; the two abstract `Rat`
normalization theorems also on `Classical.choice` (via core `Rat`
inverse). That dependence is disclosed, not laundered.

## Theorem → claim status

Status key: **PROVED_FINITE** = kernel-checked as stated, on the stated
domain. **REPRESENTATION** = shows a reading exists / is not unique;
derives nothing. **FENCE** = countermodel bounding a claim.
**NOT_CLAIMED** = explicitly outside this module.

### 1. Weights, l1 vs l2/Born, phase loss

| Theorem | Claim | Status | holds_on / boundary / does-not-establish |
|---|---|---|---|
| `weights_normalize` | parts summing to nonzero total normalize to 1 | PROVED_FINITE | abstract `Rat`; bookkeeping only, selects no weight law |
| `born_normalizes` | Born weights `a²/(a²+b²)` sum to 1 | REPRESENTATION | assumes squaring already supplied; does **not** derive Born rule |
| `l1_homogeneous`, `l2sq_not_degree1`, `l1_vs_l2_concrete` | l1 degree-1 homogeneous + disjointly additive; squared-l2 additive but scaling fails (100≠50 on 2·(3,4)); unsquared l2 additivity fails (50≠100 squared) | PROVED_FINITE | replica extensivity selects l1 over l2 forms; does not select Born (quadratic) reading — different demand |
| `representation_not_derivation` | (9,16)/25 is both Born weights of (3,4)/5 and plain l1 weights; l1-reading of same amplitudes is (3,4)/7 ≠ (9,16)/25 | REPRESENTATION / FENCE | weights alone do not select exponent; exponent is supplied structure (cf. ledger Q-14: square roots of weights are purchased) |
| `normalization_loses_scale` | (3,4) and (6,8): same normalized Born weights, norms 25≠100 | PROVED_FINITE | normalization is many-to-one |
| `phase_loss_sign`, `born_not_injective` | (3,4) vs (3,−4): identical Born weights, interference 49 vs 1 | PROVED_FINITE | Born map not injective; interference is not a function of Born weights |
| `phase_loss_conjugate`, `conj_norm_invariant` | (3,4) vs conjugate (3,−4): same norm² 25, vs reference (0,1) interference norms 34 vs 18 | PROVED_FINITE | phase visible only relative to a reference (ledger Q-19) |
| weight 1/2 has no rational amplitude | — | NOT_CLAIMED in Lean; Python B01 bounded search denom ≤500 finds none | bounded search is not a proof; irrationality of √2 not formalized here |

### 2. Bell/CHSH

| Theorem | Claim | Status | fence |
|---|---|---|---|
| `chsh_det_bound` | ±1 assignment ⇒ \|CHSH\|≤2 | PROVED_FINITE, axiom-free | 16-case exhaustion |
| `chsh_bound_tight` | ±2 both attained | PROVED_FINITE | bound not vacuous; Python census 8×(+2), 8×(−2) |
| `mixture_bound` | nonnegative Int weights, values ≤2 ⇒ weighted sum ≤2·total | PROVED_FINITE | list induction; linearity of expectation is the supplied form |
| `no_nonneg_global_pr` | no finite nonnegative mixture of deterministic local assignments reaches CHSH 4 (≤2N<4N) | PROVED_FINITE | **model class excluded, precisely:** finite nonnegative mixtures of deterministic local assignments = nonnegative global tables over the 16 assignments. Stochastic/continuous local models are excluded only insofar as a separate reduction to this form is supplied — that reduction is NOT_CLAIMED here |
| `pr_chsh`, `pr_marginals`, `pr_vs_uniform_correlators` | PR table: marginals all 1/2 (no-signalling, marginal-compatible), correlators (1,1,1,−1), CHSH=4; uniform table same marginals, CHSH=0 | PROVED_FINITE | obstruction is global nonnegativity, not marginal inconsistency |
| `signedW_values`, `signed_pr_receipts` | signed μ=(1+CHSH_det)/16 ∈ {3/16,−1/16} represents PR exactly: total mass 1, all 4 correlators, 8 negative entries, negative mass N=1/2 | PROVED_FINITE, axiom-free | signed representation exists (ledger Q-30); marginal compatibility holds in signed category. Python B02 also verifies signed marginals = PR entries entrywise |

### 3. Composition

| Theorem | Claim | Status | fence |
|---|---|---|---|
| `outer_product_det_zero`, `proportional_rows_det_zero` | outer product / proportional rows ⇒ det=0 | PROVED_FINITE | 2×2 only; rank statement in det form |
| `nonfactorizable` | [[1,0],[0,1]] det=1, not an outer product (scale 2: [[1/2,0],[0,1/2]], det=1/4 in Python) | PROVED_FINITE | not product of marginals either (Python B03); composition reaches tables product form cannot |
| `factorizable_witness` | [[1,2],[2,4]]=(1,2)⊗(1,2), det=0 | PROVED_FINITE | det criterion not vacuous; converse (det=0⇒factorizable) NOT_CLAIMED in Lean (needs case split on zero entries); Python constructs one instance only |
| `orthogonal_necessity` | norm preservation on e1,e2,e1+e2 (common scale N) ⇒ columns orthogonal (polarization) | PROVED_FINITE | 2D, linear maps, squared norm; 3 test vectors suffice |
| `orthogonal_sufficiency` | orthonormal columns ⇒ norm preserved for all vectors | PROVED_FINITE | necessity+sufficency: orthogonality is **forced** under all-vectors preservation, not convenience |
| `orthogonal_witness` | scaled 3-4-5 rotation columns (3,4),(−4,3) orthogonal at scale 25 | PROVED_FINITE | nontrivial example exists over ℚ |
| `one_basis_weights_not_orthogonal` | diag(1,2) preserves first Born weight ∀ inputs, not norm, not orthogonal | FENCE | single-basis weight preservation does **not** force orthogonality/unitarity |
| `sign_flip_preserves_weights_not_interference` | diag(1,−1) preserves both basis weights ∀ inputs, changes interference 4 vs 0 | FENCE | even full single-basis weight preservation does not determine dynamics; phase structure is extra supplied data. Unitary necessity needs all-bases/all-vectors demand — that demand is a Term, not a theorem of weights alone |

### 4. Unification: ker p ⊄ ker d

| Theorem | Claim | Status |
|---|---|---|
| `collision_blocks_decoder` | p x = p y, d x ≠ d y ⇒ no decoder f with d = f∘p. Postprocessing cannot separate a collision | PROVED_FINITE, axiom-free, fully general types |
| `decoder_implies_ker` | decoder exists ⇒ ker p ⊆ ker d | PROVED_FINITE. Converse (ker inclusion ⇒ decoder) NOT_CLAIMED: needs choice/indefinite description, excluded by axiom-free discipline |
| `postprocessing_cannot_separate` | any g∘p still collides while d separates | PROVED_FINITE |
| `decoder_exists_witness` | p=d=id has a decoder | vacuity control |
| `interference_collision` | p=Born pair, d=interference; separating invariant cross term 2ab: 24 vs −24 (scale 25: 24/25 vs −24/25) | PROVED_FINITE instance |
| `bell_collision` | p=single-party marginals, d=CHSH; invariant CHSH 4 vs 0, equivalently negative mass N=1/2 vs 0 | PROVED_FINITE instance |
| `schur_collision` | p=diagonal of [[2,t],[t,2]], d=det (Schur complement det/2); t=0 vs 1, det 4 vs 3 | PROVED_FINITE instance |
| `obstructions_not_identical` | same ker form, different invariants and realizability: interference both sides legitimate amplitudes, nonnegative Born weights; Schur both sides det>0, diag>0 (PSD side); Bell PR side has **no** nonnegative global realization at all | PROVED_FINITE bundle. Key distinction: ker collision = non-recoverability (two realizable sides, report too coarse); Bell = nonexistence in the nonnegative category. Identifying them erases exactly the Bell content. Common form is a shared *shape* (ker p ⊄ ker d), not a shared invariant or mechanism |

## Adversarial / vacuity audit

- Every bound is attained or witnessed: CHSH ±2 attained (8+8 census);
  PR CHSH 4 > 2 so the excluded class is nonempty-excluded, not empty;
  det≠0 and det=0 tables both exhibited; orthogonal and
  non-orthogonal weight-preserving maps both exhibited; decoder exists
  (id) and is blocked (3 collisions) — neither direction vacuous.
- Negative controls in Python: |CHSH|≤1 is false on the same census;
  mixture grid (weights in quarters over 4 assignments) worst case ≤2
  checked against the bound, not assumed; 2401 outer products on a
  7-point rational grid all det=0 while det≠0 tables exist in the grid.
- Hypothesis satisfiability: `orthogonal_necessity` hypotheses are met
  by `orthogonal_witness` (scaled); `mixture_bound` hypotheses met by
  any single deterministic assignment; `born_normalizes` denominator
  nonzero met by (3,4). No theorem has contradictory hypotheses.
- What would falsify the framing: a nonnegative global table with
  CHSH>2 (refutes §2 — exhaustive over the model class, so no);
  a decoder separating any stated collision (refutes §4 — impossible
  by `collision_blocks_decoder`); a single-basis-weight-preserving
  non-orthogonal map being impossible (refuted by diag(1,2) already).
- Known gaps, named: √2 irrationality / rational-amplitude
  nonrepresentability of weight 1/2 not in Lean (bounded Python only);
  det=0⇒factorizable converse not in Lean; stochastic-local ⇒ mixture
  reduction not formalized; complex unitary (vs real orthogonal)
  necessity stated only via conjugate phase-loss instance, not a
  general ℚ(i) polarization theorem; no Gleason, no continuum, no
  measurement selection — all NOT_CLAIMED.

## Receipts

- `check.sh` — Lean v4.33.0 compile + `#print axioms` + Python normal/`-O`.
- `receipt_lean_python.txt` — full output, exit 0, ~3.3s.
- `receipt_python.json` / `receipt_python_O.json` — identical (checker
  uses explicit raises, no `assert`).
- Python B01–B04: exact `Fraction`, exhaustive finite grids as stated;
  bounded searches labelled bounded.
