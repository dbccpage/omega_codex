# APS Distillation

**AuthorityEffect:** None.

Distilled from the 25-file `anomalon_pedagogy/aps/` working library (`432,600` bytes). Obsolete website scaffolding (`site/`), restoration/media manifests (`review/*.json`), handoff prompts, social-media copy, and unrelated dating notes are discarded. Upstream Lean declarations (`FiniteQFTAndGravity.lean`, `InterferenceNonDescent`, `ReportFiberDescent`, `RationalSector`) already live in `fm/lean/Aleph/` and `dag/derivations/tfqm/`. The nine finite mathematical checks (`S1`–`S9`) from `check_examples.py` were migrated to [aps_finite_checks.py](../../../../../../atlas/papers/000_anomalon_cosmos/ANA-006-COGOPS/009_situated_inquiry_coupling_feedback_and_retained_distinctions/code/aps_finite_checks.py).

## 1. Exact Mathematical Fixtures & Witnesses (`S0`–`S9`)

All finite checks are arithmetic/numerical verifications only; they do not derive quantum mechanics from a triangle or replay upstream Lean kernels.

```text
Fixture S0-S1 (L1 triangle residual & repair cost):
  Carrier: vertices {0,1,2}, oriented edges (01,12,02), df = (f1-f0, f2-f1, f2-f0).
  Data: delta = (1, 1, 0), residual r = delta - df.
  Identity: r01 + r12 - r02 = 2  =>  sum |r_e| >= |r01 + r12 - r02| = 2.
  Attaining integral witnesses: f = (0,1,2) -> r = (0,0,-2); f = (0,1,0) -> r = (0,2,0).

Fixture S2 (Score normalization bridge):
  w_i = s_i / sum_j s_j for nonnegative s with sum_j s_j > 0.
  s = (3,1) and s = (6,2) both yield (3/4, 1/4); [0,0] and [-1,2] are rejected.
  L1-to-score and Born-exponent-2 steps are separate supplied assumptions:
  for z = (1,2), |z|/sum|z| = (1/3, 2/3) vs |z|^2/sum|z|^2 = (1/5, 4/5).

Fixture S3-S4 (Equal path weights, distinct Hadamard readouts):
  H = (1/sqrt(2)) * [[1, 1], [1, -1]].
  c_+ = (1, 1)/sqrt(2), c_- = (1, -1)/sqrt(2) both report (1/2, 1/2) in path basis,
  yet H c_+ = (1, 0) (P_A = 1) and H c_- = (0, 1) (P_A = 0).
  General pure state (sqrt(w1), exp(i*theta)*sqrt(w2)): P_A = 1/2 + sqrt(w1*w2)*cos(theta).

Fixture S5 (Unequal-prior visibility vs distinguishability):
  Joint state Psi = sqrt(w)|0>|E0> + sqrt(1-w)|1>|E1>, gamma = <E0|E1>.
  V = 2*sqrt(w*(1-w))*|gamma|, D = sqrt(1 - 4*w*(1-w)*|gamma|^2), V^2 + D^2 = 1.
  Example w = 9/10, gamma = 1: extrema (4/5, 1/5), V = 3/5, D = 4/5, guessing (1+D)/2 = 9/10.
  Shortcut V = |gamma| holds only for balanced weights (w = 1/2).

Fixture S6 (Exact rational quantum channel, 4x4 unitary dilation, coherence decay):
  Kraus operators: K0 = diag(1, 3/5), K1 = diag(0, 4/5), K0^T K0 + K1^T K1 = I_2.
  Unitary dilation on C^2 (x) C^2 (env initialized in |0>):
    U = I_2 (+) [[3/5, -4/5], [4/5, 3/5]]  (U^T U = I_4).
  Initial rho_0 = [[1/2, 1/2], [1/2, 1/2]]:
    rho_{01} sequence = [1/2, 3/10, 9/50, 27/250]
    P_A = sum(rho)/2  = [1, 4/5, 17/25, 76/125].
  Eraser distinction: sorting by +/- record yields (1 +/- cos(theta))/2 subsets summing to 1/2;
  coherent reversal applies U^T before measurement; deleting a classical log is not U^T.

Fixture S7-S9 (Relative states, irrationality boundary, Bell basis):
  Relative state: (c_i/|c_i|)|E_i> retains phase factor unless a phase convention is fixed.
  Naive branch counting obstruction: roots (5 +/- sqrt(5))/10 of 5x^2 - 5x + 1 = 0 sum to 1;
  rational-root candidates {+-1, +-1/5} all fail (non-zero evaluation).
  Bell identity: (|+>|+> + |->|->)/sqrt(2) = (|00> + |11>)/sqrt(2).
```

## 2. Substantive Mathematical Corrections & Counterexamples (`review/lesson_001.md`)

Retained corrections from the 84-section Lesson `001` audit (omitting routine arithmetic/formatting fixes):

- **Coboundary vs conservation (`001.09`, `001.12`):** Signed loop closure `(df)01 + (df)12 - (df)02 = 0` is an exact-difference identity, not a general conservation law or metric triangle inequality; closed loops can have nonzero circulation (`S1`).
- **Maxwell count & Laman rigidity (`001.18`–`001.21`, `001.47`–`001.52`, `001.57`):** Raw `2n - e - 3 = 0` is neither necessary for all rigidity nor sufficient for minimal rigidity. Explicit simple planar `2n - e - 3 = 0` counterexample (`001.51`): $K_4$ on $\{A,B,C,D\}$ plus triangle $\{A,E,F\}$ (`n = 6, e = 9`) has a hinge flex around $A$ because its $K_4$ subgraph violates Laman's $e' \le 2n' - 3$ (`6 <= 5`). Also, 2D rigid graphs need not contain triangles (`K_{3,3}`), and `d`-dimensional coordinate count is `d`, not `2d`.
- **Triangle feasibility & gap-vs-area (`001.25`–`001.28`):** Feasibility requires all strict triangle inequalities `|a - b| < c < a + b`; `(2, 7, 3)` satisfies `c < a + b` yet is infeasible. Upper gap `a + b - c` is not monotone in area: `(5, 5, 0.1)` and `(5, 5, 9.9)` both approach zero area.
- **Plane & Bloch geometry (`001.41`–`001.44`, `001.69`–`001.75`, `001.81`–`001.83`):** Turning-number and Gauss-Bonnet excess require simple oriented geodesic boundaries and disk topology; Regge hinges have codimension `2` (vertices in 2D, edges in 3D, triangles in 4D), not 2D triangles in every dimension; Bloch surface holds pure rays modulo global phase (mixed `50:50` state is the ball center); geometric phase along a cyclic ray path is signed `-Omega/2 mod 2*pi` plus dynamical phase, not bare spherical area.
- **Computational check vs proof (`001.02`, `001.33`, `001.62`):** Finite numerical checks (`3-4-5`, witness grids) verify instances; they do not establish general theorems.

## 3. Source Fidelity, Provenance & Epistemic Boundaries

- **Separated evidence tiers:** Distinguish *computed* (local finite arithmetic), *replayed* (executed test suite), *source-reported formal* (upstream declaration cited, not replayed here), *supplied* (assumed input/model), and *open* (unfulfilled obligation).
- **Bridge discipline:** An unversioned narrative or arithmetic demo does not derive a physical law; `assuming` cannot be rewritten as `therefore`; an approval flag records an editorial decision, not a mathematical proof (`content_contract.md`, `review/report.md`).
- **Scope comparison:**
  - *Projection Obstruction / DDC:* `S1` is a 3-edge specialization of cochain exactness (`d^1 d^0` obstruction) and `L^1` repair; `S3` is an instance of `ReportFiberDescent` (`ker C` non-constancy).
  - *Finite QM:* `S4`–`S8` mirror `FiniteQFTAndGravity.lean`, `InterferenceNonDescent`, and `RationalSector` without adding new theorems.
  - *PFP / CODA:* `S10` and `content_contract.md` enforce fail-closed validation (separating evaluation, mandate, and source approval) and explicit competitor obligations.

## 4. Pedagogical Principles (Finite-Example Design)

From `strategy.md` and `content_contract.md`, retaining only transferable design rules:

1. **Concrete prediction before formalism:** Open with a minimal, recognizable contrast (`S1`: three height differences; `S3`: identical `50:50` path report with opposite Hadamard outputs) so the reader predicts before seeing the resolution.
2. **One control, one question:** Every interactive control must name its varied input, fixed assumptions, and updated output; prefer discrete author-checked presets over continuous sliders that imply unsupported precision.
3. **Inline qualifications:** Keep essential scope limits beside the claim, not hidden in footnotes; separate metaphor (`clock hands`) from formal machinery (`amplitudes`).
4. **Optional participation & zero dark patterns:** Provide a direct reading path without gating answers behind clicks, manufactured scarcity, or engagement funnels.
