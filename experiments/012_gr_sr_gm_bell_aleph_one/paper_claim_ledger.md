# Paper Claim Ledger — `012_gr_sr_gm_bell_aleph_one`

**AuthorityEffect:** None.
**Primary source:** [paper.md](paper.md)
**Rust verifier crate:** [code/src/lib.rs](code/src/lib.rs), [code/tests/paper_claims.rs](code/tests/paper_claims.rs) (`cargo test --offline`: `7` passed, `0` failed)
**Lean 4 module:** [lean/Paper012Claims.lean](lean/Paper012Claims.lean) (`lean` 4.33.0, `import Init` only, zero `sorry`/`admit`/custom axioms, exit `0`)
**External LLM receipt integrated:** [docs/nemotron_ultra_op35_op10_receipt.md](docs/nemotron_ultra_op35_op10_receipt.md) (`nvidia/nemotron-3-ultra-550b-a55b`, response `chatcmpl-dc6c9312-bd0c-4f1c-ba09-62044b574a87`)

Status labels follow `paper.md` §0: `PROVED`, `CHECKED`, `CONDITIONAL`, `ASSUMED`, `CONJECTURE`, `REFUTED`, `NOT DERIVED`. The `Rust / Lean` column records only what is actually executed in this directory; blank cells mean prose-only in `paper.md`.

## 1. Established Core Claims (`A-01`–`A-30` from `paper.md`)

| ID | Claim | Paper Status | Rust / Lean Check |
|---|---|---|---|
| `A-01` | Echo bounds `a ≺ b ≺ a'` and non-privileged local record structure | PROVED as record algebra | — |
| `A-02` | Archimedean/no-crossing repetition group embeds in `(R, +)` up to unit | CONDITIONAL | — |
| `A-03` | Unit invariance of echo product `K` and multiplicativity on relays | PROVED | — |
| `A-04` | Lossless stationary `(R,S,W)` presentation, origin-gauge cycle sums, relay coupling | PROVED within affine model | Rust `op06_origin_gauge_preserves_r_s_and_cycle_holonomy`, `op06_slope_holonomy_and_relay_dominance_obstructions`; Lean `cycleSum3_gauge_invariant`, `op06_relay_dominance_gap` |
| `A-05` | Exact bilinear lift `B^(o)` and three-ship determinant factorization | PROVED | Rust `op06_hidden_null_residual_block_determinant` |
| `A-06` | Degeneracy-safe quadratic signature and hidden-null countermodel (`CM-P-03`) | CHECKED/CONDITIONAL | Rust `op06_hidden_null_residual_block_determinant`; Lean `cm_p03_cross_residual_det_neg_one` |
| `A-07` | Recoverability criterion by reconstruction maps and fiber collisions | PROVED | — |
| `A-08` | Nonaffine unforced transverse comparison and scalar information loss | CHECKED | — |
| `A-09` | Flat inertial quadratic delay law and finite algebraic feasibility test | CONDITIONAL | — |
| `A-10` | Correctly paired stationary-point identity | PROVED within model | — |
| `A-11` | Conditional `kappa`-transformation family and normalized Lorentz branch | CONDITIONAL | — |
| `A-12` | Indefinite invariant `Q` and invariant-only collision | PROVED/CHECKED | — |
| `A-13` | Accumulated histories not fixed by endpoint factors | PROVED by countermodels | — |
| `A-14` | Minkowski reconstruction from affine inertia, cones, clocks, global assumptions | CONDITIONAL | — |
| `A-15` | Rindler flat countermodel and ruler/optical distinction | CHECKED | — |
| `A-16` | Nonnegative second difference for flat inertial squared separation; `(4,4,1) -> -3` | PROVED | Rust `a16_second_difference_rejects_flat_inertial_record`; Lean `exp09_second_diff_witness`, `affine_sq_second_diff_nonneg` |
| `A-17` | Route/loop equivalence exactly for invertible comparisons | PROVED | — |
| `A-18` | Causal → conformal, free fall → projective, EPS → Weyl | CONDITIONAL | — |
| `A-19` | Clock integrability requires exactness, not merely closedness | CONDITIONAL | — |
| `A-20` | CHSH bound `|S| <= 2` and positive-joint obstruction | PROVED | Rust `op08_chsh_deterministic_bound_and_isotropic_signed_mass`; Lean `chsh_det_bound` |
| `A-21` | Exact PR/isotropic signed residuals (`N*(4)=1/2`, `N*(12/5)=1/10`) | PROVED/CHECKED | Rust `op08_chsh_deterministic_bound_and_isotropic_signed_mass` |
| `A-22` | Finite and measure-theoretic square-root identities | PROVED | — |
| `A-23` | Layer-cake `sqrt(d_1)` embedding and failure of ordinary `L^1` Hilbert isometry | PROVED | — |
| `A-24` | Nonnegative squared-amplitude forgetting cannot repair CHSH | PROVED | — |
| `A-25` | Signed-real and real-plane interference representations | CHECKED within additive model | — |
| `A-26` | Conditional polarization and tensor-product closure | CONDITIONAL | — |
| `A-27` | Independence of unequal histories and Bell infeasibility | CHECKED | — |
| `A-28` | Microcausal local-algebra model gives no-signaling with Bell compatibility | CONDITIONAL | — |
| `A-29` | Explicit joint relativistic/quantum realization | CHECKED as model | — |
| `A-30` | Einstein dynamics, unique QM, and joint backreaction | NOT DERIVED | — |

## 2. Integrated Open-Problem Claims (`OP-3.5`, `OP-06`–`OP-10`)

Source: [docs/nemotron_ultra_op35_op10_receipt.md](docs/nemotron_ultra_op35_op10_receipt.md) (audited; LLM prose alone is not treated as proof).

| ID | Claim | Status after Audit | Evidence / Audit Note |
|---|---|---|---|
| `OP-3.5` | Bounded `J_Q` and `J_NS` compatibility; PR box separates `J_NS` from `J_Q`; `J_0` and `J_delta` finite tidal-phase exclusions; unrestricted drift blocks backreaction attribution | CHECKED (finite witnesses) / NOT DERIVED (general joint obstruction) | Rust `op35_and_op09_tidal_phase_j0_and_j_delta_obstructions`; Lean `op35_j0_witness_nonzero`, `op35_j_delta_k2_contradiction` |
| `OP-06` | Original stationary `(R,S,W)` realization, gauge group, cycle holonomy, relay-order gap `-1/24`, hidden-null `det = -1` | CHECKED (finite witnesses) | **Corrected gauge shift:** normalized `u_i = h_i/a_i` with `b_{ij}' = b_{ij} + a_j(u_j - u_i)` (Nemotron wrote `a_j h_j - a_i h_i`, which fails `S_ij` invariance for `a_i != a_j`). Checked in Rust and Lean. |
| `OP-07` | Single bearing at `t = t_*` distinguishes inertial `(0,1,0)` from twirled `(sin θ, 0, cos θ)` sharing identical `(r, tau, F_12, F_21)`; corrected acceleration formula nonzero | CHECKED (numerical witness) | Rust `op07_twirled_acceleration_nonzero_at_closest_approach` |
| `OP-08` | Local 3-MUB certificate vs bipartite local-tomography certificate (`rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`); local tomography alone does not force complex QM | CONDITIONAL (counts are protocol upper bounds) | Minimality over arbitrary POVMs/preparations is not proved in the Nemotron output. CHSH bound and `N*` checked in Rust and Lean. |
| `OP-09` | Calibration-invariant tidal-phase residual (`Delta_{kk'}` algebraic and `arccos` 3-point) with bounded-drift identifiability and unbounded-drift countermodel | CHECKED (`J_0` algebraic) / CONDITIONAL (`arccos` branch) | `arccos` difference formula requires `V = 1` and principal branch `[0, pi]` (no phase wrap). |
| `OP-10` | One-loop transport commutator `K_{ab} = P_b^{-1} P_a` distinguishes metric `M` from fixed flat `F_0`, not from adjustable flat `F_adj`; no backreaction derived | CONDITIONAL (prose only) | Not yet implemented in Rust or Lean. |

## 3. Compact Correction Receipts (`CR-01`–`CR-20`)

All twenty correction receipts from `paper.md` §P.3 remain active without weakening: `CR-01` (`K=1` stationarity scope), `CR-02` (reciprocity experimental), `CR-03` (conformal-only null coords), `CR-04` (Rindler delay residual), `CR-05` (unforced nonaffinity), `CR-06` (paired stationary-point identity), `CR-07` (cell vs angle), `CR-08` (tidal non-uniqueness), `CR-09` (no empirical GR dynamics core), `CR-10` (projective line preservation), `CR-11` (Lorentz non-uniqueness), `CR-12` (route/loop invertibility), `CR-13` (PR signed residual `N*=1/2`), `CR-14` (`L^1 -> L^2` reparameterization), `CR-15` (real-plane vs complex phase), `CR-16` (polarization vs `x^4`), `CR-17` (tensor composition conditions), `CR-18` (clock holonomy not stipulated), `CR-19` (free-fall nonaffinity), `CR-20` (missing-context caution vs supplied arithmetic).

