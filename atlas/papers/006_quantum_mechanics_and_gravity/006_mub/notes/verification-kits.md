# Inside the verification packages

**AuthorityEffect:** None.

The links open each versioned ZIP or its Git LFS entry. Names below are relative to that ZIP. Counts cover every non-directory member. The [monograph’s replay chapter](../paper/paper.md#13-running-the-program) pairs the Python jobs with the Rust code.

## Five-seed forced-cap replay

The original archive records the common cap for seeds 1912, 1923, 2206, 2312 and 2343. The seed-1923 standalone receipt uses second half-width 15. The five-seed run uses 16. ZIP SHA-256 `320eb1b38e2edf0461accfb7bce13b53aa218056cfc2aec90b94abb8017fc043`. [Replay ZIP](../verification/kits/five-seed-replay/mub-five-seed-replay.zip) · [Prior art and attribution](../verification/kits/five-seed-replay/mub-reference-audit/reference-audit.md)

## June Q and PSD witness inputs

The December self-contained reader includes the June inputs at `legacy/public-export/evidence/global-wall-certificate-Q-exact.json.gz` and `legacy/public-export/evidence/global-wall-certificate-psd-witness.json`. Their SHA-256 values are respectively `116f8e63a0c1686f9be732f10ba45317e011030a7fc27cb5a700f77ec9a16725` and `7c39bc0cecc7682c301f54f16be3339f05523ca5e24eff9af25a48525b5fdcd1`. The reader ZIP itself has SHA-256 `5633a9d19991a6e4bf3e518e349615986ecd6529ba8723a465f5e0718be3add1`. Supply both members in the evidence directory for a full PSD replay. [Reader release](https://zenodo.org/records/24805044) · [June signed manifest](../verification/kits/isolated-wall/SHA256SUMS)

We reconstructed a separate copy of the June export against all 91 entries of that manifest. Ten files matched the repository bytes directly. Converting CRLF to LF reproduced the signed digests for 79 text members. The two remaining members matched the December reader. This check measures byte identity.

## d10_wall_extension_for_noah_20260620.zip

[Repository package](../verification/kits/d10-wall-extension.zip) · SHA-256 `b2b8df9fcc2e9fda69d1c4255d7f5e11d84022d337a9d770ed113cfaacef6a60`.

11 files. 1 × `.json`, 3 × `.md`, 5 × `.py`, 2 × `.txt`.

| Document inside package | Contents |
| --- | --- |
| `CLAIM_PACKET.md` | d=10 Wall Claim Packet. Sections include Carrier, Zero Relation, Evidence In This Package, Corrected Mechanism, Replay Commands, Nonclaims. |
| `FINDINGS.md` | d = 10 MUB wall — corrected status after full Clifford census. Sections include Current typed claim, Provenance / extension relationship, Reproduced value , Corrected stabilizer statement , What this changes , Authority boundary . |
| `README.md` | d=10 MUB Wall Extension Pack. Sections include Included Files, Setup, Replay, Corrected Status, Nonclaims. |

Python programs in this package

- `d10_census_verify.py`
- `d10_full_clifford_census.py`
- `d10_phase_a.py`
- `d10_real_locus_resolve.py`
- `d10_symmetry_characterize.py`

## boundary.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/boundary.zip) · SHA-256 `f8167939e79e96da96de623852c1d130c2968e2db0ca80b265741f36217790c1`.

38 files. 5 × `.gz`, 13 × `.json`, 3 × `.md`, 17 × `.py`.

| Document inside package | Contents |
| --- | --- |
| `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/near/NEARBY-LINES.md` | A whole neighborhood of competing lines at α=1. Sections include Distances, 1. Near the stationary state, 2. The rest of the stationary line, including its orthogonal ray, 3. Deforming off that line, Replay. |
| `2026-11-30/MUB6-alpha1-global/search/exterior/GLOBAL-FIXED-TRIPLE.md` | The exact α=1 pure-state agreement floor. Sections include Exhausting the state space, Inside the caps, Replay. |
| `README.md` | Fixed-boundary proof replay Extract the entire archive and run: python -B check.py The two checkers use only Python 3's standard library. Both re-establish strict separation outside neighborhoods of the minimizing rays. The local calculation… |

Python programs in this package

- `2026-11-29/MUB6-family-wall-pilot/verify.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/inner/verify_inner.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/near/verify_near.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/boundary/boundary_symmetry.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/boundary/local_boundary.py`
- `2026-11-30/MUB6-alpha1-global/gram/verify_exterior.py`
- `2026-11-30/MUB6-alpha1-global/gram/verify_gram.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/audit_exterior.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/full_exterior.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/independent_gram.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/orbit.py`
- `2026-11-30/MUB6-alpha1-global/replay_fixed_alpha.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/localizer.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/verify_caps.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/verify_exterior.py`
- `2026-11-30/MUB6-alpha1-global/search/verify_second.py`
- `check.py`

## family-maximum.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/family-maximum.zip) · SHA-256 `3545b012444dc6c207538abeb871ed0441ef51db0f26e46e259e193939bea878`.

56 files. 1 × `.gz`, 21 × `.json`, 6 × `.md`, 28 × `.py`.

| Document inside package | Contents |
| --- | --- |
| `2026-11-30/MUB6-family-floor/boundary/chart/CHART.md` | A single regular marked-root rectangle covers the whole fundamental sector. Sections include Basis construction and angle signs, Outer annulus, including both collision endpoints, Inner disk and continuity of the marking rule. |
| `2026-11-30/MUB6-full-scope/strongest/STRONGEST.md` | The strongest agreement floor. Sections include Upper witness cover, Lower witness for the maximum, Local comparison, Replay. |
| `2026-11-30/MUB6-full-scope/strongest/tip-equality/TIP-EQUALITY.md` | Exact location of the highest wall in the continuous family. Sections include 1. Cover the states at the tip, 2. Contract every surviving stationary-state cap, 3. Compare nearby parameters to a true tip optimizer, 4. Enclose the attained… |
| `2026-11-30/MUB6-full-scope/strongest/tip-equality/TIP-ORBIT.md` | The 24 states attaining equality at the family maximum. Sections include Constructing the symmetries, Counting all minimizing rays. |
| `2026-11-30/MUB6-full-scope/strongest/tip-equality/hessian-audit/TIP-HESSIAN.md` | Curvature at the tip of the marked parameter chart. Sections include The four trial states, Why the average has exactly zero gradient, Uniform bound on the Hessian, Replay. |
| `README.md` | MUB(6) continuous-family maximum proof. Extract all files into a writable directory, then run python -S -B replay.py at its root. The verifier uses only the standard library. Start with… |

Python programs in this package

- `2026-11-29/MUB6-family-wall-pilot/verify.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/boundary/local_boundary.py`
- `2026-11-30/MUB6-alpha1-global/gram/verify_gram.py`
- `2026-11-30/MUB6-family-floor/atlas/curvature.py`
- `2026-11-30/MUB6-family-floor/atlas/family_basis.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/centered_caps.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/marked_caps.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/verify_chart.py`
- `2026-11-30/MUB6-family-floor/boundary/explicit_window.py`
- `2026-11-30/MUB6-family-floor/boundary/verify_local_family.py`
- `2026-11-30/MUB6-family-floor/chart/curvature_chart.py`
- `2026-11-30/MUB6-family-floor/chart/curvature_tight.py`
- `2026-11-30/MUB6-family-floor/chart/factor_check.py`
- `2026-11-30/MUB6-family-floor/chart/point.py`
- `2026-11-30/MUB6-family-floor/search/grid/verify_node.py`
- `2026-11-30/MUB6-full-scope/strongest/localize.py`
- `2026-11-30/MUB6-full-scope/strongest/moving_tip.py`
- `2026-11-30/MUB6-full-scope/strongest/replay_strongest.py`
- `2026-11-30/MUB6-full-scope/strongest/strongest.py`
- `2026-11-30/MUB6-full-scope/strongest/tighten.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/hessian-audit/moving_caps.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/replay_equality.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/symmetry_exact.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/tip_height.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/verify_exterior_tip.py`
- `2026-11-30/MUB6-full-scope/strongest/tip-equality/verify_newton_tip.py`
- `2026-11-30/MUB6-full-scope/strongest/tip.py`
- `replay.py`

## family-minimum.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/family-minimum.zip) · SHA-256 `85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8`.

6948 files. 3341 × `.gz`, 3547 × `.json`, 17 × `.md`, 43 × `.py`.

| Document inside package | Contents |
| --- | --- |
| `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/near/NEARBY-LINES.md` | A whole neighborhood of competing lines at α=1. Sections include Distances, 1. Near the stationary state, 2. The rest of the stationary line, including its orthogonal ray, 3. Deforming off that line, Replay. |
| `2026-11-29/MUB6-family-wall-pilot/whole-family/WHOLE-FAMILY.md` | The shape of the agreement floor in complex dimension six. Sections include Reading the figure, Global geometry, A boundary point lowers the known global upper bound, How all heights can be recovered in principle. |
| `2026-11-30/MUB6-alpha1-global/BOUNDARY-RESULT.md` | The fixed boundary triple at α = 1. Sections include How the exact proof works, Replay the exact result, Why the lower bound covers every pure state, Replay the preliminary bracket, Where the search went. |
| `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/AUDIT.md` | Independent audit of the global α = 1 certificate. Sections include Why the exterior test works, Independent arithmetic. |
| `2026-11-30/MUB6-alpha1-global/search/exterior/GLOBAL-FIXED-TRIPLE.md` | The exact α=1 pure-state agreement floor. Sections include Exhausting the state space, Inside the caps, Replay. |
| `2026-11-30/MUB6-alpha1-global/sos/exact/LOCALIZATION.md` | Global localization of every potentially improving ray at alpha=1. Sections include One positive part of the agreement, An eigenspace of dimension at most twelve, The eigenspace is close to the span of the centers, Return from fifth powers… |
| `2026-11-30/MUB6-family-floor/FAMILY-RESULT.md` | The minimum agreement in the continuous MUB(6) family. Sections include How the global lower bound works , Replay . |
| `2026-11-30/MUB6-family-floor/boundary/BOUNDARY-LOCAL.md` | The continuous-family agreement floor rises in every direction away from α = 1. Sections include Two smooth coordinates across the repeated root, Exact stationarity in the two new directions, Twelve-dimensional curvature, Explicit all-state… |
| `2026-11-30/MUB6-family-floor/boundary/chart/CAP-JOIN.md` | All-state strictness around the marked-chart origin. Sections include Common basis convention, Inside the twelve state caps, Join with the exterior, Replay. |
| `2026-11-30/MUB6-family-floor/boundary/chart/CHART.md` | A single regular marked-root rectangle covers the whole fundamental sector. Sections include Basis construction and angle signs, Outer annulus, including both collision endpoints, Inner disk and continuity of the marking rule. |
| `2026-11-30/MUB6-family-floor/chart/CURVATURE-CHART.md` | Marked-coordinate curvature and exterior interpolation Set z=(1+iu)/(1-iu), w=i(1+iv)/(1-iv), a=conjugate(z)^2 and c=conjugate(w)^2. Set D=Im(conjugate(z)w). From Xz+Yw=-(a+c)/2 and Cramer's rule for real X,Y, X=-Im\[(z²+w²)w\]/(2D)… |
| `2026-11-30/MUB6-family-floor/chart/near-exterior/CAP-JOIN-AUDIT.md` | Independent normalization, gauge, and local matrix audit I checked the definitions in boundary/chart/centered_caps.py, marked_caps.py, and affine_caps.py against the fixed normalized clock vectors used in the signed exterior certificate. The… |
| `2026-11-30/MUB6-family-floor/chart/near-exterior/NEAR-EXTERIOR.md` | Uniform exclusion outside the twelve state caps near the marked-chart origin. Sections include Uniform signed certificates, Matrix-valued correction. |
| `2026-11-30/MUB6-family-floor/search/grid/CHART-AUDIT.md` | Independent review of the marked-chart certificates. Sections include Rational factor bound, Marking and coverage. |
| `2026-11-30/MUB6-family-floor/search/grid/GRID.md` | Fixed-triple bounds at rational family parameters Each row in index.json gives a verified lower bound on the agreement of every pure state for its specified α, and a verified upper bound from a stored explicit Gaussian-integer state. The… |
| `2026-11-30/MUB6-family-floor/search/grid/INTERPOLATION-AUDIT.md` | Independent interpolation review I reconstructed the observable from the three native six-by-six bases. For the block Fourier matrix D=diag(F₃,F₃) with positive Fourier exponent, the observable in clock coordinates on the symmetric two-copy… |
| `README.md` | Continuous-family proof replay Extract the entire ZIP into a writable directory. Run the following command from its root with Python and NumPy installed and assertions enabled. The program uses up to four local workers. It needs no internet… |

Python programs in this package

- `2026-11-29/MUB6-family-wall-pilot/verify.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/inner/verify_inner.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/alpha1-compass/near/verify_near.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/boundary/boundary_symmetry.py`
- `2026-11-29/MUB6-family-wall-pilot/weakest-wall/boundary/local_boundary.py`
- `2026-11-30/MUB6-alpha1-global/gram/verify_exterior.py`
- `2026-11-30/MUB6-alpha1-global/gram/verify_gram.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/audit_exterior.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/full_exterior.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/independent_gram.py`
- `2026-11-30/MUB6-alpha1-global/reduction/gram-audit/orbit.py`
- `2026-11-30/MUB6-alpha1-global/replay_bracket.py`
- `2026-11-30/MUB6-alpha1-global/replay_fixed_alpha.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/localizer.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/verify_caps.py`
- `2026-11-30/MUB6-alpha1-global/search/exterior/verify_exterior.py`
- `2026-11-30/MUB6-alpha1-global/search/verify_second.py`
- `2026-11-30/MUB6-family-floor/assemble_family_kit.py`
- `2026-11-30/MUB6-family-floor/atlas/cover.py`
- `2026-11-30/MUB6-family-floor/atlas/curvature.py`
- `2026-11-30/MUB6-family-floor/atlas/family_basis.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/centered_caps.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/join_caps.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/marked_caps.py`
- `2026-11-30/MUB6-family-floor/boundary/chart/verify_chart.py`
- `2026-11-30/MUB6-family-floor/boundary/explicit_window.py`
- `2026-11-30/MUB6-family-floor/boundary/verify_local_family.py`
- `2026-11-30/MUB6-family-floor/chart/curvature_chart.py`
- `2026-11-30/MUB6-family-floor/chart/curvature_tight.py`
- `2026-11-30/MUB6-family-floor/chart/factor_check.py`
- `2026-11-30/MUB6-family-floor/chart/near-exterior/replay_5000.py`
- `2026-11-30/MUB6-family-floor/chart/near-exterior/signed_near.py`
- `2026-11-30/MUB6-family-floor/chart/outer_cover.py`
- `2026-11-30/MUB6-family-floor/chart/point.py`
- `2026-11-30/MUB6-family-floor/chart/refine_cover.py`
- `2026-11-30/MUB6-family-floor/search/grid/audit_chart_cover.py`
- `2026-11-30/MUB6-family-floor/search/grid/bind_verified_cover.py`
- `2026-11-30/MUB6-family-floor/search/grid/replay_disk_cards.py`
- `2026-11-30/MUB6-family-floor/search/grid/verify_disk.py`
- `2026-11-30/MUB6-family-floor/search/grid/verify_node.py`
- `2026-11-30/MUB6-family-floor/search/grid/verify_refinements.py`
- `2026-11-30/MUB6-family-floor/verify_family.py`
- `verify_family.py`

## fixed-pair-v1.4.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/fixed-pair-v1.4.zip) · SHA-256 `db84ead4d53be6867e2b725dc0299603284c4c599d522ce5f932d4839d50d7c5`.

11 files. 2 × `.json`, 3 × `.md`, 5 × `.py`, 1 × `.txt`.

| Document inside package | Contents |
| --- | --- |
| `FIXED_PAIR_PROOF.md` | The certified orthogonal pair has no common unbiased orthogonal extension. Sections include 1. Orthogonality determines the relative phases in each parity, 2. The sign-averaged probabilities give six linear equations, 3. The sign differences… |
| `PUBLISHED-KIT-LICENSE.md` | The paper, figures and explanatory text are licensed under CC BY 4.0. The verification code is licensed under Apache-2.0. Files from the June deposit retain their license notices. |
| `README.md` | Fixed-pair verification supplement, revision 1. Sections include Replay, Files and provenance, Licenses. |

Python programs in this package

- `certify_pair_no_third.py`
- `check_pair.py`
- `independent_audit.py`
- `replay.py`
- `verify_mub6_unbiased_pair.py`

## isolated-equality.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/isolated-equality.zip) · SHA-256 `5376c8dbcbe4a5b63d32628d8a97bd47b37b4b604eda179173fe81cb329e71f4`.

7 files. 2 × `.json`, 1 × `.md`, 4 × `.py`.

| Document inside package | Contents |
| --- | --- |
| `ISOLATED-EQUALITY.md` | All equality states for the isolated Fourier triple. Sections include The upper count, The attaining orbit, Replay. |

Python programs in this package

- `audit.py`
- `orbit_lower.py`
- `replay.py`
- `verify_equality.py`

## quaternionic-pairs.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/quaternionic-pairs.zip) · SHA-256 `09073eb32fcbcdacbdfbf60386683729026805992253a377de265d76a8401ac1`.

22 files. 9 × `.json`, 3 × `.md`, 9 × `.py`, 1 × `.txt`.

| Document inside package | Contents |
| --- | --- |
| `2026-11-28/pap/work/jpa-triple-pair/FIXED_PAIR_PROOF.md` | The certified orthogonal pair has no common unbiased orthogonal extension. Sections include 1. Orthogonality determines the relative phases in each parity, 2. The sign-averaged probabilities give six linear equations, 3. The sign differences… |
| `2026-11-30/MUB6-full-scope/quaternionic/PAIR-EXTENSIONS.md` | Which certified pairs can have an arbitrary third ray?. Sections include Complex two-planes , Certification of ranks over the root boxes , Independent check of 192 sign-flip pairs , Replay . |
| `2026-11-30/MUB6-full-scope/strongest/QUATERNIONIC-TRACE.md` | A physical trace obstruction for the 192 exceptional isolated pairs. Sections include The physical constraint, Verified coordinates, Cubic polynomial check, Replay. |

Python programs in this package

- `2026-11-28/pap/work/general-triples-graph/certify_graph.py`
- `2026-11-28/pap/work/general-triples-graph/verify_mub6_unbiased_pair.py`
- `2026-11-28/pap/work/jpa-triple-pair/certify_pair_no_third.py`
- `2026-11-30/MUB6-full-scope/quaternionic/pluecker_probe.py`
- `2026-11-30/MUB6-full-scope/quaternionic/replay_pair_extensions.py`
- `2026-11-30/MUB6-full-scope/quaternionic/verify_pluecker.py`
- `2026-11-30/MUB6-full-scope/quaternionic/verify_sign_flip_pairs.py`
- `2026-11-30/MUB6-full-scope/strongest/pluecker_diag.py`
- `2026-11-30/MUB6-full-scope/strongest/verify_trace_cubic.py`

## quaternionic-regular.zip

[Repository package](../verification/kits/one-equator-three-axes/kits/quaternionic-regular.zip) · SHA-256 `d8b78485bfc3a8efa5c6e973f2bdb71fdae9e51912fefdc2e382aa6a3949144f`.

26 files. 8 × `.json`, 7 × `.md`, 9 × `.py`, 1 × `.tex`, 1 × `.txt`.

| Document inside package | Contents |
| --- | --- |
| `2026-11-28/pap/work/general-triples-graph/general-triples.tex` | Eight circles and their orthogonal pairs; Isolated rays and mixed pairs |
| `2026-11-28/pap/work/general-triples-structure/PHASE_ELIMINATION.md` | Eliminating row phases on the regular stratum This is an algebraic reduction for future exhaustive classification. It does not prove completeness of the numerically discovered branches. In the quaternionic single-ray normal form, $(n,p,q)$… |
| `2026-11-30/MUB6-full-scope/quaternionic/CIRCLE-ISOLATION.md` | Transverse isolation of every singular circle Every normal-form solution in a sufficiently small neighborhood of one of the eight singular ray circles is on that circle (with its discrete frame sign and parameter changes). Thus no… |
| `2026-11-30/MUB6-full-scope/quaternionic/FORBIDDEN-ARC.md` | A uniform forbidden arc, including full-support frames. Sections include A uniform forbidden arc, including full-support frames. |
| `2026-11-30/MUB6-full-scope/quaternionic/FULL-SUPPORT.md` | The unresolved full-support equations. Sections include What the finite-field calculation tests, A global algebraic degree ceiling. |
| `2026-11-30/MUB6-full-scope/quaternionic/README.md` | Quaternionic triple research The general orthogonal-triple question for the four bases in quaternionic dimension six remains open. These checks narrow the missing case from a singular and a regular search to a regular full-support search… |
| `2026-11-30/MUB6-full-scope/quaternionic/REGULAR-REDUCTION.md` | The singular rays of the fixed quaternionic quartet. Sections include Normal form and equations, Why dependent rows force one row to vanish, The real-phase slice is empty, A regular feasibility test without choosing cube roots. |
| `2026-11-30/MUB6-full-scope/quaternionic/ZERO-COORDINATE.md` | All common unbiased rays with a zero entry of n. Sections include The first two chirps constrain n, The third chirp eliminates the free angles, Exact recovery and equality with the earlier boxes, Check commands. |

Python programs in this package

- `2026-11-28/pap/work/general-triples-branches/certify_circles.py`
- `2026-11-28/pap/work/general-triples-graph/certify_graph.py`
- `2026-11-28/pap/work/general-triples-graph/verify_mub6_unbiased_pair.py`
- `2026-11-28/pap/work/general-triples-structure/certify_mixed.py`
- `2026-11-30/MUB6-full-scope/quaternionic/regular_mod_p.py`
- `2026-11-30/MUB6-full-scope/quaternionic/replay.py`
- `2026-11-30/MUB6-full-scope/quaternionic/verify_circle_isolation.py`
- `2026-11-30/MUB6-full-scope/quaternionic/verify_reduction.py`
- `2026-11-30/MUB6-full-scope/quaternionic/verify_zero_coordinate.py`

## T1-center-proof.zip

[Repository package](../kits/one-equator-three-axes/proofs/T1-center-proof.zip) · SHA-256 `80ed1c7b0aea532d55e0ab50f52de0ff821c9da9d69ce1fe89cbbcd9c3f8f72f`.

19 files. 2 × `.json`, 3 × `.md`, 2 × `.npz`, 11 × `.py`, 1 × `.txt`.

| Document inside package | Contents |
| --- | --- |
| `LICENSE.md` | Licenses The original checker and replay code in this supplement is licensed under the Apache License, Version 2.0. See the full license. The archived attainment program retains its original copyright and Apache-2.0 notice. Noah Erlwein's… |
| `T1-RESULT.md` | The exact agreement floor at the center triple. Sections include Theorem, Proof of the lower bound, Which states attain the bound?, Replay. |
| `analytic/EQUALITY.md` | Why the equality states are exactly the 36 witness rays Let \(Z\) be the verified 36-point orbit of the exact witness in \(\mathbb{CP}^5\). Let \(I_d(Z)\) be the vector space of complex homogeneous degree-\(d\) polynomials that vanish on… |

Python programs in this package

- `analytic/check_cubic_locus.py`
- `analytic/check_double_point_rank.py`
- `analytic/check_face_margin.py`
- `analytic/check_match.py`
- `analytic/check_t1_local.py`
- `analytic/exact_face_data.py`
- `face/verify_bridge.py`
- `gram/verify_condition.py`
- `input/mub6_t1_exact_attainment.py`
- `replay.py`
- `witness/verify_positive.py`
