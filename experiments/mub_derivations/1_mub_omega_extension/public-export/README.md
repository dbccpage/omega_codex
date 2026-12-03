# MUB(6) projector-polytope artifacts

Companion artifact bundle for the paper

> **The exact fourth-vector feasibility wall of the canonical MUB triple in dimension six**

It contains every program, test, Lean proof, and evidence artifact behind
the paper's claims: the projector-polytope reframing of the MUB problem,
the **two-sided exact theorem** `max f = W = (88 + 3√6)/100` for the
fourth-basis feasibility maximum after the canonical triple
`{Z₂⊗Z₃, X₂⊗Q₀, Y₂⊗Q₁}` (attainment, rounds 1–2; exact global upper
bound + deterministic transport closure, rounds 9–11), the
product-ceiling law and its unaligned/conditioned extension, the second
closed-form wall `W(T1) = (1163 + 38√3)/1265` for the indirect product
triple with its exact attainment witness, the d12/d24 defect identity
and the lift-law lemma behind it, the degree-4/6 exact SOS refutations,
the symmetry/Galois/Hessian analysis of the extremal family, the exact
local interval certificate (round-6 widened ball, r₀ = 111/12640), the
d = 16 board room (17 MUBs, exact 255-dim tiling), and the two-board
(hexagram / Z₆² Weyl) combinatorial frame with its kernel-checked Lean
companion.

This bundle does **not** claim the MUB(6) existence problem is solved.
It certifies exact results about the feasibility wall after the canonical
triple — the obstruction, exact on both sides: attainment by explicit
algebraic witness, the matching global upper bound by the exact PSD
certificate with deterministic closure.

## Core verification path

The bundle contains companion material (T1, d=10/12/24, d=16, boards);
the load-bearing theorem `max f = W = (88+3√6)/100` needs only this:

```sh
sha256sum -c SHA256SUMS                              # manifest (all files)
python3 python/mub6_d6_wall_attainment_exact.py      # lower bound: f(v*) = W exactly
make verify-global                                   # upper bound: f <= W (independent checker, ~150 s)
python3 python/mub6_d6_wall_local_certificate.py     # optional: local interval certificate
python3 -m pytest tests -q                           # optional: full test suite
cd lean && lake build                                # optional: kernel-checked combinatorial layer
```

## Layout

```
python/    the 33 research modules (self-contained; see inventory below)
tests/     pytest suite for the theorem-grade modules
lean/      Lean 4 project (lake build Mub6Lemmas; pinned toolchain, no mathlib)
docs/      the four result documents (CC BY 4.0)
evidence/  JSON evidence artifacts: regenerated for every fast module;
           for the long certificate runs the committed artifacts (with
           their run logs) ship as-is; the round 6–11 receipt JSONs are
           included as provenance
verify_global_certificate.py
           stdlib-only INDEPENDENT verifier of the global-wall
           certificate (loads the stored Q; see the section below)
LICENSE    Apache-2.0 (code) + CC BY 4.0 note (docs)
SHA256SUMS sha256 manifest of every file in the bundle (verify with
           `sha256sum -c SHA256SUMS`; the manifest lists every file
           except itself)
```

## Path convention

Every module in `python/` resolves the bundle root and its evidence file as

```python
REPO_ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_PATH = (REPO_ROOT / "evidence" / "<module-evidence>.json")
```

and every test in `tests/` resolves

```python
REPO_ROOT = Path(__file__).resolve().parents[1]
MUB6_ROOT = REPO_ROOT / "python"   # inserted into sys.path
EVIDENCE  = REPO_ROOT / "evidence"
```

These two constants are the **only** functional difference from the files
as they live in the private research tree (where they point at the lab's
directory layout); docstrings and evidence-path strings that referenced
that layout were rewritten to the bundle-relative equivalents. No
mathematical content was touched for export. Run every command below
from the bundle root; modules write their evidence JSON into `evidence/`
and are deterministic apart from the `created_at` timestamp.

## Module inventory

Verification levels: **exact** = end-to-end rational/cyclotomic field
arithmetic (Python `Fraction`s, no floats in the claim path);
**kernel** = Lean 4 theorem, axiom footprint at most `{propext, Quot.sound}`;
**60-digit** = mpmath numerics at ≥ 60 significant digits (evidence, not
proof); **float** = IEEE-754 float64 numerics (reproducible experiment,
not proof). Runtimes measured single-threaded on a 2026 x86-64 Linux
machine, CPython 3.11/3.13.

| Module (`python/`) | Result / evidence artifact | Level | Runtime |
|---|---|---|---|
| `mub6_projector_polytope_invariants.py` | the projector-polytope frame: MUB chains for d = 2…16 (incl. the complete GF(8) chain at d = 8 and, since round 10, the general dual-basis symplectic-spread chain at d = 16), residual spans and sampled per-room walls → `projector-polytope-invariants-*.json` | float + exact chain checks | 291 s |
| `mub6_projector_polytope_wall_study.py` | projected-ascent wall study per room: the d = 6 wall (defect ≈ 0.0465) and the d = 10 wall (defect ≈ 0.0225) → `projector-polytope-wall-study-*.json` | float | long (~10–60 min) — regenerate, see below |
| `mub6_product_ceiling_law_verifier.py` | the product-ceiling law `f_prod = (d−a)/(d−1)`: attainment / ceiling / identity-residual checks per room → `product-ceiling-law-verification-*.json` | float (law exact in the aligned model) | 15 s |
| `mub6_symmetry_orbit_study.py` | order-3 ray-set cycler `U = C⊗V` of the canonical triple, exact permutation of the 18 projectors, orbit decomposition, Newton polish of the maximizer → `projector-polytope-symmetry-orbit-*.json` | exact permutation + float polish | 4.4 s |
| `mub6_d6_wall_attainment_exact.py` | **Theorem.** The explicit algebraic witness v\* attains `W = (88+3√6)/100` after the canonical triple (18 overlap identities, democratic counts, W) → `d6-wall-attainment-exact-*.json` | exact | 0.8 s |
| `mub6_d6_spectraplex_shadow_exact.py` | two exact results on the wall eigenspace E (the dim-3 cycler eigenspace): spectraplex shadow of the witness → `d6-spectraplex-shadow-exact-*.json` | exact | 0.5 s |
| `mub6_d6_w_prime_galois_shadow.py` | Galois transport σ₇ of the witness; the second critical value W′ and its transported moduli → `d6-w-prime-galois-shadow-*.json` | exact | 1.3 s |
| `mub6_d6_wall_hessian_study.py` | 60-digit Hessian of f on the CP⁵ tangent at **both** exact critical points (signature, nondegeneracy) → `d6-wall-hessian-study-*.json` | 60-digit (needs mpmath) | 0.9 s |
| `mub6_d6_wall_local_certificate.py` | **Theorem (local certificate).** `f(u) < W` for every unit u with `0 < θ(u, v*) ≤ r₀ = 111/12640` (round-6 widening, ×3.19 over the original 37/13440; closed ball via strictly positive interval-LDL pivots), by exact rational interval arithmetic → `d6-wall-local-certificate-*.json` | exact | 0.7 s |
| `mub6_d6_stabilizer_orbit_census.py` | stabilizer/orbit census of the extremal family under the triple's projective symmetries → `d6-stabilizer-orbit-census-*.json` | float | long (~10–60 min) — regenerate, see below |
| `mub6_d10_wall_closed_form_hunt.py` | the d = 10 room: wall measurement and closed-form hunt (PSLQ at high precision) → `d10-wall-closed-form-hunt-*.json` | 60-digit (needs mpmath) | long (~10–60 min) — regenerate, see below |
| `mub6_d24_aligned_product_room.py` | the d = 24 aligned 3×8 product room; ceiling-law prediction `21/23` tested in vivo → `d24-aligned-product-room-*.json` | float | long (~10–60 min) — regenerate, see below |
| `mub6_iching_weyl_boards.py` | the two-board frame: the F₂⁶ hexagram board (Board A) and the Z₆² Weyl board (Board B — 12 full lines, almost-disjoint cap at 3, 24 maximal triples, CRT factorization) → `iching-weyl-boards-*.json` | exact (+ kernel companion `lean/Mub6Lemmas/IChingBoardCap.lean`) | 4.8 s |

Rounds 6–11 (the summit arc — the wall becomes a two-sided exact
theorem) added the following modules.  The eight `mub6_gw_*` files are
the exact global-wall library (no standalone evidence): cyclotomic /
interval core (`gw_exact_core`), the 432-element symmetry group and its
exact action (`gw_exact_group`), the invariant Sym⁴ basis
(`gw_exact_basis`), the exact witness (`gw_witness`), the F4/Bareiss
solver over Z[√2,√3] (`gw_solve`, `gw_stages_f4`), exact PSD
verification (`gw_psd`), and Galois/group transport (`gw_transport`).

| Module (`python/`) | Result / evidence artifact | Level | Runtime |
|---|---|---|---|
| `mub6_global_wall_exact_certificate.py` | **Theorem (global upper bound, round 9).** `max f ≤ W` on the unit sphere: exact Q over Q(√2,√3) as 126×126 Sym⁴ coefficient matrices, kernel of dimension 71 exact, Gershgorin 370/370 with exact margin, `[W∣K71]` invertible mod p, 60/60 exact spot checks → `global-wall-exact-certificate-*.json` + run-log txt | exact | long (~20 min) — committed artifact ships |
| `mub6_transport_closure_exact.py` | **Theorem (transport closure, round 11).** `D := z̃ᵀQz̃ − G_hom·∥v∥⁴` is G-invariant and vanishes identically; with the exact PSD of Q: `max f = W` — the two-sided theorem, asterisk-free → `transport-closure-exact-*.json` + run-log txt | exact | long (~37 min) — committed artifact ships |
| `mub6_xspace_level2_certificate.py` | X-space level-2 numerical certificate: closes the wall numerically (round 8, the certificate the exact rounds 9–11 then made rigorous) → `xspace-level2-certificate-*.json` | float | long (> 5 min) — committed artifact ships |
| `mub6_degree6_refutation_exact.py` | **Theorems (exact refutation).** no degree-4 and no degree-6 SOS certificate exists for `W − f` in the naive cone — the obstruction forcing the X-space/transport route → `degree6-refutation-exact-*.json` | exact | long (> 5 min) — committed artifact ships |
| `mub6_sos_global_scout.py` | degree-4 SOS feasibility scout for `W − f`: the certificate map that located the obstruction (round 7) → `sos-global-scout-*.json` | float | 99 s |
| `mub6_t1_wall_study.py` | the T1 (indirect product triple) wall: `W(T1) = (1163 + 38√3)/1265`, minpoly `6325x² − 11630x + 5329` (Newton residual ≤ 1.9e-61, PSLQ validated); T0/T1 walls live in different fields; democracy breaks 2+1 → `t1-wall-study-*.json` | 60-digit | long (~10–60 min) — committed artifact ships |
| `mub6_t1_exact_attainment.py` | **Theorem (round 7).** the explicit algebraic witness attains `W(T1)` exactly (referee: sound, zero blockers; includes the in-module non-square certificate) → `t1-exact-attainment-*.json` | exact | 1.3 s |
| `mub6_unaligned_product_ceiling.py` | **Theorem (conditioned product ceiling, round 7).** the `(d−a)/(d−1)` ceiling holds without the alignment hypothesis; exact T1 attainment over Q(i,√2,√3); companion note `docs/UNALIGNED_CEILING_NOTE.md` → `unaligned-product-ceiling-*.json` | exact | 5.3 s |
| `mub6_d12_d24_closed_form_hunt.py` | the d12/d24 K4-chain rooms: closed-form misses (honest) and the cross-room defect identity `11·(1−W₁₂) = 23·(1−W₂₄)` at 1e-50 → `d12-d24-closed-form-hunt-*.json` | 60-digit | long (~10–60 min) — committed artifact ships |
| `mub6_round7_profile_lift_algebra.py` | the profile-lift algebra deriving the 11/23 defect identity from the d12→d24 profile lift (consumes the two hunt artifacts) → `round7-profile-lift-algebra-*.json` | exact (100-digit Decimal) | 0.4 s |
| `mub6_lift_law_lemma.py` | **Lemma (round 7).** the lift law is stabilizer-code compression: the d12→d24 profile lift explained structurally (referee: sound with fixes, applied) → `lift-law-lemma-*.json` | exact + float | 22 s |
| `mub6_d16_room_scan.py` | the d = 16 board room (round 10): 17 MUBs via the general dual-basis symplectic spread over GF(16), exact 255-dimensional tiling (residual 0) → `d16-room-*.json` | exact chain + float | 9 s |

| Test (`tests/`) | Covers |
|---|---|
| `test_mub6_d6_wall_attainment_exact.py` | cyclotomic arithmetic, symmetric functions of the profile, witness moduli/denestings, the full attainment run |
| `test_mub6_d6_round3_exact_modules.py` | spectraplex + Galois-shadow full verifications, the GF(8) chain |
| `test_mub6_d6_round4_modules.py` | local-certificate full rigorous run (round-6 widened ball), interval primitives, heavy-module compile + evidence checks |
| `test_mub6_iching_weyl_boards.py` | Board A partition, Board B combinatorics, the full two-board run |
| `test_mub6_round6_wall_ladders.py` | the T1 closed form and its minpoly, the d12/d24 defect identity at 1e-50, the d10 negative control |
| `test_mub6_round7_profile_lift_algebra.py` | the profile-lift algebra receipt, rebuilt live and checked against the committed artifact |

The Lean project is documented in `lean/README.md` (four modules:
`WordCount`, `RookBound`, `CatalogIncidence`, `IChingBoardCap`; no
mathlib, no `native_decide`; `lean/AxiomAudit.lean` prints the axiom
footprint of every headline theorem).

## How to run

Most modules need only CPython ≥ 3.10; the polytope/room modules also
need `numpy` (the round 7–8 scout/certificate modules additionally use
`scipy`):

```sh
python3 python/mub6_d6_wall_attainment_exact.py        # stdlib only
python3 python/mub6_projector_polytope_invariants.py   # needs numpy, ~5 min
python3 python/mub6_t1_exact_attainment.py             # stdlib only, ~1 s
python3 python/mub6_transport_closure_exact.py         # stdlib only, ~37 min
```

The two mpmath modules (`mub6_d6_wall_hessian_study.py`,
`mub6_d10_wall_closed_form_hunt.py`) run under any Python with `mpmath`;
on Nix:

```sh
nix shell --impure --expr '(builtins.getFlake "nixpkgs").legacyPackages.x86_64-linux.python3.withPackages (ps: [ ps.numpy ps.mpmath ps.sympy ])' \
  -c python3 python/mub6_d6_wall_hessian_study.py
```

Tests (expected: 20 passed):

```sh
python3 -m pytest tests -q
```

Lean (the pinned toolchain in `lean/lean-toolchain` is fetched
automatically by `elan`; build ≈ 1 min, no network deps):

```sh
cd lean
lake build Mub6Lemmas        # kernel re-checks every theorem
lake env lean AxiomAudit.lean  # prints the axiom footprint per theorem
```

## Long runs and the shipped artifacts

Every fast module's evidence in `evidence/` was regenerated inside this
bundle.  The long-running modules ship with their **committed evidence
artifacts** instead (program output, unmodified except that internal
repository paths were rewritten to bundle-relative ones); rerun them to
reproduce byte-identical mathematical content (`created_at` and timing
fields differ):

| Module | Expected runtime | Shipped artifact |
|---|---|---|
| `mub6_global_wall_exact_certificate.py` | ~20 min | `global-wall-exact-certificate-2026-06-12.json` + run log |
| `mub6_transport_closure_exact.py` | ~37 min | `transport-closure-exact-2026-06-12.json` + run log |
| `mub6_xspace_level2_certificate.py` | > 5 min | `xspace-level2-certificate-2026-06-12.json` |
| `mub6_degree6_refutation_exact.py` | > 5 min | `degree6-refutation-exact-2026-06-12.json` |
| `mub6_t1_wall_study.py` | ~10–60 min | `t1-wall-study-2026-06-12.json` |
| `mub6_d12_d24_closed_form_hunt.py` | ~10–60 min | `d12-d24-closed-form-hunt-2026-06-12.json` |
| `mub6_d10_wall_closed_form_hunt.py` | ~10–60 min | `d10-wall-closed-form-hunt-2026-06-11.json` |
| `mub6_d6_stabilizer_orbit_census.py` | ~10–60 min | `d6-stabilizer-orbit-census-2026-06-11.json` |
| `mub6_d24_aligned_product_room.py` | ~10–60 min | `d24-aligned-product-room-2026-06-11.json` |
| `mub6_projector_polytope_wall_study.py` | ~10–60 min | none — regenerate if wanted |

The four files `projector-polytope-game-round-6…round-8` and
`…rounds-9-11` (all `2026-06-12`) are the research-round receipt JSONs —
provenance records tying each module to the round that produced it and
to its referee verdicts.  They are documentation, not program output.

## Independent verification of the global-wall certificate

`verify_global_certificate.py` (bundle top level) is a minimal,
**standard-library-only** verifier for the exact global-wall certificate
(`max f <= W = (88+3*sqrt6)/100`).  It answers the natural referee
question — *does the verifier rebuild Q, or merely check a stored Q?* —
the strong way: **Q is stored in the bundle and the verifier only checks
it.**  The script imports nothing from `python/` and reruns no
construction step (no group BFS, no invariant basis, no float/AP
interior point, no Bareiss solve, no exactification).  The only things
it shares with the pipeline are the published coordinate conventions of
the lift `ztilde` and the artifact file formats; the canonical triple
itself is rebuilt from first principles inside the verifier and
re-proved orthonormal and mutually unbiased.

Run it as `make verify-global` (or `python3
verify_global_certificate.py`) at the bundle root: ~150 s and ~0.9 GB
peak RSS on commodity hardware.  Two complete transcripts ship under
`evidence/`: the original timed run (all PASS lines, runtime, peak
memory, exit 0; `verify-global-certificate-run-log-2026-06-12.txt`)
and a post-freeze rerun executed from a clean unpack of the exported
bundle itself
(`verify-global-certificate-postfreeze-rerun-2026-06-12.txt`).

Stored certificate artifacts (under `evidence/`, in `SHA256SUMS`):

| File | Content |
|---|---|
| `global-wall-certificate-Q-exact.json.gz` | the exact certificate matrix Q: 441x441 symmetric over Q(sqrt2,sqrt3), upper triangle, 22998 nonzero entries `[i, j, a, b, c, d]` = `(a + b*sqrt2 + c*sqrt3 + d*sqrt6)/denominator` at `(i,j)`, one common 2095-digit integer denominator |
| `global-wall-certificate-psd-witness.json` | the congruence block W (441x370 integers) and the 71 exact kernel columns over Q(sqrt2,sqrt3,sqrt5) |

The `.gz` is a transparent container (the artifact is the decompressed
JSON byte stream: 193009560 bytes, sha256
`c6badfeb788871465aad04dbcea99e2f91ee6bac4e9e8a9f094550ed5a49f0b7`).
The 2095-digit denominator is the honest size of the exact object: the
exact solution of the certificate's linear system carries the Bareiss
pivot determinant of the 135-pivot system in its denominators.  The Q
artifact records the `y_num_sha256` of the exactified solution it was
assembled from, which equals the value committed in stage 0 of
`transport-closure-exact-2026-06-12.json` — so the stored Q is
byte-bound to the committed certificate run.

What the verifier proves, all in exact arithmetic
(`fractions.Fraction` + arbitrary-precision integers):

1. **[A] Well-formedness** of the stored Q (field, basis order, index
   ranges, no duplicates, positive denominator).
2. **[B] The identity, by full symbolic expansion — not sampling.**
   Both `ztilde(v)^T Q ztilde(v)` and `G_hom(v) |v|^4` are expanded
   coefficient-by-coefficient on the monomial basis
   `v^alpha conj(v)^beta` (`alpha`, `beta` degree-4 multi-indices);
   since these monomials are linearly independent functions on C^6,
   coefficient equality is *equivalent* to the polynomial identity.
   This is a complete check; it does not rely on the transport lemma,
   the 432-element group, or the 82-point determining set.
3. **[C] PSD of Q on the complement of its 71-dim kernel:**
   `Q k = 0` exactly for the 71 stored kernel columns; `S = W^T Q W`
   exactly symmetric with strictly positive diagonal and strict
   diagonal dominance, every comparison decided by exact sign
   certification of `a + b*sqrt2 + c*sqrt3 + d*sqrt6` via integer
   interval enclosures (`math.isqrt`, refined until strict);
   `det[W|K] != 0` modulo an explicit prime embedding of
   Q(sqrt2,sqrt3,sqrt5) — a nonzero residue certifies invertibility
   over R.  Hence every `x = W a + K b` has
   `x^T Q x = a^T S a >= 0`.

Together: `G_hom(v)|v|^4 = ztilde(v)^T Q ztilde(v) >= 0` for every `v`,
i.e. `sum_j (|<w_j,v>|^2 - |v|^2/6)^2 >= (4-sqrt6)/40 |v|^4`, the wall.

```sh
python3 verify_global_certificate.py     # stdlib only, ~2.5 min, exit 0 = PASS
```

It prints PASS/FAIL per check, the exact worst Gershgorin margin (with
a certified rational lower bound for margin/diagonal), and total
runtime; measured 150 s / 0.9 GB peak RSS (CPython 3.11, single core).
Note the verifier's worst margin/diagonal ratio is its own exact metric
for its own congruence block W and is not numerically comparable to the
`worst_margin_relative_to_diag` float reported by the pipeline's stage 7
(different W, different normalization); both certify the same strict
dominance.

## License

Code (`python/`, `tests/`, `lean/`): Apache License 2.0 — see `LICENSE`
and the SPDX headers in each source file. Documents (`docs/`):
CC BY 4.0. Evidence JSONs are program output and carry no separate
license.
