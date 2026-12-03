# Design Specification: Zero-Float Certified Cover for Complex MUB(6) (`mub_n6_cover` + `MUBN6Full`)

**Branch:** `codex/mub-wave-b-zero-float-n6-cover` (base `origin/codex/mub-derivations-monograph` @ `3e315d2c061d42d55333759564ad58db2520adf6`)  
**Scope:** Standalone zero-float 256-bit integer/rational interval engine (`code/rust/math/mub_n6_cover/`) paired with an isolated Mathlib-enabled Lean 4 smoke test (`fm/lean/MUBN6Full/`).

---

## 1. Strategic Route Comparison & Selection of Spine B

Three independent computer-assisted approaches to complex $N(6) = 3$ and MUB(6) triplet classification are documented in this repository, alongside existing Rust and Lean 4 assets:

| Dimension / Metric | Route 1a: CWT Triple Classification (`arXiv:2611.06917v1`) | Route 1b: CWT Direct Quartet Exclusion (`arXiv:2611.06917v1` §III.2, §V.3, SM §2c–2d) | Route 2: Jaswal Clock-Descent (`Zenodo 23991331 / 23991125`) | Route 3: OpenAI Entry 266 & Repo Assets (`OAI.MUB6`, `DitaTorus`, `omega_mub_math`) |
|---|---|---|---|---|
| **Parameterization dimension** | 4D seed phases $\theta \in \Omega = \{R(\theta)>0\} \subset \mathbb{T}^4$ + $F_6$ 4D chart | 4D seed phases $\theta \in \Omega$ + single $F_6$ phase ball $\|Q - Q(F_6)\|_F \le 7/40$ + 5D ray cover | 30/36D dephased horizontal matrix phases | 9D horizontal cover (`binary64`, 249,878 centers) + two-basis stage; `DitaTorus` checks 6 discrete triples |
| **Cover / cell count** | 2,775 seed ellipsoids + 117,391 boundary caps + 383,829 Fourier-shell cells (3.29 GB external trees) | 2,775 seed ellipsoids + 117,391 boundary caps + 1 ball at $F_6$ (no 383,829-cell shell) | 8,630 records ($r=0.016$ cycles) $\to$ 1,565 survivors ($978$ two-circulant + $30$ $D$-sinks + $483$ $k_5$ + $74$ $k_6$) | `DitaTorus`: 6 discrete seeds (`f0_8`, `f8_0`, `f16_16`, `f0_16`, `f8_8`, `f16_0`), $\pm 1/1000$ entrywise boxes |
| **Arithmetic / trust basis** | Arb ball arithmetic / Julia + Lean formalization | Arb / Julia + Lean cover at $F_6$ | Floating-point + interval / Krawczyk + directed graph | OpenAI: `binary64` + Lean `v4.34.1` (`Attainable n → n ≤ 5`); `omega_mub_math`: zero-float `I256` ($S=10^{55}$) |
| **Local repo payload** | Summary ledgers only (`balls.tsv`, `seed-summary.json`, `fourier-shell.json`) | Dissected formulas in `cardenes_wuttig_tindall/3_paper.md` | ID lists only (`jaswal-assembly-lists.zip`) | Full source in `fm/lean/math/`, `fm/lean/MUB/`, `code/rust/math/mub/` |

### Why Spine B Is Selected

A single-run attempt to re-verify 3.29 GB of external 4D seed-tree tarballs or 8,630 30D horizontal records would either block on absent external binary archives or risk an all-or-nothing frontier. **Spine B** orders the work into three phased, independently verifiable Theorem Slices, with the following proposed targets. B0+B1 implements arithmetic, partition and supplied-label checks. The full-domain exclusions below remain open:

1. **Theorem Slice 1 — Full Fourier–Diţă 2-Torus $\Omega_{\mathrm{FT}}$ + Positive-Radius Tubular Collar (Direct Quartet Exclusion):**
   - Parameterizes the entire 2-parameter Fourier–Diţă family $F^T(\alpha, \beta)$ on the compact fundamental triangle $\Omega_{\mathrm{FT}} \subset \mathbb{T}^2$, transports across all of $\mathbb{T}^2$ under explicit `Terms` (Section 3), and encloses a positive-radius entrywise $L^\infty$ tubular collar $\mathcal{H}(B, \varepsilon)$ around the entire continuous 2D manifold.
   - Certifies **direct quartet exclusion** (5D standard-flat ray cover + label clustering + 12-label bipartite 6-clique check), generalizing `fm/lean/math/DitaTorus.lean` from 6 discrete triple centers to the full continuous 2-torus pair family and its collar.
2. **Theorem Slice 2 — $F_6$ $7/40$ Phase Ball, Tao $T_6$ Krawczyk Isolation, 3rd-Basis Exclusion, and 400-Corner $R$-Invariant:**
   - **Exact 400-corner $R$-invariant in $\mathbb{Z}[\omega]$:** Certifies that all $\binom{6}{3}^2 = 400$ $3\times 3$ submatrices of $F_6$ have $R = 0$, whereas Tao's matrix $T_6$ has $40$ corners with $R = 0$ and $360$ corners with $R = 243$, separating $[T_6]$ from $[F_6]$ and placing $T_6$ in the strict-corner locus.
   - **Tao $T_6$ Krawczyk isolation ($r_{\mathrm{iso}} > 0$):** Runs zero-float 256-bit Krawczyk contraction on the 25 dephased Hadamard phase equations $\Phi(q_0 + \delta) = 0$ around $T_6$, certifying a strict positive isolation radius in $U(6)$.
   - **Tao $T_6$ 3rd-basis exclusion:** Runs 5D ray cover + 6-clique orthogonality exclusion over $\mathcal{H}(T_6, \varepsilon_{\mathrm{Tao}})$, certifying that $\{I_6, H/\sqrt{6}\}$ admits no 3rd MUB for any $H$ in the Tao collar.
   - **$F_6$ $7/40$ phase-ball quartet exclusion:** Certifies direct quartet exclusion over $\|Q - Q(F_6)\|_F \le 7/40$ (covering CWT's $0.1636$ Fourier chart without needing the 383,829-cell triple-classification shell).
3. **Theorem Slice 3 — Adaptive 4D Strict-Seed Cover over $\{R(\theta) > 0\} \subset [0, 1]^4$ + Local `evidence/` Verifier:**
   - Evaluates CWT's four-phase reconstruction $H_+(\theta)$ (Eqs. (12)–(26)) in outward-rounded 256-bit intervals on $[0, 1]^4$ (cycles $\theta_i / (2\pi)$), excluding boxes with $R(\theta) < 0$ and certifying direct quartet exclusion on strict interior boxes ($R(\theta) > 0$, $g(\theta) > 0$, $P_j \neq 0$), logging exact covered 4D measure and the remaining $R \approx 0$ boundary frontier in `FRONTIER_LEDGER.md`.
   - Provides a deterministic zero-float SHA-256 and invariant checker for the four local files under `experiments/product_paper_ripper/mub6_classification/evidence/`.

### Standalone Rust Architecture & Windows Decoupling

Inspecting `code/rust/math/mub/` (`omega_mub_math`) shows that `lib.rs` unconditionally compiles `pub(crate) mod archive_io;`, and `archive_io.rs:17` unconditionally imports `std::os::unix::fs::FileExt`. To compile natively on both Windows and Linux from Day 1 without touching `code/rust/Cargo.toml`, `code/rust/Cargo.lock`, or `code/rust/math/mub/*` (which belong to PR #848), `code/rust/math/mub_n6_cover/` is structured as an independent Cargo package outside the workspace, vendoring the pure-integer `U256`, `I256`, `I384`, `ScaleR` ($S = 10^{55}$), `ScaleZ`, Knuth Algorithm D `div_rem_limbs`, `isqrt_u512`, `BigR`/`BigZ`, and Machin $\pi$ + alternating Taylor `trigbox` primitives directly from `family_bounds/{fixed_int.rs, gram.rs, minimum.rs}`. Zero `f32`/`f64` tokens and zero `std::os::unix` imports are permitted anywhere in `mub_n6_cover`.

---

## 2. The 2-vs-3-vs-4 Basis Distinction

A strict separation between pairs, triples, and quartets is essential so Slice 1 makes no false mathematical claim:

1. **Every Fourier–Diţă pair extends to a 3rd MUB:**
   - By Jaswal Proposition 2.6 and Theorem 2.8 (`jaswal/3_paper.md:645-760`), for **every** $(x, y) \in \mathbb{T}^2$, every common unbiased vector $v$ of $\{I_6, F^T(x, y)/\sqrt{6}\}$ generates a 3rd orthonormal MUB via the Kramers construction $\{Z^q v, Z^q J v : q \in \mathbb{Z}_3\}$, where $Z = \operatorname{diag}(1, \omega, \omega^2, 1, \omega, \omega^2)$ and $J(p; r) = (E\bar{r}; -E\bar{p})$.
   - Outside the 12 $F_6$-points $\Lambda / 2\pi\mathbb{Z}^2$, every 3rd MUB of $\{I_6, F^T(x, y)/\sqrt{6}\}$ is a Kramers basis; at the 12 $F_6$-points there are 48 common unbiased lines and 16 third bases (2 equivalent to the isolated triple $T_0$/$T_3$, 14 in the continuous family). Additionally, `code/rust/sciences/physics/quantum_physics/mub/native/mub6_f6_chart.rs` confirms $F_6(x, y)$ is internally non-MU, so a 3rd basis comes from outside the family.
   - Therefore, **3rd-basis exclusion fails on $\{I_6, F^T(\alpha, \beta)/\sqrt{6}\}$**, and Slice 1 **must not** attempt to exclude a single 3rd unbiased vector.
2. **What `fm/lean/math/DitaTorus.lean` actually checks (6 discrete triples):**
   - Inspection of `fm/lean/math/DitaTorus.lean:65-109`, `DitaTorus/Seeds.lean:8-48`, and `DitaTorus/Boxes.lean:44-53` confirms that `Seed` enumerates **6 discrete 3-basis triples** (`f0_8`, `f8_0`, `f16_16`, `f0_16`, `f8_8`, `f16_0`), each given as 12 matrix columns $(F_6, Y_2 \otimes Q_a)$ under $\pm 1/1000$ entrywise Cartesian perturbation (`Neighborhood s r w b`), excluding a single 4th vector (`¬ OverlapBand (dot (c j) v).normSq` with $|p - 1/6| \le 1/40000$).
   - Thus `DitaTorus.lean` does **not** cover the continuous 2-torus of pairs $\{I_6, F^T(\alpha, \beta)/\sqrt{6}\}$.
3. **Why Slice 1 uses Direct Quartet Exclusion (+ optional `family_bounds` linkage):**
   - For a pair $\{I_6, H/\sqrt{6}\}$ with $H \in \mathcal{H}(B, \varepsilon)$, a 4-MUB quartet $\{I_6, H/\sqrt{6}, B_3/\sqrt{6}, B_4/\sqrt{6}\}$ requires two complete orthonormal bases $B_3, B_4$ of standard-flat vectors ($v_j = e^{2\pi i \phi_j}/\sqrt{6}$, $\phi_1 = 0$) that are all unbiased to $H/\sqrt{6}$ and mutually unbiased between $B_3$ and $B_4$.
   - Partitioning all surviving 5D phase boxes $(\phi_2, \dots, \phi_6) \in [0, 1]^5$ into labels $L_1, \dots, L_m$ small enough that no single label can contain two orthogonal ($|\langle u, w\rangle|^2 = 0$) or two unbiased ($|\langle u, w\rangle|^2 = 1/6$) vectors reduces 4-MUB extendibility to finding two 6-cliques $(C_1, C_2)$ in the orthogonality graph ($0 \in |\langle L_p, L_q\rangle|^2$) such that all 36 cross-edges $(p, q) \in C_1 \times C_2$ lie in the unbiasedness graph ($1/6 \in |\langle L_p, L_q\rangle|^2$). Certifying **zero such 12-label bipartite 6-cliques** excludes all 4-MUB extensions directly for every $H \in \mathcal{H}(B, \varepsilon)$, without requiring 3rd-basis classification.
   - Separately, triple-level strong unextendibility links to `code/rust/math/mub/family_bounds` ($E_- > 0.17079113398914560 > 1/6$ for the continuous 2-parameter family) and `isolated_wall` ($C_* = (24 - \sqrt{6})/120 > 1/6$ for the isolated Fourier triple).

---

## 3. Parameterization & Symmetry Transport `Terms` for $\Omega_{\mathrm{FT}}$

### 3.1 Exact Parameterization

In $6\times 6$ unnormalized Hadamard form ($|H_{jk}| = 1$, $H^* H = 6I_6$), the Fourier–Diţă family is parameterized by angles $(\alpha, \beta) \in [0, 2\pi)^2$ (or cycles $(a, b) = (\alpha/(2\pi), \beta/(2\pi)) \in [0, 1)^2$):

$$F^T(\alpha, \beta) = \begin{pmatrix} F_3 & E(\alpha, \beta) F_3 \\ F_3 & -E(\alpha, \beta) F_3 \end{pmatrix}, \qquad E(\alpha, \beta) = \operatorname{diag}(1, e^{i\alpha}, e^{i\beta}), \qquad (F_3)_{jk} = e^{2\pi i j k / 3} \;\;(j,k \in \{0,1,2\}).$$

Two convention equivalences recorded in `jaswal/3_paper.md:121-137, 484, 1076-1080` are preserved explicitly:
- Replacing $F_3 = (\omega^{jk})$ with $(\omega^{-jk})$ is unitary equivalence by column permutation $k \mapsto -k \pmod 3$.
- The Chinese Remainder permutation $n \mapsto 3(n \bmod 2) + (n \bmod 3)$ maps the standard $F(a, b)$ coordinates of Jaming et al. to $F^T(e^{2\pi i a}, e^{2\pi i b})$.

### 3.2 Fundamental Triangle $\Omega_{\mathrm{FT}}$ (Jaswal Lemma B.5)

Under the affine symmetry group $W$ generated by lattice translations $\Lambda = \mathbb{Z}(\pi, 0) + \mathbb{Z}(-\pi/3, \pi/3)$ (equivalently $(\pi, 0), (0, \pi), (2\pi/3, -2\pi/3)$) and the order-12 dihedral linear action generated by $(\alpha, \beta) \mapsto (\beta, \alpha)$, $(-\alpha, \beta - \alpha)$, and $(-\alpha, -\beta)$, every $(\alpha, \beta) \in \mathbb{R}^2$ maps into the closed fundamental triangle:

$$\Omega_{\mathrm{FT}} = \bigl\{(\alpha, \beta) \in \mathbb{R}^2 : \alpha \le 0,\; \alpha + \beta \ge 0,\; \beta - \alpha \le \tfrac{\pi}{3}\bigr\},$$

with vertices $(0, 0)$ ($F_6$-point), $(0, \pi/3)$ ($D$-point), and $(-\pi/6, \pi/6)$, satisfying $\Omega_{\mathrm{FT}} \cap \Lambda = \{(0, 0)\}$ and area $1/144$ of $[0, 2\pi)^2$. In rational cycles $(a, b) = (\alpha/(2\pi), \beta/(2\pi))$, $\Omega_{\mathrm{FT}}$ lies inside the compact rectangle $[-1/12, 0] \times [0, 1/6]$ defined by $a \le 0$, $a + b \ge 0$, $b - a \le 1/6$.

### 3.3 Symmetry Transport `Terms` (`holds_on`)

The conclusion "$\{I_6, F^T(\alpha, \beta)/\sqrt{6}\}$ admits no 4-MUB quartet for all $(\alpha, \beta) \in \mathbb{T}^2$" holds **on the following `Terms`** linking $\Omega_{\mathrm{FT}}$ (and its collar) to all of $\mathbb{T}^2$:

1. **Unitary equivalences preserve 4-MUB extendibility:** Left and right multiplication by permutation matrices and diagonal unitaries $H \mapsto P_L D_L H D_R P_R$ maps $\{I_6, H/\sqrt{6}, B_3/\sqrt{6}, B_4/\sqrt{6}\}$ to $\{I_6, (P_L D_L H D_R P_R)/\sqrt{6}, (P_L D_L B_3)/\sqrt{6}, (P_L D_L B_4)/\sqrt{6}\}$, preserving orthonormality and all pairwise modulus-squared overlaps $|\langle u, w\rangle|^2$. This covers all $\Lambda$-translations and the linear symmetries $(\alpha, \beta) \mapsto (\beta, \alpha)$ and $(-\alpha, \beta - \alpha)$.
2. **Antiunitary conjugation preserves 4-MUB extendibility:** Entrywise complex conjugation $H \mapsto \bar{H}$ maps any quartet $\{I_6, H/\sqrt{6}, B_3/\sqrt{6}, B_4/\sqrt{6}\}$ to $\{I_6, \bar{H}/\sqrt{6}, \bar{B}_3/\sqrt{6}, \bar{B}_4/\sqrt{6}\}$ because $|\langle \bar{u}, \bar{w}\rangle|^2 = |\overline{\langle u, w\rangle}|^2 = |\langle u, w\rangle|^2$. This covers $(\alpha, \beta) \mapsto (-\alpha, -\beta)$ in Lemma B.5.
3. **Transposition symmetry (when swapping basis roles, CWT SM Prop S.6):** Replacing $H \mapsto H^T$ corresponds to exchanging the pair $\{I_6, H/\sqrt{6}\}$ via left multiplication by $H^*/\sqrt{6}$ followed by complex conjugation on vectors (since $(H/\sqrt{6})^* I_6 = H^*/\sqrt{6} = \overline{H^T}/\sqrt{6}$). In particular, $W$-equivalence in Lemma B.5 requires only permutations, diagonal unitaries, and entrywise conjugation on $F^T(\alpha, \beta)$; general transposition is additionally recorded for Slice 3 symmetry reductions.
4. **Collar symmetry `holds_on` requirement:** Because $W$-generators in Lemma B.5 permute rows/columns, multiply rows/columns by unit-modulus scalars, and conjugate entrywise, each generator acts isometrically on the entrywise $L^\infty$ perturbation radius when expressed in uniform phase or real/imaginary box norm (permutation and conjugation preserve $\max_{j,k} \max(|\Delta \operatorname{Re}_{jk}|, |\Delta \operatorname{Im}_{jk}|)$, whereas non-axis-aligned unit-modulus scalar multiplication rotates $(\operatorname{Re}, \operatorname{Im})$ by angle $\theta$ and stretches an axis-aligned $[-\varepsilon, \varepsilon]^2$ box by at most $\sqrt{2}$). Therefore, to transport a tubular collar of radius $\varepsilon_{\mathrm{target}}$ from $\Omega_{\mathrm{FT}}$ to all of $\mathbb{T}^2$, the certified box collar radius $\varepsilon_{\mathrm{cert}}$ on $\Omega_{\mathrm{FT}}$ must satisfy $\varepsilon_{\mathrm{cert}} \ge \sqrt{2}\,\varepsilon_{\mathrm{target}}$ (or be expressed directly as an $L^\infty$ phase-plus-modulus ball invariant under $U(1)$ rotation).

---

## 4. Local Evidence Schema Gap & Provenance Verification

Direct inspection of `experiments/product_paper_ripper/mub6_classification/evidence/` and `8_checks.py` establishes an exact boundary on what can be verified from local repository files alone:

| Local File | Size (bytes) | Schema & Contents | What Is Verified Locally | Schema Gap (External Assets) |
|---|---|---|---|---|
| `balls.tsv` | 299,252 | 2,776 lines: header + rows `0..2774` (`ball`, `verdict`, `scope`, `native_leaves`, `normal_form_leaves`, `outside`, `deepest_level`, `certificate_bytes`, `search_core_hours`, `check_core_hours`, `check_wall_seconds`, `certificate_sha256`) | All 2,775 IDs `0..2774` present, all `CLOSED`, 4 `minimum-transition` IDs (`1035, 1217, 1622, 2705`), `2373` whole-ball + `402` tree splits, 64-hex SHA-256 format, total `3,288,709,120` bytes | **No** seed coordinates $\theta^{(j)}$, **no** ellipsoid matrices $M_j$, **no** radii $r_j$, **no** enclosures $(P, U, n)$ (live in external release `tc-verification-2026-11-04`) |
| `seed-summary.json` | 1,938 | Summary totals (`balls: 2775`, `closed: 2775`, `trees.balls: 402`, `whole_ball_native.balls: 2373`, `minimum_transition`, top-10 slowest) | Cross-check consistency against `balls.tsv` and SHA-256 digest in `2_dag.json` | Summary receipt only |
| `fourier-shell.json` | 1,673 | Replay receipt (`plan7.json`, `nodes: 505713`, `OUTSIDE: 90005`, `CORE: 272`, `SHELL: 383829`, `original_radius_hex: "0x1.0a3d70a3d70a4p-3"`, `core_status: "CERTIFIED"`) | `shell_required == shell_tested == shell_closed == 383829`, zero unresolved/untested cells, SHA-256 digest | **No** cell coordinates or shell rows (`fourier-shell-rows.tar` lives in external release `tc-certificates-2026-11-03`) |
| `jaswal-assembly-lists.zip` | 7,235 | 9 ASCII integer ID files (`L_g13.txt` 1,194; `L016.txt` 371; `final_2c.txt` 714; `new016_2c.txt` 264; `S1.txt` 3; `S2.txt` 26; `S3.txt` 1; `k5_records.txt` 483; `k6_records.txt` 74) | Exact disjoint partition of 1,565 survivor IDs in `0..8629`, index splits `< 5934 <=`, SHA-256 digest | **No** 30D matrix phase centers or radii (live in external Zenodo `23991125`) |

**Design consequence:** `mub_n6_cover` generates all primary mathematical cover certificates **self-contained from exact algebraic and trigonometric equations** (Slices 1, 2, and 3) rather than depending on absent 3.29 GB external tarballs, while providing a deterministic Rust verifier for the four local `evidence/` SHA-256 digests and structural invariants.

---

## 5. `ExactCoverTreeV1` Certificate Schema & Lean 4 Reflection Boundary

### 5.1 `ExactCoverTreeV1` JSON Schema

All rational numbers are serialized as exact reduced integer pairs `{"num": "<int>", "den": "<pos_int>"}` (`den > 0`, `gcd(|num|, den) = 1`) so that Lean 4 parses/reflects exact `ℚ` values with zero decimal or binary floating-point conversion:

```json
{
  "schema": "ExactCoverTreeV1",
  "dimension": 2,
  "domain": [
    { "lo_num": "-1", "lo_den": "12", "hi_num": "0", "hi_den": "1" },
    { "lo_num": "0", "lo_den": "1", "hi_num": "1", "hi_den": "6" }
  ],
  "min_margin": { "num": "1", "den": "1000000" },
  "tree": {
    "Split": {
      "dim": 0,
      "cut_num": "-1",
      "cut_den": "24",
      "left": {
        "Leaf": {
          "box_bounds": [
            { "lo_num": "-1", "lo_den": "12", "hi_num": "-1", "hi_den": "24" },
            { "lo_num": "0", "lo_den": "1", "hi_num": "1", "hi_den": "6" }
          ],
          "tag": "QuartetBipartiteCliqueExclusion",
          "margin": { "num": "1", "den": "500000" },
          "witness": {
            "kind": "Bipartite6Clique",
            "label_count": 48,
            "max_clique_pair_tested": true,
            "ray_cover_leaf_count": 1240
          }
        }
      },
      "right": { "..." : "..." }
    }
  },
  "leaf_count": 2,
  "sha256_manifest": "<64-char lowercase hex>"
}
```

#### What the Rust receipt checks

The `PartitionAndSuppliedWitnessData` receipt records an exact partition of the given domain. Its minimum is taken from the declared leaf margins. A residual summary supplies text. For a clique witness the checker recomputes pairwise interval overlap and searches the graph on the supplied labels. The ray-cover leaf count is a declaration. A parameter-box exclusion still requires a replay covering every candidate ray for that box and deriving the stated residual margin or the complete list of surviving labels.

1. **Domain & dimension match:** `domain.len() == dimension > 0`, and every interval satisfies `lo < hi` (`lo_num * hi_den < hi_num * lo_den`, `den > 0`).
2. **Exact split gluing (zero gaps, zero overlaps):** Every `Split { dim, cut, left, right }` satisfies `dim < dimension`, `lo[dim] < cut < hi[dim]` strictly, `left` has exact bounding box with `hi[dim] = cut`, and `right` has exact bounding box with `lo[dim] = cut`.
3. **Volume conservation & pairwise interior disjointness:** Checked independently over the flattened leaf list (`sum(vol(leaf)) == vol(domain)` in exact `BigRational`, plus pairwise disjoint interiors).
4. **Strict positive margin:** Every `Leaf` satisfies `margin > 0` (`num > 0`, `den > 0`) and `margin >= min_margin > 0`. Boundary equality (`margin == 0`) is rejected.
5. **Witness format and manifest:** Every `Leaf` carries a recognized witness tag (`OverlapGap`, `HadamardOrthogonalityDefect`, `QuartetBipartiteCliqueExclusion`, `NoThirdBasis6Clique`, `KrawczykContraction`, `StrictSeedNegativeR`, `TriangleExterior`), zero empty leaf lists are accepted, and `sha256_manifest` commits deterministically to the canonical header, domain, margins, and pre-order leaf sequence.
6. **Adversarial mutation suite:** Every certificate loader/verifier ships negative tests mutating a margin to `0`, dropping a leaf, shifting a split coordinate out of `(lo, hi)`, overflowing parent bounds, and altering a witness tag/column, asserting each mutation fails closed.

### 5.2 Planned Lean 4 Reflection Kernel (`fm/lean/MUBN6Full/`)

`fm/lean/MUBN6Full/` is an isolated Lake package on `leanprover/lean4:v4.34.1` pinning **only** `mathlib4` @ `d13f23b723b8a846827a245b89c10fc7d3f11612` (`autoImplicit = false`, zero edits to root `lakefile.toml`, `fm/lean/MUB/*`, or `fm/lean/math/*`):

At B0+B1, the package proves only `Complex.normSq (1 : ℂ) = 1` by simplification. The following modules and their theorems are planned.

1. **`MUBN6Full/Model.lean`:** Defines `IsMUBFamily`, `Attainable`, `MatrixMUBFamily`, establishes `attainable_iff` (matching `MUB.OpenAIBridge`), and constructs **`attainable_three : Attainable 3`** ($N(6) \ge 3$) via the tensor product of qubit and qutrit MUB triples with zero `sorryAx`.
2. **`MUBN6Full/IntervalSoundness.lean`:** Defines `RatInterval` (`lo ≤ hi : ℚ`) and `ComplexRatBox`, establishes soundness of interval arithmetic against `ℝ` and `ℂ`, establishes certified rational Taylor polynomial enclosures for $\cos(2\pi\theta)$ and $\sin(2\pi\theta)$ with explicit rational remainder bounds, and establishes strict box-exclusion soundness ($U < 1/6 \lor 1/6 < L \implies |\langle h_j, v\rangle|^2 \neq 1/6$).
3. **`MUBN6Full/CoverTreeSoundness.lean`:** Defines inductive `CoverTree` matching `ExactCoverTreeV1`, establishes zero-gap topological gluing (`checkTree B tree = true → ∀ x ∈ B, ... → False`), and establishes soundness of the 12-label bipartite 6-clique quartet-exclusion check (and 6-clique 3rd-basis exclusion check).
4. **`MUBN6Full/ReflectedSlices.lean`:** Uses **pure Lean kernel reduction (`decide` — NEVER `native_decide`)** to kernel-check emitted exact rational `ExactCoverTreeV1` certificate slices from `fm/lean/MUBN6Full/certs/`, paired with a `#print axioms` census confirming dependencies strictly within `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms).

**Planned reflection.** Each future reflected slice needs a kernel-checked theorem linking its data to the MUB statement and a printed axiom census. Rust partition receipts and local graph results alone leave this obligation open.
