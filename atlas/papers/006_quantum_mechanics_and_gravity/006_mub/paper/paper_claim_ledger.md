# MUB paper claim ledger

**AuthorityEffect:** None.  
**Edition:** 5 December 2026 (30 claims, `MUB-01`–`MUB-30`)

The claim identifiers below track every principal theorem, exact replay, countermodel, and open obligation in the [unified 7-part monograph](paper.md). **Replayed** names a performed deterministic computation. **Kernel-checked** names a Lean `v4.33.0` declaration audited via `#print axioms` / `Lean.collectAxioms`. **Supplied** identifies an input from an external proof on its stated `Terms`. **Open** identifies work remaining for this program. Scope framing across the 20 active core-only `MUB.*` Lean roots (`538` public / `625` declared / `1,950` kernel `thmInfo`) and the zero-float Rust certifiers (`omega_mub_math`): this estate provides **exact Rust verification of the matrices and bounds, together with Lean proofs of the stated algebraic and scalar implications**. Authorship and verbatim licensing are detailed in [`attribution_and_licenses.md`](../attribution_and_licenses.md); version history lives in [`paper/paper_change_log.md`](paper_change_log.md).

## Contribution register

| Claim | Origin of the result | Contribution of this working edition |
| --- | --- | --- |
| `MUB-01`, `MUB-02` | **Noah Erlwein** (Invariant Systems) supplied the June isolated $T_0$ wall, attaining witness, and December continuous-family extrema, corrected $T_1$ center certificate, and equality-ray counts (`0_`, `2_`). | Zero-float native Rust recovery (`isolated_wall.rs`, `published_ratios.rs`, `isolated_locus.rs`, `center_locus.rs`, `t1_center_gram.rs`, `family_bounds.rs`) + conditional core-only Lean bridges (`IsolatedWall`, `IsolatedLocus`, `CenterLocus`, `CenterGramBridge`). [Port provenance](code/docs/omega-comparison-provenance.md) · [December verification](../manuscripts/one-equator-three-axes/1_README.md) |
| `MUB-03`, `MUB-06` | **Manvir Jaswal** and, independently, **Mateo Cárdenes Wuttig & Joseph Tindall** supply the complex triplet classifications; CWT supply the 800-corner `R`-invariant. | The authors’ verifier closes seed 2312 and rejects its undersized leaf. Dissections verify survivor/seed partitions (`8_checks.py`); M3/M4 add zero-float `exceptional_corners.rs` and `MUB.ExceptionalCorners` (33 public thms, including bridge $F^T(e^{i\pi/3},1)$ and §5 `OWE-4825` 225 cross-ratio $\mathbb Z/24\mathbb Z$ spectra). [Evidence](../classification/1_README.md) |
| `MUB-04` | **Noah Erlwein** supplies the floor $E_-$. The calibrated fourth-ray exclusion identity and exact rational threshold `8023514353/117187500000000` appear in this Omega synthesis. | Exact Rust (`agreement.rs`) and core-only Lean (`MUB.AgreementMargin`, 3 public thms) verify the conditional rational margin. |
| `MUB-05` | **Manvir Jaswal** (pp. 58–59, Ref. 8) explicitly credits **Jeremy H. Carroll** (`eb88d089`, 18 Oct 2026) for Prop. 9.12(b) all-permutations two-circulant pairing alongside an earlier identity-permutation case. | Omega links the preserved proof to `Tfqm.SzollosiLaurentPairing` and extends it in M3 via `two_circulant.rs` (80-case symbolic + `i128` odd-dilation) and `MUB.TwoCirculant` (20 public thms, universal odd $m$ + Remark 9.13 $3 \mid m$ countermodels). [Jaswal, p. 58](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58) |
| `MUB-07` | **Noah Erlwein** supplies the $\mathbb H^6$ quartet, v1.3 `QuaternionicMUB6.lean` (`7c1206f1...`), and December `fixed-pair`, `regular`, `pairs`, `circles` obstructions. | Preserves `QuaternionicMUB6.lean` byte-identically; adds zero-float `quaternionic_quartet.rs`, full zero-float `quaternionic_obstructions/` replay, `MUB.QuaternionicObstructions` (47 public thms), Target B2 closed intervals, and 40,922-interval full-circle cover (`MUB-17`). |
| `MUB-08` | **Noah Erlwein** / Invariant Systems supplied the $d=10$ baseline; **Jeremy H. Carroll** authored the 460-digit extension, 177-box $T_0$ cover, and antiunitary Clifford stabilizer correction (`1_`). | M3 consolidates `d10-summary` (`1.0724e-488` live / `4.6721e-462` archived) and formalizes `MUB.DimensionTenStabilizer` (83 public thms) with explicit `global_optimum_status = "OPEN"`. [Package credit](../verification/kits/d10-upgrade/CITATION.md) |
| `MUB-09`, `MUB-10` | **Jeremy H. Carroll’s** `manuscripts/mub6/` archive, TFQM, Anomalon, and `DER-16572` six-seed `DitaTorus` theorem; **OpenAI** supplies Entry 266/179 external theorems on declared terms. | Preserves `R6`/`R7` & 6 legacy receipts strictly as `NOT_A_CERTIFICATE`; F11 issues fresh `replay.omega-mub.2026-12-03.json` (68/68 SHA-256s, 12/12 covers, `min_gap_ticks >= 25,458,170`). [System inventory](../provenance/system_inventory.md) |
| `MUB-11` | **OpenAI** supplies the general Hadamard two-cube-value theorem (`CubeFibers.lean`). | Omega supplies the sixth-root specialization and exact 462-histogram census in `cube_fibers.rs` and `MUB.CubeFibers` (4 public thms). |
| `MUB-12` | **Jeremy H. Carroll** (Omega native campaign) supplies the fixed 4-basis candidate quartet (`I`, `F_6`, chirped `F_6`, Tao). | Exact cyclotomic potential `45` vs ideal `36` (defect `9`, above Welch `192/7`) in `frame_potential.rs` and `MUB.FramePotential` (3 public thms, `[]` `#print axioms`). |
| `MUB-13` | **Noah Erlwein** (Invariant Systems Zenodo `20682233` & December Prop. 5.1) supplies the aligned/conditioned product ceilings and uniform-qutrit agreement `2/9`. | Omega replays product ceilings via `mub_invariant_systems product-ceilings` and preserves both ceiling proofs in `1_mub_omega_extension/public-export/docs/`. |
| `MUB-14` | **Noah Erlwein** (Invariant Systems Zenodo `20682233`) supplied the $\mathbb Z_6^2$ Weyl board cap `= 3` and rook defect `≥ 11` (original Lean 4.20.0). | M4 delivers core-only Lean `v4.33.0` [`MUB.WeylHeisenbergD6`](../../fm/lean/Math/MUB/WeylHeisenbergD6.lean) (30 public thms: §1 exact $d=6$ Weyl–Heisenberg over $\mathbb Z[\zeta_6]$ + §2 Apache-2.0 §4(b) derivative crediting Invariant Systems). |
| `MUB-15` | **Noah Erlwein** (Invariant Systems Zenodo `20682233`) supplied the $d=12 \to 24$ Pauli code-sector lift $23(1-f_{24}) = 11(1-f_{12})$. | Preserved with exact evidence packet (`lift-law-lemma-2026-06-12.json`) and explicit out-of-sector open boundary. |
| `MUB-16` | **Noah Erlwein** (`T1-center-proof.zip`, `family-minimum.zip`) + **Jeremy H. Carroll** (M2a Target B1 native zero-float recovery). | Zero-float Bareiss `[30,30,30,8,6,6]`, integer-only conditioning (`σ_916(A) > 1/32`, margin `> 61/64000`), hydrated 184.78 MB `family-minimum.zip` replay (`46.56s`), and conditional `MUB.CenterGramBridge` (20 public thms). |
| `MUB-17` | **Jeremy H. Carroll** (M2b Target B2 & `origin/main` `9d68f8048f` extension of Erlwein’s `v = iu` discrete phase checks). | Certified closed Cayley intervals `[-1/10^6, 1/10^6]` (36/36 Rust↔Lean parity), 5-interval `[-1/200000, 1/200000]`, conservative `[-1/50000000, 1/50000000]`, and 40,922-interval full-circle `East`/`West` compact cover (`circles_compact_cover.rs`). |
| `MUB-18` | **Manvir Jaswal** (Appendix A.2 Exception #3 flagged as lacking a second check) + **Jeremy H. Carroll** (M3 F13). | Independent exact `Cyc24` replay in `jaswal_appendix_a2.rs`: $T_{\mathrm{MW},2} \sim T_1$, 4,320 dephasings, `216/216` cube check, strict `1` vs `3` $F_6$-transition separation. |
| `MUB-19` | **OpenAI** (Entries 266 & 179) + **Jeremy H. Carroll** (M3 F15 finite bridges & constructive $N(6) \ge 3$). | `openai_bridge.rs` + `MUB.OpenAIFiniteBridge` (46 public thms): 20 `taoPerm` bridges, `OWE-3527`, `OWE-4727`, `OWE-4822`, Entry 179 `0/64`, and `OpenAILeanTerms` $n=4,5$ control. |
| `MUB-20` | **Jeremy H. Carroll** (M4 F16 core-only port of historical Mathlib `MubPrimePowerOddCharacteristic.lean`). | `MUB.PrimePowerOddChar` (56 public thms): odd prime-power $q+1$ MUB Weil-sum theorem, $d=3$ ($\mathbb Z[\omega]$) & $d=5$ ($\mathbb Z[\zeta_5]$) witnesses, and `Fin 2` char-2 conclusion countermodels. |
| `MUB-21` | **Jeremy H. Carroll** (M4 F16 core-only migration of small-dimension MUBs & Clifton–Kent). | `MUB.SmallDimensionMUB` (41 public thms): $d=2$ $\mathbb Z[i]$ 3-MUB, Clifton–Kent octahedral $r^2=3>1$, $d=3$ 4-MUB tomography inversion, $d=4$ 15-Pauli isotropic line partition. |
| `MUB-22` | **Jeremy H. Carroll** (M4 F16 core-only universal star-ring Tao Laurent norm). | `MUB.TaoLaurentRing` (35 public thms): `EisensteinStarRing R` norm² `= 9` across all 20 balanced masks, `mask = 0` (`36 ≠ 9`), and scoped scalar `Int` parity identities. |
| `MUB-23` | **Jeremy H. Carroll** (M4 F16 core-only tensor factorization & forced-corner reduction). | `MUB.TensorComposition` (22 public thms) + `MUB.FiniteCornerReduction` (11 public thms, $C E^T + D B^T = 0 \iff D = -C E^T B_{\mathrm{inv}}^T$). |
| `MUB-24` | **Jeremy H. Carroll** (M4 F16 core-only polymorphic gluing & $S(n)$ carrier rigidity). | `MUB.CombinatorialGluing` (18 public thms, zero `opaque`) with `Fin 7` `G1`/`G2` independence countermodels. |
| `MUB-25` | **Jeremy H. Carroll** (M3/M4/`origin/main` cross-verified Rust engines, runtime honesty gate & `mub_n6_cover`). | `representations/mub` 10 zero-float cross-verification suites, `runtime_adapter.rs` (8 suites + strict `Visitor`), and standalone Apache-2.0 `mub_n6_cover` active-tile verifier + the MUBN6Full Mathlib target. |
| MUB-26 | Jeremy H. Carroll's forced region on the Cárdenes Wuttig–Tindall seed enclosures. | Exact overlap floor and whole-seed outside-graph tests on 1912, 1923, 2206, 2312 and 2343. |
| MUB-27 | Carroll's Fourier hitting set and parity obstruction, using Björck rays and Grassl's classification. | Exact overlaps, an eight-ray minimum and qualitative transport to nearby reference bases. |
| MUB-28 | Supplied two-product note for two Fourier–Diţă tiles and its pinned label fixtures. | Ray covers, rational product gaps and a two-product minimum with free shared-label rejection. |
| MUB-29 | Deposited 809-leaf Fourier–Diţă certificate and the independent witness review. | Full Fourier-family gap and indexed selector, with a classification-based complex upper bound. |
| MUB-30 | GLM‑5.3 Flash suggested the attaining product construction. | Sharp direct-product bound and exact replay of its 216 entries. |

This register attributes individual results and replays. Authorship of any future external publication requires explicit consent from the named contributors.

---

## MUB-01 · The isolated complex wall

**Statement** For the fixed direct product triple $T_0 = \{Z_2 \otimes Z_3, X_2 \otimes Q_0, Y_2 \otimes Q_1\}$, the maximum wall score over pure states in $\mathbb C^6$ is $W = (88 + 3\sqrt6)/100$, the minimum independent-copy agreement is $(24 - \sqrt6)/120$, and exactly 72 projective rays attain equality.

**Holds On (Terms)** Normalize a pure state in $\mathbb C^6$, select uniformly among the three named settings of $T_0$, and measure two independent copies in that setting. Comparison class: all pure states in $\mathbb C^6$ modulo phase; cost measure: mean two-copy match probability $C_{T_0}(v)$. For the full global certificate and live modular Macaulay rank recomputation from `Q`, supply the external Zenodo v1.3 archive (`mub6-wall-artifacts-v1.3.zip`, SHA-256 `57fe9a425ce49ac5519b7f460a0dbfd533e40d50541ec15561bfc3e38d177e63`).

**Discharges / Extends** Combines Noah Erlwein’s attaining pure witness over $L_1 = \mathbb Q(\zeta_{24}, \sqrt5)$ (independently checked over `L1` and `Cyc120`), the $441 \times 441$ positive-semidefinite Gram certificate with 370 exact row-ratio bounds (smallest relative margin at zero-based row 23 strictly inside `(9999985/10000000, 9999987/10000000)`), and the December 72-ray equality-locus proof.

The positive-complement replay accepts the v1.5 reader archive containing the same authenticated matrix and witness. One Frobenius bound proves the complement positive definite, all 370 LDLᵀ pivot intervals are positive, and a separate computation recovers the unique minimum row 23. The original global argument also checks the kernel and the invertible basis. [Gram replay](../verification/kits/extremum-audit/gram/README.md) · [Public archive](https://zenodo.org/records/24805044)

**Counterexamples / Excluded Scope**
- `countermodel:` The rank-two mixed state $\rho = (I_2/2) \otimes ee^*$ (with $e$ in the unused qutrit basis $Q_2$, $\operatorname{Tr}(\rho)=1$, $\operatorname{Tr}(\rho^2)=1/2$) gives probability exactly $1/6$ on all 18 $T_0$ outcomes and match rate $1/6 < (24-\sqrt6)/120$.
- `obstructs:` Extending the pure-state agreement floor to arbitrary mixed states or linear convex relaxations.
- *Explicit PR #848 conditional boundaries:* [`IsolatedWall.lean`](../../fm/lean/Math/MUB/IsolatedWall.lean) (40 public thms) proves exact field and finite matrix identities plus the mixed-state $1/6$ countermodel while the global pure-state polynomial wall certificate is checked separately in Rust (`isolated_wall.rs` / `published_ratios.rs`). [`IsolatedLocus.lean`](../../fm/lean/Math/MUB/IsolatedLocus.lean) (18 public thms) proves arithmetic and propagation yielding 72 rays taking degree vanishing, dimension recurrence, evaluation bound, and the 72-ray lower bound as explicit inputs. In [`isolated_locus.rs`](../../code/rust/math/mub/isolated_locus.rs), `verify_isolated_kit_archive` recomputes the 72-ray orbit and compares stored kit ranks (`recomputes_macaulay_ranks_from_q: false`), whereas `certify_q_macaulay_ranks_mod_p`, `verify_isolated_ranks_from_q_file`, and `verify_isolated_ranks_from_v13_zip` are separate independent Macaulay-rank calls (`1104/1176`, `734/735`, `1470/1470` at primes 241 and 1201).

**Lean / Rust / Receipt Pointers** [`isolated_wall.rs`](../../code/rust/math/mub/isolated_wall.rs) · [`published_ratios.rs`](../../code/rust/math/mub/published_ratios.rs) · [`isolated_locus.rs`](../../code/rust/math/mub/isolated_locus.rs) · [`MUB.IsolatedWall`](../../fm/lean/Math/MUB/IsolatedWall.lean) · [`MUB.IsolatedLocus`](../../fm/lean/Math/MUB/IsolatedLocus.lean) · [Native June replay](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md) · [Identical-tree December full replay](../manuscripts/one-equator-three-axes/evidence/full-replay.txt)

## MUB-02 · Family extrema and the center

**Statement** The continuous complex Szöllősi family realizes the interval $[E_-, E_+]$ of Part IV (`0.17079113398914560 < E_- < 0.17079113398914562`, `0.17755863007573567 < E_+ < 0.17755863007573569`). The unique sector endpoint triples have 12 and 24 minimizing rays, and the center $T_1$ ($\alpha = 0$) has floor $(861 - 38\sqrt3)/4554$ with exactly 36 minimizing rays.

**Holds On (Terms)** At each family parameter $\alpha$ in $|\alpha|^4 + 18|\alpha|^2 + 8|\operatorname{Re}(\alpha^3)| \le 27$, minimize two-copy match probability $C_{T(\alpha)}(v)$ over all unit pure states $v \in \mathbb C^6$ modulo phase; then vary $\alpha$ over the closed fundamental sector $0 \le \arg\alpha \le \pi/6$ using marked-root coordinates and root-ordering equivalences.

**Discharges / Extends** Turns the June stationary $T_1$ witness into a sharp all-state optimum (see `MUB-16` for the full native zero-float Bareiss + conditioning recovery of `T1-center-proof.zip` and hydrated `family-minimum.zip` replay) and certifies both continuous-family endpoints (`boundary.zip`, `family-maximum.zip`, `family-minimum.zip`).

**Counterexamples / Excluded Scope**
- `countermodel:` (a) An exact stationary value at one critical ray permits another pure state with a strictly lower score; (b) adding $1009 \times 1033$ to the first eigenbasis coordinate preserves both mod-1009 and mod-1033 rank reports while altering the true char-0 witness (rejected by `check_center_witness.py`); (c) a residual in a left-null direction outside the 916-dimensional jet-kernel image can have arbitrarily small norm yet have no Gram preimage.
- `obstructs:` Promoting stationarity, modular rank checks alone, or small residual norm alone to an exact all-state lower bound without exact coefficient verification and image-conditioning certification.
- *Explicit PR #848 conditional boundary:* [`CenterGramBridge.lean`](../../fm/lean/Math/MUB/CenterGramBridge.lean) (20 public thms) proves scalar conditioning and perturbation propagation preserving margin $> 61/64000$, taking singular-value, inverse, Hermitianization, and eigenvalue-perturbation inequalities as explicit inputs verified in Rust (`t1_center_gram.rs`).

**Lean / Rust / Receipt Pointers** [`t1_center_gram.rs`](../../code/rust/math/mub/t1_center_gram.rs) · [`center_locus.rs`](../../code/rust/math/mub/center_locus.rs) · [`check_center_witness.py`](../../code/rust/math/mub/check_center_witness.py) · [`family_bounds.rs`](../../code/rust/math/mub/family_bounds.rs) · [`MUB.CenterLocus`](../../fm/lean/Math/MUB/CenterLocus.lean) · [`MUB.CenterGramBridge`](../../fm/lean/Math/MUB/CenterGramBridge.lean) · [Center integer replay](../manuscripts/one-equator-three-axes/evidence/center-integer.json) · [14-result review DAG](../manuscripts/one-equator-three-axes/2_dag.json)

## MUB-03 · Exhaustiveness over all complex triples

**Statement** Conditional on either cited exhaustive classification of complex MUB triples in $\mathbb C^6$, the set of all complex agreement floors is $[E_-, E_+] \cup \{(24 - \sqrt6)/120\}$, and every complex triple belongs either to the continuous Szöllősi family or to the isolated $T_0$ class.

**Holds On (Terms)** Equivalence of triples preserves $m(T)$. Either Cárdenes Wuttig–Tindall (`arXiv:2611.06917v1`, Theorem 3(3) and Supplemental Prop. S.7) supply their atlas, branch, and 383,829-leaf Fourier shell certificates, or Jaswal (`zenodo.23991331`, Theorems 1.2 and 9.8) supplies his finite cover, clock criterion, descending graph, and Appendix A.1 execution terms.

**Discharges / Extends** Extends `MUB-01` and `MUB-02` from named families to all complex triples in $\mathbb C^6$ on the stated external classification terms.

The center checks for seed 2312 enclose every entry in the lower-right block of the unitary completion within 2⁻²² of the supplied phase representative at all 16 centers. Changing a corner phase while retaining both oriented sides obstructs identification with that completion. For these labelled sides, the published weighted-defect theorem gives unit modulus of the nine forced entries throughout each cell. [Side-bridge receipt and theorem terms](../verification/kits/seed-2312-fixed-cap/README.md#3-matching-the-actual-two-sides-over-each-child) [Derivation and falsifier](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312/geometry.md#unitary-completion-at-the-centers)

For seed 2312, the recorded tangents supply affine phase predictions on the 16 child balls. A uniform rational contraction in a six-phase tube of radius 1/64 continues all 32 side roots throughout these balls. The exact Jacobian/signature identity preserves the two center orientations. At the original seed center the child tubes enclose the parent roots in their deposited order, identifying both branches on each parent–child intersection. On the reconstructed CWT enclosure terms, the local pattern derivation excludes 192 of the 215 patterns and forces balanced order-three symmetry for every completion in each of the other 23. The eight empty lower child balls force the third normalized seed coordinate of every completion to exceed $2^{-53}$. [Pattern derivation and terms](../verification/kits/seed-2312-fixed-cap/pattern-derivation.md) [Uniform bounds](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312/geometry.md#continuation-of-the-side-roots-across-each-child-ball)

**Counterexamples / Excluded Scope**
- `countermodel:` Exchanging two peripheral columns in the parent phase and tangent matrices preserves its side equations, orientation and whole-ball enclosure but fails the fixed-label overlap. This obstructs branch matching from orientation alone.
- `countermodel:` Replacing one tangent entry by 64 preserves all center equations and breaks the uniform contraction. This obstructs passing from a center completion to a whole-ball side branch using the center receipt alone.
- `countermodel:` (a) A pure cardinality bound $N(6) = 3$ leaves the list of triple equivalence classes and their floor spectrum undetermined; (b) the four restricted minimum-transition seed rows `{1035, 1217, 1622, 2705}` in CWT’s 2,775-row seed table fail on an arbitrary distinguished transition.
- `obstructs:` Inferring the complete floor spectrum from $N(6) = 3$ alone or applying restricted seed rows outside their minimum-transition gauge. Halving one radius in seed 2312 leaves its cell uncovered.

**Lean / Rust / Receipt Pointers** [Two classified routes](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/2_dag.json) · [Independent record checks](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/8_checks.py) (`1,565` Jaswal survivors, `2,775` CWT seeds, `383,829` Fourier shell leaves). The [seed 2312 replay](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/classification/1_README.md#replay-seed-2312) checks 16 leaves. The independent Rust and Python checks cover all 16 cell enclosures, certify 32 oriented side roots at the centers and reject a gap of exactly `1/10^12`. The side-bridge replay checks the labelled branch identifications. The pattern replay includes 91 direct integer row exclusions. Independent construction of the CWT bin, pair and analytic enclosures, the other 401 trees, and the global atlas arguments remain open. [215-pattern receipt](../verification/kits/seed-2312-fixed-cap/pattern-replay.json) [Seed geometry](../../../../atlas/papers/006_quantum_mechanics_and_gravity/006_mub/evidence/ct/b2312/geometry.md)

## MUB-04 · A tolerance for a prospective fourth ray

**Statement** If $C_T(v) \ge L$, $|q_{Bj} - p_{Bj}| \le e$ for all 18 entries, and $L > 1/6 + 6(r + e)^2$, then at least one reported entry satisfies $|q_{Bj} - 1/6| > r$. With $L = 6671528671451/39062500000000$ (lower endpoint of $E_-$), $r = 1/40$, and $e = 1/1000$, the ceiling is $64021/375000$ and the exact strict gap is $8023514353/117187500000000 > 0$. With exact readings, take $e=0$ and $r=13/500=1/40+1/1000$. The same strict gap forces one of the 18 true probabilities to differ from $1/6$ by more than $13/500$.

**Holds On (Terms)** The 18 ideal probabilities $p_{Bj}$ form three normalized rows for the same pure state; the additive per-entry calibration error satisfies $|q_{Bj} - p_{Bj}| \le e$ deterministically; the continuous-family certificate supplies the displayed $L$ on that family. The isolated triple has its own larger exact floor. Universal application of this numerical $L$ to all complex MUB triples also requires exhaustiveness of those strata up to equivalence (C7.2), or another independently verified uniform floor. The conditional implication holds for any individual triple supplied with its own floor.

**Discharges / Extends** Converts any supplied agreement floor $L$ into an exact exclusion radius $r$ on a single prospective fourth unbiased ray (and hence on any fourth orthonormal basis).

**Counterexamples / Excluded Scope**
- `countermodel:` At exact equality $L = 1/6 + 6(r + e)^2$ the strict inequality fails and `agreement.rs` returns `inconclusive`; an experiment with unbounded preparation, sampling, or calibration error violates $|q_{Bj} - p_{Bj}| \le e$.
- `obstructs:` Claiming strict exclusion at zero gap or without an established per-entry error budget.
- `countermodel:` The rotated triple has all 108 internal discrepancies at most $14/591<1/40$, while one unit state has $C_T(v)=37454688212/220178010375<409/2400$.
- `obstructs:` Inferring the required pure-state floor from approximate mutual unbiasedness of the triple. The fourth-basis exclusion at $1/40$ remains open. [Exact counterexample and replay](../notes/approximate_triple_floor_counterexample.md)

**Lean / Rust / Receipt Pointers** [`agreement.rs`](../../code/rust/math/mub/agreement.rs) · [`MUB.AgreementMargin`](../../fm/lean/Math/MUB/AgreementMargin.lean) (3 public thms, `⊆ {propext, Classical.choice, Quot.sound}`) · [Change log commands](paper_change_log.md)

## MUB-05 · Two-circulant cancellation and odd charges

**Statement** For the signed adjoint two-circulant block matrix $M = \begin{pmatrix}A & B \\ B^* & -A^*\end{pmatrix}$ with six independent unit phases in the first rows of $A, B$, the unnormalized balanced character sum $g_M(c)$ cancels identically across all 20 balanced $(3,3)$ masks, both displayed charges, and both orientations $M$ and $M^T$ ($80$ cases). Under integer dilation $z \mapsto z^m$, cancellation holds universally for every odd integer $m$ on $M$, $M^T$, and $F(x,y)$, and for every odd $m$ with $3 \nmid m$ on $F^T(x,y)$.

**Holds On (Terms)** Six independent unit-modulus phases populate the circulant first rows; adjoints invert phases; each column is evaluated with the same ordering of row exponents.

**Discharges / Extends** Reconstructs and extends Jeremy H. Carroll’s October 2026 all-permutations proof of Jaswal Proposition 9.12(b) (`eb88d089`, Jaswal pp. 58–59) to universal odd integer dilation (`∀ m : Int`, F13) and cross-links the independent Appendix A.2 Exception #3 check (`MUB-18`).

**Counterexamples / Excluded Scope**
- `countermodel:` (a) For any even $m$, setting all six phases to $1$ makes every term $+1$, giving unnormalized sum $6 \neq 0$; (b) on $F^T(x,y)$, Remark 9.13 masks `50` and `52` break cancellation whenever $3 \mid m$.
- `obstructs:` Extending odd-dilation cancellation to even integers, dropping $3 \nmid m$ on $F^T(x,y)$, or applying block cancellation to complex Hadamards lacking the signed two-circulant structure.

**Lean / Rust / Receipt Pointers** [Carroll’s preserved proof](https://github.com/dbccpage/omega_codex/blob/a59dcac023119dac02f14177618e533d7f21563c/experiments/noah_invariant_systems_mub/mub6/documentation/theorem_two_circulant_parity_pairing.md) · [`two_circulant.rs`](../../code/rust/math/mub/two_circulant.rs) · [`MUB.TwoCirculant`](../../fm/lean/Math/MUB/TwoCirculant.lean) (20 public thms) · [`Tfqm.SzollosiLaurentPairing`](../../fm/lean/Compatibility/Tfqm/SzollosiLaurentPairing.lean) · [Jaswal review](../classification/jaswal/5_dissection.md)

## MUB-06 · The two exceptional order-six matrices and 225 cross-ratio spectra

**Statement** Over $\mathbb Z[\zeta_6]$, the Cárdenes Wuttig–Tindall corner invariant $R$ vanishes on all 400 three-row, three-column corners of $F_6$; equals $0$ on 40 corners and $243$ on 360 corners of Tao’s $S_6$; and equals $0$ on 256 corners, $27$ on 108 corners, and $243$ on 36 corners of the bridge matrix $F^T(e^{i\pi/3}, 1)$. In addition, the 225 cross-ratio $\mathbb Z/24\mathbb Z$ exponent spectra (`OWE-4825`) separate Tao (`[0,8,16] ↦ [45,93,87]`, never `12`), the two-circulant witness with first rows $(1,1,i)$ and $(1,1,-1)$ (`[0,6,12,18] ↦ [30,60,75,60]`), and $F_6$ (`[0,4,8,12,16,20] ↦ [36,26,60,45,48,10]`).

**Holds On (Terms)** Unnormalized order-six complex Hadamard representatives in $\mathbb Z[\zeta_6]$ / $\mathbb Z[\zeta_{24}]$; one representative per unordered 3-row and 3-column triple (400 corners per matrix); 225 distinct $2 \times 2$ cross-ratio quartets.

**Discharges / Extends** Independently certifies both the 800-corner exceptional separation (plus bridge contrast, F14) and the `OWE-4825` cross-ratio spectrum separation (M4 §5) in zero-float Rust and core-only Lean `v4.33.0`.

**Counterexamples / Excluded Scope**
- `countermodel:` Tao’s matrix $S_6$ possesses 40 zero corners alongside 360 corners with $R = 243$; perturbed and all-ones negative controls break the unnormalized Hadamard invariants.
- `countermodel:` The two-circulant block matrix with equal top blocks $A=\operatorname{circ}(1,1,\omega)$ and bottom blocks $A^*,-A^*$ has upper-left cross-ratio $\omega^2=\zeta_{24}^{16}$. The identity $1+\omega+\bar\omega=0$ gives $AA^*=3I$, hence the full Hadamard identity.
- `obstructs:` Extending the fixed-witness support to the class. Other corner controls obstruct identifying $F_6$ from a single vanishing corner or ruling out $S_6$ from a single positive corner; global atlas connectedness remains externally supplied by CWT.

**Lean / Rust / Receipt Pointers** [`exceptional_corners.rs`](../../code/rust/math/mub/exceptional_corners.rs) · [`MUB.ExceptionalCorners`](../../fm/lean/Math/MUB/ExceptionalCorners.lean) (33 public thms) · [Independent Python check](../classification/8_checks.py) · [Topology review](../classification/cardenes_wuttig_tindall/5_dissection.md)

## MUB-07 · The right-quaternionic quartet and catalog obstructions

**Statement** Four explicit right-quaternionic bases exist in $\mathbb H^6$ (144 within-basis Gram entries with squared lengths `1, 24, 24, 24`; 216 cross-basis norms satisfying $6\|g\|^2 = L_b L_d$). The largest mutually orthogonal subset of the 384 certified isolated rays and 8 distinct circles (`K_{2,2} ⊔ K_{2,2}`) unbiased to this quartet has size two, and no pair of the 384 isolated rays belongs to any orthogonal unbiased triple (even with an unrestricted third ray).

**Holds On (Terms)** Right quaternionic Hilbert inner product $\sum_r \bar x_r y_r$, published left-complex multiplication order, and Erlwein’s four explicit bases; the unrestricted-third exclusion applies to pairs drawn from the 384 isolated rays (624 quadratic + 192 cubic + 192 sign-flip checks) and to the certified equal-sign $v = iu$ cover of `MUB-17`.

**Discharges / Extends** Preserves Erlwein’s v1.3 `QuaternionicMUB6.lean` byte-identically, natively replays `fixed-pair`, `regular`, `pairs`, and `circles` in zero-float Rust (`quaternionic_obstructions/`), and links Target B2 (`MUB-17`).

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Repeating one quaternionic axis changes a required unnormalized cross squared norm from `96` to `192` (`repeated_axis_control`); (b) testing 24 discrete phases on a circle cannot control intervening phases (e.g., $(1-\operatorname{Re}(u^{24}))/2$ vanishes at each sampled 24th root of unity and equals $1$ at each intervening midpoint).
- `obstructs:` Treating discrete phase checks as a continuum exclusion or asserting global nonexistence of a fifth $\mathbb H^6$ basis while unclassified unbiased rays and other circle-pair loci remain open.
- *Explicit PR #848 conditional boundary:* [`QuaternionicObstructions.lean`](../../fm/lean/Math/MUB/QuaternionicObstructions.lean) (47 public thms) proves rational closed-interval inequalities and conditional trace contradictions where `hBraToCert`, normalization, and trace/cubic inequalities are explicit inputs over rational scalar quantities checked in Rust.

**Lean / Rust / Receipt Pointers** [`quaternionic_quartet.rs`](../../code/rust/math/mub/quaternionic_quartet.rs) · [`quaternionic_obstructions/mod.rs`](../../code/rust/math/mub/quaternionic_obstructions.rs) · [`circles_compact_cover.rs`](../../code/rust/math/mub/quaternionic_circles_compact_cover.rs) · [`MUB.QuaternionicMUB6`](../../fm/lean/Math/MUB/QuaternionicMUB6.lean) (`7c1206f1...`) · [`MUB.QuaternionicObstructions`](../../fm/lean/Math/MUB/QuaternionicObstructions.lean) · [Quartet `#print axioms` report](../manuscripts/one-equator-three-axes/evidence/quartet-lean.txt) · [`MubBridge.lean`](../../fm/lean/Math/MUB/MubBridge.lean)

## MUB-08 · Omega controls, 177-box $T_0$ cover & dimension-ten stabilizer

**Statement** The fixed first-quadrant $T_0$ rational interval cover visits 177 boxes with 52 certified leaves, 37 off-torus discards, and zero unresolved leaves (`min_gap = 0.000005721009`). The dimension-ten numerical wall score is `0.9775543185187549…` at 460-decimal-digit working precision, with live Newton residual `1.0724e-488`. The PSLQ portfolio contains 77 configured searches. The Clifford scan counted zero nontrivial unitary matches and one antiunitary match at tolerance $10^{-9}$. The Lean fixed-locus result concerns the specified exact involution.

**Holds On (Terms)** The 177-box cover holds on the fixed $T_0$ triple and first-quadrant gauge cell ($1/1024$ of the 5-torus). The $d=10$ results hold on the named $2 \times 5$ basis triple, 460-digit precision, declared PSLQ height/degree bounds, and the 72,000-element product Clifford search tolerance.

**Discharges / Extends** Certifies the local $T_0$ quadrant cell. Lean checks $K^2=I$ and the 10-dimensional real fixed locus for the exact specified operator over $\mathbb Z[i,\omega_5]$. The finite-precision report distinguishes `NOT_RUN`, `NO_CANDIDATE_FOUND` and `CANDIDATE_FOUND`, with zero certified relation exclusions.

**Counterexamples / Excluded Scope**
- `countermodel:` At alignment tolerance $10^{-9}$ the numerical scan has one antiunitary match although the restricted unitary scan sees only the identity. A search terminated at an iteration or precision limit can miss an allowed algebraic relation.
- `obstructs:` Inferring a complete stabilizer census from unitary-only search, exact stationarity from a small residual, or a rigorous algebraic exclusion from PSLQ termination. The all-state optimum remains `OPEN`.

**Lean / Rust / Receipt Pointers** [`MUB.DimensionTenStabilizer`](../../fm/lean/Math/MUB/DimensionTenStabilizer.lean) · [`d10_phase_a.rs`](../../code/rust/sciences/physics/quantum_physics/mub/native/d10_phase_a.rs) · [`d10_wall_status.rs`](../../code/rust/sciences/physics/quantum_physics/mub/native/d10_wall_status.rs) · [177-box exact cover](../evidence/t0/mub6_quadrant_cell_vector_cover_20260728.json) · [Claim packet](../verification/kits/d10-upgrade/d10_extension/CLAIM_PACKET.md) · [Native guide](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md)

## MUB-09 · Archive obligations, `R6`/`R7` `NOT_A_CERTIFICATE` firewall & comparator scope

**Statement** Carroll’s 220-file `manuscripts/mub6/` archive encodes finite models, G1–G5 obligations, and conditional transports, while maintaining an explicit **`NOT_A_CERTIFICATE`** firewall on subgaps **R6**, **R7**, and six legacy cover receipts. The pinned OpenAI comparator separately states Fourier vanishing outside Tao and $\mathrm{Attainable}(n) \Rightarrow n \le 5$, while `MubOpenAIBridge.lean` takes the family-size bound as an explicit input.

**Holds On (Terms)** Preserve exact source revision (`manuscripts/mub6/` tree `ee36f5008c21b1f50eb3fc2d7a56aa3de1791e47`), concrete basis model, character normalization, theorem type, and every explicit premise. Never promote a `NOT_A_CERTIFICATE` receipt to an exclusion certificate.

**Discharges / Extends** Keeps the local archive’s unresolved global gaps strictly demarcated from certified local results (`MUB-10`, `MUB-19`, `MUB-25`).

**Counterexamples / Excluded Scope**
- `countermodel:` **R6** (`mub_subgap_r6_closure_receipt.json`, SHA-256 `cf8442d8fe1397226d669fcea7bc038ef8d984a9bae741772b9d742fbe62eb59`, plus `mub_subgap_r6_general_mechanization_receipt.json`), **R7** (`mub_r7_genuine_positivstellensatz_receipt.json`), and six legacy receipts (`mub6_szollosi_t5_cover_receipt.json`, `mub_target_a10_global_cover_receipt.json`, `mub_target_a12_smale_sentry_receipt.json`, `mub_target_a2_deltoid_cusp_receipt.json`, `mub_target_a8_collar_boundary_receipt.json`, `mub_karlsson_volume_cover.json`) are all explicitly **`NOT_A_CERTIFICATE`**; separately, $\mathrm{Attainable}(n) \Rightarrow n \le 5$ permits $n = 4, 5$ (see `MUB-19`).
- `obstructs:` Treating R6/R7, legacy cover receipts, or a Lean $n \le 5$ bound as a local unconditional proof of $N(6) = 3$.

**Lean / Rust / Receipt Pointers** [Archive ledger](../manuscripts/mub6/mub6_claim_ledger.md) · [`MubOpenAIBridge.lean`](../../fm/lean/Math/MUB/reference/MUB/MubOpenAIBridge.lean) · [`MUB.OpenAIFiniteBridge`](../../fm/lean/Math/MUB/OpenAIFiniteBridge.lean) · [Upstream scope](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/docs/266.md) · [Lean inventory](../../lean4/MUB/inventory.tsv)

## MUB-10 · Six Diţă neighborhoods (`DER-16572` / `OWE-3528`)

**Statement** For each of the six specified Diţă seeds and every vector exactly flat in the standard basis, every pair of independently perturbed normalized matrices whose 12 columns vary by at most $1/1000$ in each real and imaginary coordinate has an explicit witness column whose squared overlap differs from $1/6$ by strictly more than $1/40,000$.

**Holds On (Terms)** Standard basis fixed; vector strictly flat in standard basis ($|v_j|^2 = 1/6$); independent box perturbation $\le 1/1000$ per real/imaginary coordinate around the six normalized Diţă seed centers of `DER-16572`.

**Discharges / Extends** Discharges `OWE-3528` on the six closed seed neighborhoods (including full fourth-basis exclusion there). Milestone M3 (F11) resolved the previously drifted Rust inputs and emitted a fresh non-destructive replay receipt verifying all 68/68 SHA-256 digests and all 12/12 covers live.

**Counterexamples / Excluded Scope**
- `countermodel:` Dropping the $1/1000$ neighborhood constraint and replacing both perturbed matrices by the identity $I_6$ makes every squared overlap of any standard-flat vector equal to $1/6$ (zero gap).
- `obstructs:` Extending the six-seed neighborhood exclusion to arbitrary complex triples without supplying a global moduli cover or classification.

**Lean / Rust / Receipt Pointers** [`fm/lean/Math/DitaTorus.lean`](../../fm/lean/Math/DitaTorus.lean) (17 relocated files, `375` kernel `thmInfo`, `⊆ {propext, Classical.choice, Quot.sound}`; `six_seed_neighborhood_gap`, `six_seed_no_common_vector`, `six_seed_centers` use `propext` and `Quot.sound`) · [Fresh F11 replay receipt](../../dag/derivations/integration/dita_torus_replay/replay.omega-mub.2026-12-03.json) (`68/68` SHA-256s, `12/12` covers, `0 unresolved`, `min_gap_ticks >= 25,458,170 > 1/40,000`, `7/7` negative controls) · [Relocated Lean receipt](../../dag/derivations/integration/dita_torus_replay/DitaTorus.relocated.json) · [Source mapping](../../dag/derivations/integration/dita_torus_replay/current_sources.json)

## MUB-11 · Sixth-root cube fibers

**Statement** For nonnegative integer multiplicities of sixth roots of unity in exponent order, vanishing of both the first and second power sums is equivalent to equality within each parity class (cubing fiber), forcing both cube fibers to sum to zero and leaving exactly three six-entry histograms `(2,0,2,0,2,0)`, `(1,1,1,1,1,1)`, `(0,2,0,2,0,2)` among all 462 multisets.

**Holds On (Terms)** Entries are powers of a primitive sixth root $\zeta_6$ with nonnegative integer multiplicities; both first and second power-sum vanishings are supplied inputs.

**Discharges / Extends** Specializes OpenAI’s broader two-fiber Hadamard theorem (`CubeFibers.lean`) into an executable exact cyclotomic census and core-only Lean proof in Omega.

**Counterexamples / Excluded Scope**
- `countermodel:` Three copies of $+1$ and three copies of $-1$ give zero first moment, second moment $6 \neq 0$, and positive cube-fiber sum $3 \neq 0$ (`first_moment_alone`).
- `obstructs:` Inferring cubing-fiber cancellation from first-moment orthogonality alone.

**Lean / Rust / Receipt Pointers** [`MUB.CubeFibers`](../../fm/lean/Math/MUB/CubeFibers.lean) (`zero_moments_iff`, `cube_fibers_cancel`, `six_entry_histograms` use `⊆ {propext, Classical.choice, Quot.sound}`; `first_moment_alone` reports `[]`) · [`cube_fibers.rs`](../../code/rust/math/mub/cube_fibers.rs) · [Upstream proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/Hadamard/CubeFibers.lean#L172-L178)

## MUB-12 · Frame potential of one candidate quartet

**Statement** The fixed four-basis ensemble $\{I_6, F_6/\sqrt6, C/\sqrt6, S_6/\sqrt6\}$ (with chirped Fourier $C_{rj} = \zeta_6^{rj + 2r^2}$) has exact order-2 frame potential $45$ against the four-MUB ideal $36$ (defect $9$, strictly above the Welch bound $192/7$), while `nonexistence_established` stays `false`.

**Holds On (Terms)** Orthonormal bases in $\mathbb C^6$; order-2 frame potential sums $|\langle u, v\rangle|^4$ over all ordered pairs including intra-basis pairs; ideal formula $k(d + k - 1)$ at $k = 4, d = 6$.

**Discharges / Extends** Exact cyclotomic recomputation of the Omega native campaign’s fixed candidate quartet (`CMP-G22` cross-link).

**Counterexamples / Excluded Scope**
- `countermodel:` Replacing Tao’s basis by a second Fourier copy yields potential `50`; adding `1` to the first identity entry yields `315` and breaks orthonormality; defect `9 > 0` on one quartet leaves other quartets unchecked.
- `obstructs:` Treating a positive frame-potential defect on a single ensemble as a nonexistence proof for four MUBs.

**Lean / Rust / Receipt Pointers** [`MUB.FramePotential`](../../fm/lean/Math/MUB/FramePotential.lean) (`ideal_order_two_potential`, `ensemble_defect`, `candidate_exceeds_welch_bound` report empty Lean `#print axioms` dependencies `[]`) · [`frame_potential.rs`](../../code/rust/math/mub/frame_potential.rs) · [Native campaign](../../code/rust/sciences/physics/quantum_physics/mub/native/mub6_frame_potential.rs)

## MUB-13 · Product-state ceilings and conditioning

**Statement** For $d = ab$ with $a + 1$ aligned product settings carrying a complete MUB chain on $\mathbb C^a$, every pure product state satisfies $f_{\rm prod} \le (d - a)/(d - 1)$ (ceilings $4/5, 8/9, 12/13, 6/7$ for $2\times 3, 2\times 5, 2\times 7, 3\times 5$). At the conditioned triple $T_1$, exactly 6 product rays attain $4/5$; and any pure state in $\mathbb C^2 \otimes \mathbb C^3$ with uniform qutrit marginals in $Z_3, Q_0, Q_1$ has mean agreement exactly $2/9$ at every Schmidt weight (Prop. 5.1).

**Holds On (Terms)** Centered-projector wall score $f$, comparison class of pure product states (or uniform-qutrit pure states for Prop. 5.1), aligned or specified conditional product settings.

**Discharges / Extends** Complete smaller-factor simplex tiling ($\sum Q_i = 2$) plus Cauchy–Schwarz ($R_i \ge 1/b$) proves the general product ceiling and isolates the 6 conditioned product maximizers.

**Counterexamples / Excluded Scope**
- `countermodel:` The entangled $T_0$ witness attains $W = (88 + 3\sqrt6)/100 \approx 0.95348 > 4/5 = 0.8$ (and $T_1$ attains $(1163 + 38\sqrt3)/1265 > 4/5$).
- `obstructs:` Using a product-state ceiling as an upper bound over entangled pure states.

**Lean / Rust / Receipt Pointers** [Direct proof](../verification/kits/isolated-wall/docs/PRODUCT_CEILING_LAW.md) · [Conditioned proof](../verification/kits/isolated-wall/docs/UNALIGNED_CEILING_NOTE.md) · [December manuscript](../manuscripts/one-equator-three-axes/manuscript.tex) · [Native CLI `product-ceilings`](../../code/rust/sciences/physics/quantum_physics/mub/INVARIANT_SYSTEMS.md)

## MUB-14 · The Weyl board cap and $d = 6$ Weyl–Heisenberg algebra

**Statement** The 12 full order-6 cyclic lines of the six-dimensional Weyl phase space $\mathbb Z_6^2$ yield exactly 24 maximal almost-disjoint triples (one $\mathrm{SL}(2, \mathbb Z_6)$ orbit) and zero quadruples; every 7-rook placement on the $3 \times 4$ CRT board has weighted collision defect $\ge 11$. In $\mathbb Z[\zeta_6]$, the $d = 6$ shift and clock operators satisfy $Z_6 X_6 = \zeta_6 X_6 Z_6$, unitarity, and 36-operator Hilbert–Schmidt orthogonality.

**Holds On (Terms)** Commuting cyclic lines inside $\mathbb Z_6^2$ (intersecting only at identity) and Weyl–Heisenberg operators over $\mathbb Z[\zeta_6]$; fixed phase space and equivalence class.

**Discharges / Extends** Ported into core-only Lean `v4.33.0` in Milestone M4 via [`MUB.WeylHeisenbergD6`](../../fm/lean/Math/MUB/WeylHeisenbergD6.lean) (30 public thms: §1 exact algebra + §2 Apache-2.0 §4(b) derivative crediting Noah Erlwein / Invariant Systems Zenodo `20682233` `Mub6Lemmas/{RookBound,IChingBoardCap}.lean`).

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Reversing operator order breaks $Z_6 X_6 = \zeta_6 X_6 Z_6$ (`xz_ne` negative control); (b) the 3-qubit Pauli board over $\mathbb F_2^6$ partitions 63 operators into 9 mutually unbiased classes rather than 3.
- `obstructs:` Applying the Weyl board cap directly to arbitrary non-Weyl complex Hadamard bases without first placing them on $\mathbb Z_6^2$.

**Lean / Rust / Receipt Pointers** [`MUB.WeylHeisenbergD6`](../../fm/lean/Math/MUB/WeylHeisenbergD6.lean) · [Original Lean 4.20.0 dependency table](../verification/kits/isolated-wall/lean/README.md) · [Board construction](../verification/kits/isolated-wall/docs/ICHING_GO_BOARDS.md)

## MUB-15 · The twelve-to-twenty-four dimensional Pauli-code lift

**Statement** Along the two-eigenspace code sector selected by $X \otimes Y \otimes Z$ in the supplied 3-qubit $\mathrm{GF}(8)$ frame, every lifted vector satisfies $23(1 - f_{24}) = 11(1 - f_{12})$, giving $23(1 - W_{24}) \le 11(1 - W_{12})$ for the unrestricted wall suprema.

**Holds On (Terms)** Specified 3-qubit Pauli code sector ($X \otimes Y \otimes Z$), four matched settings, Clifford equivalence to the $d = 12$ room, and normalized residual wall score over pure rays in each room.

**Discharges / Extends** Halved probabilities with doubled multiplicity yield the exact sector identity; taking suprema over the ambient space yields the one-sided inequality.

**Counterexamples / Excluded Scope**
- `countermodel:` A superior pure state outside the Pauli code sector in $\mathbb C^{24}$ would make $23(1 - W_{24}) < 11(1 - W_{12})$ strict; furthermore, $\mathrm{GF}(4) \not\subset \mathrm{GF}(8)$ prevents a field-embedding lift.
- `obstructs:` Promoting the ~50-digit numerical match of measured optima to an all-state equality theorem without controlling states outside the code sector.

**Lean / Rust / Receipt Pointers** [Lift construction](../verification/kits/isolated-wall/python/mub6_lift_law_lemma.py) · [Evidence packet](../verification/kits/isolated-wall/evidence/lift-law-lemma-2026-06-12.json)

## MUB-16 · Native $T_1$ center positive dyadic Gram & family-minimum zero-float replay (Target B1)

**Statement** Native zero-float Rust verification of `T1-center-proof.zip` (`27,869,443` B, SHA-256 `80ed1c7b0aea532d55e0ab50f52de0ff821c9da9d69ce1fe89cbbcd9c3f8f72f`) certifies all 6 Bareiss Gram blocks `[30, 30, 30, 8, 6, 6]` strictly above `1/512` (6/6 archived `minors_sha256` matched bit-for-bit) and `1/1000`, integer-only conditioning `||W A_0 R - I||_2 <= 226037569/8589934592 < 1/2` and `sigma_916(A_0) >= 8363897023/68719476736 > 1/16` (10/10 `center-integer.json` values matched), 140-bit enclosures + zero-float `12×12` `GaussianRat` bridge giving `sigma_916(A) > 1/32`, `32 * total < 1/1000`, and post-correction minimum eigenvalue margin `> 61/64000 > 0` for $F_* = (861 - 38\sqrt3)/4554$ (`13.70s` standalone). In parallel, native zero-float replay of hydrated `family-minimum.zip` (`184,784,045` B, SHA-256 `85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8`, `46.56s` @ `35.3 MB` Peak RSS) verifies all 8 stages F1–F8 (`190` disk cards, `117` disk cells via pure `i128` Newton + exact Rouché, `16` near-exterior cards, `3,129` vertices, `2,518` outer cells, `88` terminal open cells, `12` endpoint rays).

**Holds On (Terms)** Hydrated `T1-center-proof.zip` and `family-minimum.zip` payloads matching manifest digests; zero floating-point operations; combined with `center_locus.rs` (`132 × 1,048` jet rank 132, kernel 916, 36 rays) and Erlwein’s `check_match.py` ($\alpha = 0$) / `check_t1_local.py` ($10\times 10$ local stationarity) analytic setup.

**Discharges / Extends** Completes Milestone M2a Target B1 and eliminates all floating-point/Python dependencies across Erlwein’s `center`, `boundary`, `maximum`, and `minimum` December jobs.

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Tampering a block entry breaks Bareiss positivity; (b) a left-null residual outside the 916-dimensional jet-kernel image lacks a Gram preimage; (c) passing the 134-byte Git LFS pointer for `family-minimum.zip` triggers fail-closed `LfsPointerDetected`.
- `obstructs:` Skipping Bareiss positivity, ignoring image-membership conditioning, or running against an unhydrated LFS pointer.
- *Explicit PR #848 conditional boundary:* [`MUB.CenterGramBridge`](../../fm/lean/Math/MUB/CenterGramBridge.lean) (20 public thms) proves scalar conditioning/perturbation propagation with singular-value, inverse, Hermitianization, and eigenvalue-perturbation bounds as explicit Rust-verified inputs.

**Lean / Rust / Receipt Pointers** [`t1_center_gram.rs`](../../code/rust/math/mub/t1_center_gram.rs) · [`family_bounds.rs`](../../code/rust/math/mub/family_bounds.rs) · [`archive_io.rs`](../../code/rust/math/mub/archive_io.rs) · [`MUB.CenterGramBridge`](../../fm/lean/Math/MUB/CenterGramBridge.lean)

## MUB-17 · Certified closed Cayley intervals & 40,922-interval full-circle cover on $v = iu$ (Target B2)

**Statement** Outward-rounded zero-float exact rational certification across all four equal-sign components `(l, s)` of the quaternionic curve $v = iu$ establishes strict physical-trace exclusion (`cube_upper < 1/8`, $2 d_T < 1/2$, both closed endpoints included) on: (1) canonical `[-1/10^6, +1/10^6]` (`61.93%–71.14%` below `1/8`, `36/36` exact Rust↔Lean parity), (2) extended 5-subinterval glued cover `[-1/200000, +1/200000]` (`20` certificates, `worst_cube_upper = 14870400817276518870960101/312500000000000000000000000`, `min_strict_margin = 24192099182723481129039899/312500000000000000000000000`, `61.93%` below `1/8`), (3) conservative `[-1/50000000, +1/50000000]` (`60.84%`), and (4) the full-circle `East`/`West` `[-1, 1]` compact cover (`8` chart partitions, **40,922 contiguous subintervals**, `0` exceptional brackets, max upper `6249703131903/50000000000000`, min strict gap `296868097/50000000000000` below `1/8`).

**Holds On (Terms)** Right-quaternionic quartet of `MUB-07`; exact Cayley parameterization $u(t) = u_0(1 - t^2 + 2it)/(1 + t^2)$, $v(t) = iu(t)$ on the four equal-sign components `(l, s)`; outward-rounded `BigInt`/`BigRational` interval arithmetic ($S = 10^{14}$).

**Discharges / Extends** Discharges Target B2 (M2b) and incorporates the full-circle compact cover (`origin/main` `9d68f8048f`), eliminating discrete-sampling gaps along all four equal-sign $v = iu$ components.

The active Rust scalar replay checks all eight closed chart partitions and the conditioning, rounding, normalization and cubic inequalities on every interval. Its smallest strict margin is $296868097/50000000000000$. The archived Python report matched the full Rust result before retirement. The Rust full-cover test also regenerates matrix witnesses. [Rust parity receipt](../evidence/rust-replacement-parity.json)

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Forged certificates violating $2 d_T < 1/2$ or relaxing the $1/8$ physical-trace threshold allow strict `z < 2` models (`neg_control_relaxing_one_eighth_permits_strict_z_lt_2_model`, `neg_control_relaxing_two_dT_half_permits_strict_z_lt_2_model`); (b) zero-length intervals fail the positive-length predicate; (c) other circle-pair loci and unclassified quaternionic rays lie outside the four $v = iu$ components.
- `obstructs:` Promoting the $v = iu$ cover to a global nonexistence proof for a fifth $\mathbb H^6$ basis. `CompactCoverData.deposited_totals` and `unit_phase_has_checked_row` establish scalar reflection and coverage. The physical application in `Row.exclude_normalized_ray` still takes `hz`, `hL`, `htrace`, `hquad` and `hresidual`.
- *Explicit PR #848 conditional boundary:* [`MUB.QuaternionicObstructions`](../../fm/lean/Math/MUB/QuaternionicObstructions.lean) (47 public thms) takes `hBraToCert`, normalization, and trace/cubic inequalities as explicit rational scalar inputs checked in Rust.

On the same four components, 56 checked joins and 22 checked splits give 40,888 leaves and a largest upper of 0.12489999170553. The original record and its exact scalar replay remain available for comparison. [Eight-chart replay and seam tests](../verification/kits/extremum-audit/README.md)

**Lean / Rust / Receipt Pointers** [`circles.rs`](../../code/rust/math/mub/quaternionic_circles.rs) · [`circles_compact_cover.rs`](../../code/rust/math/mub/quaternionic_circles_compact_cover.rs) · [`v_eq_iu_compact_cover.json`](../../fm/lean/Math/MUB/v_eq_iu_compact_cover.json) · [`MUB.QuaternionicObstructions`](../../fm/lean/Math/MUB/QuaternionicObstructions.lean) · [`MubBridge.lean`](../../fm/lean/Math/MUB/MubBridge.lean)

## MUB-18 · Independent exact check of Jaswal Appendix A.2 Exception #3 (F13)

**Statement** Exact `Cyc24` computation independently confirms the single case Jaswal flagged in Appendix A.2 as lacking a second check: McNulty–Weigert’s second product triplet $T_{\mathrm{MW},2}$ is equivalent to Szöllősi’s center $T_1 = T_{\mathrm{Sz}}(\alpha=0)$, all $36 \times 5! = 4,320$ dephasings classify exhaustively, Equations (1.3)/(1.4) and Property P hold, both $T_{\mathrm{MW},1}$ and $T_{\mathrm{MW},2}$ pass the `216/216` Hadamard cube check, and antiunitary equivalence separates $T_1$ (**1** $F_6$ transition) from $T_0$ (**3** $F_6$ transitions).

**Holds On (Terms)** Exact `Cyc24` arithmetic, canonical McNulty–Weigert and Szöllősi representatives, and exhaustive finite dephasing/permutation enumeration.

**Discharges / Extends** Supplies the independent verification requested in Jaswal Appendix A.2 via `mub_invariant_systems jaswal-appendix-a2`.

**Counterexamples / Excluded Scope**
- `countermodel:` Confusing the single-$F_6$-transition indirect triple $T_1$ with the 3-$F_6$-transition isolated triple $T_0$ (plus 7 failing perturbation controls in `jaswal_appendix_a2.rs`).
- `obstructs:` Treating every triple containing an $F_6$-type transition as equivalent to $T_0$.

**Lean / Rust / Receipt Pointers** [`jaswal_appendix_a2.rs`](../../code/rust/math/mub/jaswal_appendix_a2.rs) · CLI `mub_invariant_systems jaswal-appendix-a2`

## MUB-19 · OpenAI Entry 266 & Entry 179 finite bridges and constructive $N(6) \ge 3$ (F15)

**Statement** In zero-float Rust and core-only Lean `v4.33.0`: (1) $F_2 \otimes F_3$ over $\mathbb Z[\zeta_{12}]$ / $\mathbb Z[\zeta_6]$ constructs 3 MUBs in $\mathbb C^6$ (`OWE-3527`, `0/7,776` $(\mu_6)^6$ fourth vectors); (2) all 20 `(perm, sign)` bridges connect Carroll’s phase table to OpenAI’s `taoExponent`; (3) Tao’s $S_6$ yields $|g_{\mathrm{raw}}|^2 = 9$ across all 20 balanced masks (`OWE-4727`); (4) $F_6(x,y)$ satisfies the 3-shared-column obstruction (`OWE-4822`) over universal `ComplexPhaseRing` and arbitrary-precision `Laurent4Product`; (5) **0 of 64** $\{\pm 1\}^6$ vectors generate a real circulant Hadamard matrix of order 6 (Entry 179, contrasted with $n = 1, 4$ and complex two-circulants); and (6) typed `Terms` wrappers package OpenAI Entry 266’s external Lean `Attainable n → n ≤ 5` and IEEE-754 `binary64` (`GCC 13.3.0`, 249,878 centers) $N(6) \le 3$ bounds without conflating them.

**Holds On (Terms)** Local constructive/algebraic claims hold in exact cyclotomic/integer arithmetic; external Entry 266 upper bounds hold strictly on OpenAI’s stated Lean `v4.34.1` and `binary64` execution terms (`https://github.com/openai/math`, commits `1581d4cb...` & `3344da59...`).

**Discharges / Extends** Discharges F15, connects local Omega results cleanly to OpenAI Entries 266 and 179, and verifies `W2-1` overflow/zero-pruning hardening in `openai_bridge.rs`.

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Tao’s $|g_{\mathrm{raw}}|^2 = 9 \neq 0$ (`OWE-4727`) refutes universal Fourier vanishing across all order-6 Hadamards; (b) `OpenAILeanTerms` is explicitly inhabited at $n = 4$ and $n = 5$, proving `n ≤ 5` permits $n \in \{4, 5\}$.
- `obstructs:` Promoting Fourier vanishing to Tao’s class or conflating OpenAI’s Lean `n ≤ 5` theorem with a formal Lean proof of $N(6) = 3$.

**Lean / Rust / Receipt Pointers** [`openai_bridge.rs`](../../code/rust/math/mub/openai_bridge.rs) · [`MUB.OpenAIFiniteBridge`](../../fm/lean/Math/MUB/OpenAIFiniteBridge.lean) (46 public thms) · [`MubOpenAIBridge.lean`](../../fm/lean/Math/MUB/reference/MUB/MubOpenAIBridge.lean)

## MUB-20 · Core-only odd prime-power complete $q + 1$ MUB Weil-sum construction (M4)

**Statement** Over any finite field `FinField` of odd characteristic ($2 \neq 0$) with a `StarDomain` and nontrivial `UnitaryAddChar`, the quadratic-phase Weil-sum construction (`mub_family`) yields a complete family of $q + 1$ mutually unbiased bases (`basis_orthogonal`, `basis_unbiased`, `card_bases`), instantiated concretely at $d = 3$ ($\mathbb Z[\omega]$) and $d = 5$ ($\mathbb Z[\zeta_5]$).

**Holds On (Terms)** Core-only Lean `v4.33.0` (zero Mathlib) with explicit odd-characteristic ($2 \neq 0$) and unitary additive character terms; historical Mathlib source `MubPrimePowerOddCharacteristic.lean` kept byte-identical.

**Discharges / Extends** Migrates the foundational odd prime-power complete-MUB theorem into the active core-only `lake build MUB` estate (M4 F16).

**Counterexamples / Excluded Scope**
- `countermodel:` Concrete `Fin 2` characteristic-2 controls (`char_two_fails_two_ne_zero`, `char2`, `weil_sum_fails_char_two` [$4 \neq 2$], `basis_unbiased_fails_char_two` [$8 \neq 4$]).
- `obstructs:` Applying the quadratic-phase Weil-sum formula in characteristic 2 without switching to a symplectic/Galois-ring construction.

**Lean / Rust / Receipt Pointers** [`MUB.PrimePowerOddChar`](../../fm/lean/Math/MUB/PrimePowerOddChar.lean) (`1,031` L, 56 public / 65 declared / 246 kernel `thmInfo`) · [Historical Mathlib source](../../fm/lean/Math/MUB/reference/MUB/MubPrimePowerOddCharacteristic.lean)

## MUB-21 · Small-dimension complete MUBs ($d = 2, 3, 4$) & Clifton–Kent octahedral obstruction (M4)

**Statement** Core-only Lean `v4.33.0` certifies: (1) complete $d = 2$ 3-MUB over $\mathbb Z[i]$; (2) the $d = 2$ Clifton–Kent octahedral Bloch obstruction $r^2 = 3 > 1$ (with a physical control); (3) exact $d = 3$ 4-MUB state tomography inversion across all $4 \times 3$ outcomes (`exact_inversion_all_bases`); and (4) the $d = 4$ complete 5-MUB 15-Pauli isotropic line partition (`five_mub_isotropic_lines_complete_properties`, checking binary coordinates, non-identity membership, $\mathbb F_2^4$ XOR subgroup closure, and all 10 inter-line non-commutation pairs, plus scalar $4 > 1$ purity arithmetic).

**Holds On (Terms)** Exact integer/Gaussian/Pauli-symplectic representations in core-only Lean `v4.33.0` (zero Mathlib).

**Discharges / Extends** Migrates the small-dimension exact MUB benchmarks and Clifton–Kent obstruction into active `MUB` roots (M4 F16).

**Counterexamples / Excluded Scope**
- `countermodel:` `repeated_z_basis_not_unbiased` fails unbiasedness. The valuation choosing $P_{X+}$, $P_{Y+}$ and $P_{Z+}$ satisfies the context sums. Its unique trace-one Hermitian reconstruction has determinant $-1/2$, as do the reconstructions for the other seven choices.
- `obstructs:` Realizing the deterministic valuations by a single positive-semidefinite density matrix. The repeated-basis control obstructs counting a repeated basis as unbiased.

**Lean / Rust / Receipt Pointers** [`MUB.SmallDimensionMUB`](../../fm/lean/Math/MUB/SmallDimensionMUB.lean) (41 public thms, `⊆ {propext, Quot.sound}`)

## MUB-22 · Universal Eisenstein star-ring semantics for Tao’s Laurent norm (M4)

**Statement** Over any `EisensteinStarRing R`, Tao’s multiplicative matrix-entry Laurent product satisfies `star (laurentExpr R mask) * laurentExpr R mask = ofInt 9` across all 20 balanced $(3,3)$ masks (`tao_all_balanced_laurent_ring`), with concrete $\mathbb Z[\omega]$ corollary, bit-mask-free `tao_distinct_positive_rows`, and explicitly scoped scalar `Int` odd-parity and anti-parallel pairing arithmetic identities.

**Holds On (Terms)** Universal `EisensteinStarRing` ring laws over balanced $(3,3)$ charge vectors; scalar `Int` parity identities are strictly scoped to integer sums and do not by themselves assert matrix-level Fourier vanishing of $G_H$.

**Discharges / Extends** Elevates the Tao Laurent norm computation (`OWE-4727`) to a Mathlib-free universal ring-level theorem in active `MUB` (M4 F16).

**Counterexamples / Excluded Scope**
- `countermodel:` Unbalanced `mask = 0` yields `36 ≠ 9` (`unbalanced_mask_zero_norm_ne_nine`, `tao_not_balanced`).
- `obstructs:` Dropping the balanced $(3,3)$ charge hypothesis or overclaiming scalar integer parity identities as full matrix-level Fourier vanishing.

**Lean / Rust / Receipt Pointers** [`MUB.TaoLaurentRing`](../../fm/lean/Math/MUB/TaoLaurentRing.lean) (35 public thms, `⊆ {propext, Classical.choice, Quot.sound}`)

## MUB-23 · Tensor composition factorization & generalized $3 \times 3$ forced-corner reduction (M4)

**Statement** Core-only Lean `v4.33.0` certifies: (1) Bell-state non-factorizability, `BilinearKroneckerEmbed` uniqueness on `Bool × Bool`, arbitrary-dimension Kronecker inner-product and unbiased-overlap factorization (`kronInner_factorizes`, `kronInner_sq_factorizes`, `kron_unbiased_overlap_factorizes`), and concrete $d = 2 \times 3 = 6$ witness `d6_kron_overlap_witness`; and (2) the generalized $3 \times 3$ invertible-block forced-corner equivalence $C E^T + D B^T = 0 \iff D = -C E^T B_{\mathrm{inv}}^T$ over $\mathbb Z$ (`forced_corner_iff`) with concrete witness.

**Holds On (Terms)** Finite-dimensional inner-product factorization over product vectors; $3 \times 3$ right-invertible block $B$ with supplied inverse $B_{\mathrm{inv}}$ over $\mathbb Z$.

**Discharges / Extends** Consolidates exact composite-dimension tensor composition and forced-corner block algebra in active `MUB` (M4 F16).

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Bell state fails product factorization; `dumpRightComb` fails tagged combining separation and `projDump` fails local-unitary covariance under `pauliZ`; (b) `zero_cross_ne` breaks forced-corner cancellation when invertibility/orthogonality fails.
- `obstructs:` Assuming arbitrary composite-dimension states factor across subsystems or forcing complementary matrix blocks without block invertibility.

**Lean / Rust / Receipt Pointers** [`MUB.TensorComposition`](../../fm/lean/Math/MUB/TensorComposition.lean) (22 public thms) · [`MUB.FiniteCornerReduction`](../../fm/lean/Math/MUB/FiniteCornerReduction.lean) (11 public thms)

## MUB-24 · Polymorphic finite-family combinatorial gluing & $S(n)$ carrier rigidity (M4)

**Statement** With zero `opaque` declarations, polymorphic finite-family gluing (`g3_basis_gluing`, `gluing_assembly`, `no_four_mub6_of_no_triple_extension`) derives family-size exclusion from supplied finite gluing premises `G1` and `G2`, alongside $S(n)$ carrier rigidity (`oriented_rigid`, `symmetric_no_equivariant_classifier`) and explicitly scoped natural-number label-partition bounds.

**Holds On (Terms)** Abstract finite-family carrier satisfying the explicitly supplied gluing predicates `G1` and `G2`; no concrete $U(6)$ matrix realization is assumed unless supplied externally.

**Discharges / Extends** Replaces legacy `opaque`-bearing gluing sketches with an auditable, zero-`opaque` polymorphic combinatorial kernel in active `MUB` (M4 F16).

**Counterexamples / Excluded Scope**
- `countermodel:` Concrete `Fin 7` independence models (`g1_alone_does_not_exclude_complete_mub6`, `g2_alone_does_not_exclude_complete_mub6`) exhibit 7-families whenever either `G1` or `G2` is dropped; unoriented symmetry blocks an equivariant classifier.
- `obstructs:` Dropping either gluing premise (`G1` or `G2`) or treating abstract combinatorics as a standalone $U(6)$ proof of $N(6) = 3$.

**Lean / Rust / Receipt Pointers** [`MUB.CombinatorialGluing`](../../fm/lean/Math/MUB/CombinatorialGluing.lean) (18 public thms, zero `opaque`, `⊆ {propext, Quot.sound}`)

## MUB-25 · Cross-verified `representations/mub` engines, runtime honesty gate & Fourier–Diţă cover boundary (M3/M4/`origin/main`)

**Statement** (1) Ten zero-float cross-verification suites verify `engine_quantum_physics::mub` (`representations/mub`, $d = 2,3,4,5,6,7,8,9,10$ + `tomography` + `composition_tensor_mub`) against `omega_mub_math` while obeying `mub_domain_ownership.rs`; (2) `runtime_adapter.rs` runs 8 zero-float `Mub6ExactSuiteV1` suites behind a strict `serde::de::Visitor` refusing floating diagnostics and unbacked closures; and (3) standalone pure-Apache-2.0 `mub_n6_cover` replays checked Fourier–Diţă active tiles (`dita_fourier_tile.json`, $\varepsilon_{\rm cert}^2 > 2(1/1000)^2$) while keeping the Mathlib MUBN6Full target in `fm/lean/MUB/` (`v4.36.0`) cleanly separated from core-only `MUB`.

**Holds On (Terms)** Zero-float exact arithmetic; domain ownership contract [`mub_domain_ownership.rs`](../../code/rust/core/contracts/mub_domain_ownership.rs); explicit tile-vs-full-domain separation in `verify-dita` (`mub_n6_cover/DESIGN.md`).

**Discharges / Extends** Completes M4 F17, M3 runtime honesty hardening, M3 `MUBN6Full` relocation, and integrates `origin/main`’s Fourier–Diţă solver boundary cleanly.

**Counterexamples / Excluded Scope**
- `countermodel:` (a) Hostile exact-closure fixtures with missing cover or `floating_diagnostic` are refused / routed `OPEN` with `AuthorityEffect::None` in `runtime_adapter.rs`; (b) a single checked active tile (`dita_fourier_tile.json`) is strictly separated from a whole-domain cover by `verify-dita`.
- `obstructs:` Promoting an unbacked runtime flag, floating diagnostic, or single checked tile replay into a global complex $N(6) = 3$ certificate.

**Lean / Rust / Receipt Pointers** [`representations/mub.rs`](../../code/rust/sciences/physics/quantum_physics/representations/mub.rs) · [`invariant_systems_replay.rs`](../../code/rust/sciences/physics/quantum_physics/mub/tests/invariant_systems_replay.rs) · [`runtime_adapter.rs`](../../code/rust/sciences/physics/quantum_physics/mub/runtime_adapter.rs) · [`mub_domain_ownership.rs`](../../code/rust/core/contracts/mub_domain_ownership.rs) · [`dita_torus_global.rs`](../../code/rust/math/mub/n6_dita_torus_global.rs) · [`dita_fourier_tile.json`](../../code/rust/math/mub/dita_fourier_tile.json) · [`fm/lean/Math/MUB/lakefile.toml`](../../fm/lean/Math/MUB/lakefile.toml)

## MUB-26 · One forced ray region on five CWT seeds

**Statement** On each of seeds 1912, 1923, 2206, 2312 and 2343, every completing orthonormal basis hits the same closed phase box. Any two completing bases therefore supply a cross pair whose squared overlap exceeds $1/4$, more than $1/12$ above the unbiased value.

**Holds On (Terms)** Use the CWT whole-seed enclosures, guarded Stage C predicates and labelled dephased coordinates in units of $1/192$ turn. The center is $(128,14,0,126,114)$ and the half-widths are $(15,16,29,13,11)$. Only bins wholly contained in the box may be discarded.

**Discharges / Extends** Both exterior graph checkers exclude six-cliques on all five whole balls. On 1923 their edge counts are 120,028 and 120,310 at second half-width 16. Separate five-color certificates use the original Stage C bin streams on 2206, 2312 and 2343. The unnormalized real overlap on the actual box is at least $1+\sum_{j=1}^5\cos(\pi h_j/48)>3$. The enlarged enclosing box gives the separate floor $25/144$. [Five-seed paper and replay](../manuscripts/forced-rays/local-replacement/README.md)

**Counterexamples / Excluded Scope**

- countermodel: On seed 1912 with second half-width 15 the outside graph has 1,461 six-cliques, all containing vertex 1021.
- obstructs: The old graph cannot certify a forced hit by absence of a six-clique. Additional reference pairs require their own coverage arguments.

**Lean / Rust / Receipt Pointers** [Whole-seed rebuild and Rust graph replay](../verification/kits/seed-2312-fixed-cap/README.md) · [Widened graph receipt](../verification/kits/seed-2312-fixed-cap/seed-1912-second-16.json) · [Two-page proof](../manuscripts/forced-rays/mub-forced-cap-two-page-proof.pdf)

## MUB-27 · Minimum eight-ray witness at Fourier

**Statement** At the standard coordinate and Fourier pair, eight rays meet all 16 completing bases and every squared overlap in the selected set differs from $1/6$. Eight disjoint completions require at least eight rays in any hitting set. The minimum distance of the selected overlaps from $1/6$ is $(3\sqrt3-5)/6$.

**Holds On (Terms)** Grassl's Theorem 2 supplies the exhaustive count of 16 completions. The checks use unit rays modulo global phase, the complex inner product and exact arithmetic in $\mathbb Q(12^{1/4},i)$.

**Discharges / Extends** The gap permits open ray neighborhoods of radius $1/128$ in projective chord distance. Compactness gives a neighborhood of reference bases throughout which the hitting property persists. A numerical radius for the eight chosen ray neighborhoods and global coverage by that witness are open. MUB-28 gives a numerical reference neighborhood using two different products of label regions.

**Counterexamples / Excluded Scope**

- countermodel: Among rays chosen from the three specified translated Björck bases, two labels have the same parity. That pair has squared overlap zero or $1-\sqrt3/2<1/6$.
- obstructs: No hitting set for all Fourier completions can require every squared overlap to exceed $1/6$.

**Lean / Rust / Receipt Pointers** [Exact Fourier checker](../verification/kits/fourier-eight-rays/check_fourier.py) · [Grassl, Theorem 2](https://arxiv.org/pdf/quant-ph/0406175v2#page=6) · [Eight-page edition](../manuscripts/forced-rays/paper-with-mub.pdf)

## MUB-28 · Two region products on two closed Fourier–Diţă tiles

**Statement** For any two completing orthonormal bases unbiased to the same reference pair on either tile, a cross pair has squared overlap at distance strictly greater than 1/40 (reflected) or 1/64 (near Fourier) from 1/6. Two products suffice on each tile. The minimum is two when certificates use these label unions, the 64-direction possible-unbiased masks and every pair of candidate six-cliques, with free shared-label rejection.

**Holds On (Terms)** Use the two named closed parameter rectangles in turn coordinates; pad every real and imaginary matrix entry by 3/2000 before normalization; cover the full five-dimensional phase cube in the deposited label order. The minimum counts products L×R, allowing either orientation for two proposed bases. An unresolved edge prevents certifying a cross pair with this particular mask.

**Discharges / Extends** Checks all 12 and 310 candidate bases and the full geometric coverage. Six signature cases and two independent square-root-free vertex calculations certify all 196 product instances. The independent projected covers use 817,679 and 295,330 four-dimensional terminals. The 1/200 unscaled component box at the Fourier center gives a normalized maximum-column-distance neighborhood of radius 1/500 and covers the collared square $[-1/2048,1/2048]^2$. A global result would follow from landing at least one of the six transitions of every hypothetical quartet.

The projected solver has $D=4|A_cb_c|^2>8$ at every feasible ray on both original collars. For the graph task of separating all candidate pairs, the cost is the number of products and the comparison class is the respective refined 64-direction graph. Each of the two products retains zero edges on either refined graph. The Rust audit of the disjoint pairs exhausts 97 states for nine reflected constraints and 213 states for seven near-Fourier constraints. Each basis can report one bit saying whether it hits both sides of product 1. That bit pair selects the product; the side hit records supply the ray indices.

**Counterexamples / Excluded Scope** The original masks retain $(4,12)$ and $(19,10)$ edges across the displayed products. Thus the same labels cannot certify graph minimality on those masks. For each tile two candidate cliques give 36 choices of left representatives. Every choice blocks an entire right candidate from a single certified product. These are graph obstructions on the deposited labels. At $(1/2,0)$ an explicit unbiased ray misses both label unions in the fixed gauge. This obstructs extending these unchanged lists to the full parameter domain. The full-family witness of `MUB-29` uses tile-dependent labels. End-to-end Mathlib verification of the phase-difference checker remains open.

**Lean / Computational / Receipt Pointers** [Two-product note, numerical reports and commands](../manuscripts/forced-rays/local-replacement/region-pairs/README.md) · [Conditional four-basis theorem](../manuscripts/forced-rays/local-replacement/region-pairs/QuartetLanding.lean)

## MUB-29 · A returned cross entry throughout the Fourier family

**Statement** For every normalized Fourier-family reference and any two completing bases, there are column indices whose squared overlap differs from $1/6$ by more than $1/40{,}000$.

**Holds On (Terms)** The verified ray-to-label cover on every active tile, the exact graph witnesses, and transport by a common unitary or conjugation. Cárdenes Wuttig and Tindall's classification supplies a Fourier-family transition in a triple contained in any hypothetical quartet.

**Discharges / Extends** An absent cross edge returns the two original column indices. Combined with the imported classification and the product triple this gives $N(6)=3$ on those classification terms. The number of label products per tile is at most the number of labels, which never exceeds 217 in the deposit.

**Counterexamples / Excluded Scope** The boundary ray of `MUB-28` obstructs reuse of its two fixed label lists on the whole torus. Full kernel replay of the geometric witnesses and the classification are separate obligations.

**Lean / Rust / Receipt Pointers** [Indexed witness theorem, symmetry proof and receipts](../manuscripts/forced-rays/local-replacement/fourier-witness.md)

## MUB-30 · Sharp discrepancy for four direct product bases

**Statement** The minimum of the maximum absolute cross-probability discrepancy from $1/6$ is $1/18$ over ordered quadruples of direct qubit–qutrit product bases.

**Holds On (Terms)** Fix a common factorization of $\mathbb C^6$. Each basis contains every product of the two columns of its qubit basis with the three columns of its qutrit basis. The maximum uses all 216 entries between distinct bases.

**Discharges / Extends** The Gram matrix of the four qubit axes forces one squared product overlap of at least $2/9$. Tetrahedral axes paired with four mutually unbiased qutrit bases attain the minimum.

**Counterexamples / Excluded Scope** The attaining example rules out a strict universal gap of $1/18$. The lower-bound argument uses the Cartesian choice of columns within each basis. The unrestricted gap at $1/40$ remains open.

**Lean / Rust / Receipt Pointers** [Analytic proof](../notes/what_remains.md#a-sharp-benchmark-for-four-direct-tensor-product-bases) · [Rust replay of the attaining configuration](../research/quantitative-gap/direct-product-replay.md)
