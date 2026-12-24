# Independent One-Ray & Quartet Gap Analysis for Complex Dimension Six (`801984fe0e`)

**Statement.** On complex dimension six, the existence of a common unbiased unit vector for a unitary triple $(I_6, A, B)$ is equivalent to the existence of a Hermitian $6 \times 6$ matrix $X$ satisfying $\operatorname{tr}(X) = 0$, $X^2 = 4X + 5I_6$, and $\operatorname{diag}(B_r^* X B_r) = 0$ for $r \in \{0,1,2\}$. Excluding `IsUnbiasedQuadMatrix ![1, A, B] X` for all exact triples directly supplies strict positivity of `q6ResidualPoly` and wires through `QuantGapHeightProof` and `selectWitnessIndex` to `GlobalGapWitness q6Eta` ($\eta = 10^{-6379\cdot 9^{156}}$) without any `ExactTripleClockTerms` hypothesis; any pure $C^0$/$C^1$ projection or low-order moment closure fails by exact countermodels, leaving coupled torus infeasibility $|z| = |A^*z| = |B^*z| = \mathbf{1}$ open without triple classification.

**Holds on (terms).** Four ordered $6\times 6$ unitary matrices $B_0, B_1, B_2, B_3 \in U(6)$ modulo left unitary gauge $B_0^*$; exact or rationally enclosed probabilities on the 126 retained pairs of `tupleAt`; and for downstream global witnessing, the unproved premise $\forall A, B \in U(6),\ \operatorname{MatrixMUBFamily}\ ![1, A, B] \implies \neg\exists X,\ \operatorname{IsUnbiasedQuadMatrix}\ ![1, A, B]\ X$.

**Discharges / extends.** Mechanizes the spectral-free equivalence `MUB.isUnbiasedQuadMatrix_iff_common_ray`, positive-residual bridge `q6ResidualPoly_pos_of_no_quad_matrix`, height composition `exists_gt_two_eta_of_no_quad_matrix` and `q6_global_gap_witness_of_no_quad_matrix`, finite original-order interval selector `q6_select_witness_of_no_quad_matrix`, and structural $C^0$/$C^1$ lemmas (`mub_diag_orthogonality`, `diag_sq_eq_five_of_quad_matrix`, `cubic_trace_gap_identity`). Replaces direct dependence on `ExactTripleClockTerms` in `OneRayQuadBridge.lean`.

**Counterexamples / excluded scope.** Does not establish $\neg\exists X,\ \operatorname{IsUnbiasedQuadMatrix}\ ![1, A, B]\ X$, $\mathcal{V} = \emptyset$, or a classification-free quartet lower bound $S_4 \ge \gamma > 0$. Pure $C^0$/$C^1$ projection routes are refuted by orthogonal 5D subspaces $D_0,D_1,D_2 \subset (6P-I_6)^\perp$; naive $k=1$ Welch and moment bounds fail on $d=4,5$ positive controls and random $d=6$ unitaries; cross-basis doubly stochasticity is an unmechanized prose corollary; DFT commutator defects and alternating anticommutator kernels were checked numerically on sampled dimensions ($d=3..8$), not generalized analytically beyond Fourier/even-$d$ matrices.

**Lean / Rust / receipt pointers.** [OneRayQuadBridge.lean](../../../../../fm/lean/Math/MUB/OneRayQuadBridge.lean) · [QuantGapWitness.lean](../../../../../fm/lean/Math/MUB/QuantGapWitness.lean) · [Mirror: OneRayQuadBridge.lean](../../implementation/lean4/OneRayQuadBridge.lean) · [Quantitative proof](proof.md) · [Slice C stall](slice_C_stall.md) · [README](README.md)

---

## 1. Mathematical Argument First

### 1.1 Exact One-Ray Equivalence & Lean Composition (Kernel-Verified)
Let $B_0, B_1, B_2, B_3 \in U(6)$ be any four ordered orthonormal bases of $\mathbb{C}^6$. Left-multiplying all four by $B_0^*$ preserves all pairwise squared overlaps and maps the first three bases to $(I_6, A, B) = (I_6, B_0^* B_1, B_0^* B_2)$ and the initial column of $B_3$ to $v = (B_0^* B_3)_{\cdot,0}$. At a zero of the 156-variable degree-8 integer residual `q6ResidualPoly` on `Cube156` ($[-1,1]^{156}$), `QuantGapReduction.evalReal_q6ResidualPoly_eq_zero_iff` characterizes zeros precisely as exact MUB triples $(I_6, A, B)$ together with a unit vector $v \in \mathbb{C}^6$ unbiased to all three bases.

For any triple $(I_6, A, B)$ in $\mathbb{C}^6$, define the predicate `IsUnbiasedQuadMatrix ![1, A, B] X` for $X \in M_6(\mathbb{C})$:
$$X^* = X, \qquad \operatorname{tr}(X) = 0, \qquad X^2 = 4X + 5I_6, \qquad \operatorname{diag}(B_r^* X B_r) = 0 \quad (r = 0, 1, 2).$$

**Theorem 1 (`MUB.isUnbiasedQuadMatrix_iff_common_ray`, kernel-verified without `sorryAx`).** For any unitary pair $(A, B)$, there exists $X \in M_6(\mathbb{C})$ satisfying `IsUnbiasedQuadMatrix ![1, A, B] X` if and only if there exists a unit vector $v \in \mathbb{C}^6$ mutually unbiased to $(I_6, A, B)$.
- *($\Leftarrow$)* Put $P = vv^*$ and $X = 6P - I_6$. Then $X^* = X$, $\operatorname{tr}(X) = 6 - 6 = 0$, $X^2 = 36P^2 - 12P + I_6 = 24P + I_6 = 4(6P - I_6) + 5I_6 = 4X + 5I_6$, and $(B_r^* X B_r)_{ii} = 6|\langle b_{r,i}, v\rangle|^2 - 1 = 0$.
- *($\Rightarrow$, spectral-free elementary verification)* Set $P = \frac{1}{6}(X + I_6)$. Then $P^* = P$, $\operatorname{tr}(P) = 1$, $P^2 = P$, and $(B_r^* P B_r)_{ii} = 1/6$ for $r \in \{0,1,2\}$. In particular $P_{00} = 1/6$, so $v_i := \sqrt{6} P_{i,0}$ has $\|v\|_2^2 = 6(P^* P)_{00} = 6 P_{00} = 1$. Writing $Q := P - vv^*$ gives
  $$\operatorname{tr}(Q^* Q) = \operatorname{tr}(Q^2) = \operatorname{tr}(P) - 2\operatorname{tr}(P vv^*) + \operatorname{tr}(vv^* vv^*) = 1 - 2\cdot 6(P^3)_{00} + 1 = 0,$$
  whence $Q = 0$, $P = vv^*$, and $|\langle b_{r,i}, v\rangle|^2 = (B_r^* P B_r)_{ii} = 1/6$.

**Theorem 2 (`MUB.q6_global_gap_witness_of_no_quad_matrix` & `MUB.q6_select_witness_of_no_quad_matrix`, kernel-verified).** Assuming
$$\forall A,B \in U(6),\ \operatorname{MatrixMUBFamily}\ ![1, A, B] \implies \neg\exists X,\ \operatorname{IsUnbiasedQuadMatrix}\ ![1, A, B]\ X,$$
`q6ResidualPoly > 0` holds everywhere on `Cube156` (`q6ResidualPoly_pos_of_no_quad_matrix`), so `QuantGapHeightProof.q6ResidualPoly_heightTerms`, `QuantGapWitness.exists_gt_two_eta_of_heightTerms`, and `QuantGapWitness.q6_global_gap_witness_of_heightTerms` yield:
1. A retained probability deviating by more than $2\eta$ (`exists_gt_two_eta_of_no_quad_matrix`);
2. `GlobalGapWitness q6Eta` with $\eta = 10^{-6379\cdot 9^{156}}$ (`q6_global_gap_witness_of_no_quad_matrix`);
3. End-to-end original-order finite index selection via `selectWitnessIndex`, `selectWitnessIndex_some`, and `selectWitnessIndex_sound` (`q6_select_witness_of_no_quad_matrix`).

None of these theorems takes `ExactTripleClockTerms` as a hypothesis (note: `OneRayQuadBridge` imports `QuantGapWitness` for `q6Eta`, `selectWitnessIndex`, and `exists_gt_two_eta_of_heightTerms`, which transitively imports `QuantGapTriples`, while all theorems depend only on $\neg\exists X,\ \operatorname{IsUnbiasedQuadMatrix}\ ![1, A, B]\ X$ and standard Lean axioms).

### 1.2 New Structural Lemmas & Discovered Pair-Algebra Defect
1. **$C^0$ Orthogonality (`MUB.mub_diag_orthogonality`, Lean-verified):** For any MUB pair $(U, V)$ in $\mathbb{C}^6$, the 5D traceless Hermitian diagonal subspaces $\mathcal{D}_r = \{B_r \operatorname{diag}(d) B_r^* : d \in \mathbb{R}^6, \sum d_i = 0\}$ satisfy $\operatorname{tr}(D_U D_V) = \frac{1}{6}(\sum a_i)(\sum b_j) = 0$. Hence $\dim_{\mathbb{R}}(\mathcal{D}_0 \oplus \mathcal{D}_1 \oplus \mathcal{D}_2) = 15$ and $\mathcal{W} = (\mathcal{D}_0 \oplus \mathcal{D}_1 \oplus \mathcal{D}_2)^\perp \subset \mathcal{H}_0(\mathbb{C}^6)$ has dimension $35 - 15 = 20$.
2. **$C^1$ Row-Norm Identity (`MUB.diag_sq_eq_five_of_quad_matrix`, Lean-verified; cross-basis corollary unmechanized):** In Lean, any $X$ satisfying `IsUnbiasedQuadMatrix B X` obeys the same-basis diagonal identity `((B r).conjTranspose * (X * X) * B r) i i = 5`, equivalently $\sum_{j\neq i} |(B_r^* X B_r)_{ij}|^2 = 5$ and $\|X\|_F^2 = 30$. As an unmechanized prose corollary, $(B_r^* X B_s)_{ij} \mapsto \frac{1}{5}|(B_r^* X B_s)_{ij}|^2$ is doubly stochastic for every $r, s \in \{0,1,2\}$ (zero on the diagonal when $r=s$).
3. **$C^1$ Cubic Eigenvalue-Gap Identity (`MUB.cubic_trace_gap_identity`, Lean-verified):** For any traceless spectrum $\lambda \in \mathbb{R}^6$ ($\sum \lambda_i = 0$, $\sum \lambda_i^2 = 30$), Cauchy–Schwarz gives $|\lambda_i| \le 5$ and
   $$120 - \sum_{i=0}^{5} \lambda_i^3 = \sum_{i=0}^{5} (5 - \lambda_i)(\lambda_i + 1)^2 \ge 0,$$
   with equality iff $\lambda \in \{5, -1\}^6$ (multiplicities $1, 5$). Numerically on $\mathcal{W} \cap \{X : \operatorname{tr}(X^2) = 30\}$ for the $d=6$ tensor triple and two deformed Fourier triples $(I, K_\xi, V)$, $\max \operatorname{tr}(X^3) \approx 107.33, 113.62, 114.73 < 120$ (vs $60 = 5\cdot 4\cdot 3$ and $\min \|X^2 - 3X - 4I\|_F^2 \approx 2.67\times 10^{-29}$ at the $d=5$ control).
4. **Commutator and Anticommutator Rank Defect (`fugu-ultra-v2.0` + `fugu-max`, checked numerically across $d=3..8$):**
   - For $B_0=I, B_1=A$ ($H = \sqrt{d}A$), linearizing $i[\mathcal{D}_0, \mathcal{D}_1]$ over $\mathcal{T} = \{T \in \mathbb{R}^{d\times d} : T\mathbf{1}=T^T\mathbf{1}=0\}$ ($\dim (d-1)^2$) gives $\operatorname{rk}(i[\mathcal{D}_0, \mathcal{D}_1]) = (d-1)^2 - \delta(H)$, where $\delta(H)$ is the Tadej–Życzkowski Hadamard defect $\sum_n H_{jn}\overline{H_{kn}}(T_{jn}-T_{kn}) = 0$. For Fourier matrices $F_d$, the defect $\delta(F_d) = \sum_{\ell=1}^{d-1}(\gcd(\ell, d) - 1)$ evaluates to $(0, 1, 0, 4, 0, 5)$ for $d=3..8$, giving commutator ranks $(d-1)^2 - \delta(F_d) = (4, 8, 16, 21, 36, 44)$ (verified via exact numerical SVD across $d=3..8$).
   - For the anticommutator $\Phi_+: T \mapsto \{D_0, D_1\}$, $M \in (\mathcal{D}_0 \oplus \mathcal{D}_1)^\perp \cap (\operatorname{im}\Phi_+)^\perp \iff \operatorname{Re}((MA)_{jn}\overline{A_{jn}}) = 0$ for all $j, n$. On all tested even-$d$ Hadamards (`d=4`: `5/9`, `d=6`: `20/25` on Fourier/circulant/random and `16/25` on Tao $S_6$, `d=8`: `37/49` DFT / `45/49` random BFGS) $\Phi_+$ is rank-deficient, whereas $d=5,7$ achieve full rank (`16/16`, `36/36`). On $F_d$ for even $d$, the self-conjugate frequency $\ell = d/2$ yields the alternating-row-sum kernel $T_{jn} = a_j (-1)^n$ with $a_j + a_{j+d/2} = 0$ (`d/2` dimensions; residual `~1e-16` for $d=4,6,8$).

### 1.3 Exact Missing Inference (Open Global Obstruction)
Both `fugu-ultra-v2.0` and `fugu-max` converge on the same boundary:
1. **Why projection & spectral arguments fail ($C^0$/$C^1$ countermodel):** Take an arbitrary rank-1 projector $P = vv^*$ in $\mathbb{C}^6$ and put $X = 6P - I_6$. Inside $X^\perp \subset \mathcal{H}_0(\mathbb{C}^6)$ ($\dim_{\mathbb{R}} = 34$), pick three (or four) mutually orthogonal 5D subspaces $D_0, D_1, D_2 \subset X^\perp$ ($15 \le 34$) and let $\Pi_r$ be orthogonal projection onto $\mathbb{R} I_6 \oplus D_r$. Then $\Pi_r(X) = 0$, $\Pi_r \circ \Pi_s(M) = \frac{\operatorname{tr} M}{6} I_6$ ($r\ne s$), $X^2 = 4X + 5I_6$, $\operatorname{tr}(X^2)=30$, and $\operatorname{tr}(X^3)=120$ all hold identically (verified to `< 1e-12` numerically). Thus projection identities, orthogonality, and quadratic/cubic identities on $X$ cannot obstruct without the MASA algebra relations ($D_r$ commutative rank-1 projector span) and Bargmann 3-cycle phases.
2. **Exact $C^2$ faithful reduction (`fugu-max`):** Enforcing full MASA projector relations ($\sum_i P_{r,i} = I_6$, $P_{r,i} P_{r,i'} = \delta_{ii'} P_{r,i}$) together with Bargmann 3-cycles $\Delta_{ijk} = \langle e_i, a_j \rangle \langle a_j, b_k \rangle \langle b_k, e_i \rangle$ reduces faithfully back to the coupled torus feasibility system:
   $$\exists z \in \mathbb{T}^6:\qquad |A^* z| = (1,\dots,1) \quad\text{and}\quad |B^* z| = (1,\dots,1).$$
   All polynomial projector overlaps in $X$ and $P_{r,i}$ reduce to identities satisfied for every $z \in \mathbb{T}^6$ (verified on the $d=4, 5$ positive controls). Ruling out this torus system for every complex Hadamard triple $(I_6, A, B)$ without importing triple classification or computer-assisted coverage remains the exact unresolved inference.

### 1.4 Track 3 Falsification Axes
- **Normalization / frame potential:** Claimed quartet exclusions via `Job 2 B4` ($\mathcal{FP} = 36 < 96$) conflate $k=1$ Welch ($N^2/d = 96$) with $k=2$ ($2N^2/(d(d+1)) = 192/7 \approx 27.43 < 36$). `Job 2 B1` fails on random $d=6$ unitaries ($10.83 + 0.71i$ vs $24$) and $d=2$ ($5$ vs $14$).
- **Phase & permutation gauges:** Left multiplication $B_r \mapsto U B_r$ leaves all $|(B_r^* B_s)_{ij}|^2$ invariant (`origProb_left_unitary`). Conversely, *independent* row dephasing of $(B_0, B_1)$ breaks cross overlaps (two dephased Hadamards with all-ones first column give $|(H^* K)_{00}|^2 = 36$, probability $1$; see [slice_C_stall.md](slice_C_stall.md)). Right column phases leave squared overlaps unchanged, and `tupleAt`/`selectWitnessIndex` preserve the input permutation order to return original $(r < s, i, j)$.
- **Exact vs. approximate inputs:** Vanishing of `q6ResidualPoly` separates only *exact* MUB triples plus an *exact* common ray; lifting to arbitrary ordered unitaries requires `QuantGapHeightProof` over `Cube156` (`η = 10^(-6379·9^156)`) and rational enclosures of width $\le \eta/2$ for `selectWitnessIndex`. On local box certificates (`DeltaBandCoverCert`), local exclusion does not yield a global bound without an unproven landing map `hLand`.
- **$d=4, 5$ positive controls:** Complete $d+1$ MUBs exist at $d=4, 5$; at $d=5$ the torus feasibility solver finds `20` exact unbiased rays ($\min \|X^2 - 3X - 4I\|_F^2 \approx 2.67\times 10^{-29}$), and `Job 2 B4` gives $\mathcal{FP} = 28 < 64$ ($d=4$) and $\mathcal{FP} = 32 < 80$ ($d=5$), disqualifying any dimension-blind inequality.

---

## 2. Hypothesis Ledger (`801984fe0e2d9a5821b9237079d8379bd5d9efd9`)

- **Atlas packet (`omega_memory.py build-packet "MUB Q6-REDUCE Q6-HEIGHT Q6-SYMMETRY Q6-WITNESS" --token-budget 3000`):** Snapshot `27fd981d06bc7ea03b2a2c638846dbaf33e18a87`, `estimated_tokens_used = 121`, `included_result_cards = []` (the `Q6-*` claims are registered in `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/paper/dag/derivations_dag.json` rather than active PostgreSQL `DER` sections).
- **Lean module hypotheses at `801984fe0e` (plus `OneRayQuadBridge.lean`):**

| Module | Key Declarations | Hypotheses / Terms Consumed |
|---|---|---|
| `QuantGapReduction.lean` | `origProb_left_unitary`, `evalReal_q6ResidualPoly_eq_zero_iff`, `q6ResidualPoly_totalDegree_le` ($\le 8$), `q6ResidualPoly_l1Norm_le` ($\le 376{,}692{,}271 < 10^9$) | Unconditional (`(B a)ᴴ * B a = 1` for unitaries; standard axioms only) |
| `QuantGapTriples.lean` | `HasOrderThreeClockSymmetry`, `OrderThreeTripleSymmetry`, `SunTheorem82Terms`, `ExactTripleClockTerms`, `clock_bridge_no_unbiased_vector`, `q6ResidualPoly_pos_on_cube` | Consumes `ExactTripleClockTerms` (imported Cárdenes Wuttig–Tindall §III.1 symmetry coverage + Sun Theorem 8.2) |
| `QuantGapHeightProof.lean` | `q6AlgebraicHeightTerms_of_pos`, `q6ResidualPoly_heightTerms` | Unconditional on `(∀ x : Cube156, 0 < evalReal F x)` with `totalDegree ≤ 8` and `l1Norm < 10^9` |
| `QuantGapWitness.lean` | `exists_gt_two_eta_of_heightTerms`, `q6_global_gap_witness_of_heightTerms`, `q6_global_gap_witness`, `q6_global_gap_witness_of_clock`, `selectWitnessIndex_some`, `selectWitnessIndex_sound` | `exists_gt_two_eta_of_heightTerms` / `q6_global_gap_witness_of_heightTerms` take any `Q6AlgebraicHeightTerms`; `q6_global_gap_witness_of_clock` consumes `ExactTripleClockTerms`; `selectWitnessIndex` consumes enclosure width `≤ q6Eta / 2` |
| `DeltaBandTransfer.lean` | `local_exclusion_of_deltaBandCoverCert`, `indexed_witness_of_deltaBandCoverCert`, `globalGapWitness_of_deltaBandLanding`, `slice_collar_excludes_corner_box_delta` | Consumes `DeltaBandCoverCert Region γH γOrth γCross` (`γH, γCross ≥ 13δ`, `γOrth ≥ 6δ`, `0 < δ < 1/6`) + landing proof `hLand` (open globally) |
| `OneRayQuadBridge.lean` *(new)* | `isUnbiasedQuadMatrix_iff_common_ray`, `q6ResidualPoly_pos_of_no_quad_matrix`, `exists_gt_two_eta_of_no_quad_matrix`, `q6_global_gap_witness_of_no_quad_matrix`, `q6_select_witness_of_no_quad_matrix` | Consumes **only** `¬ ∃ X, IsUnbiasedQuadMatrix ![1, A, B] X` for exact MUB triples (zero `ExactTripleClockTerms` hypothesis) |

---

## 3. Omega $C^0 \to C^1 \to C^2$ Trajectory & Lift-Cost Charge

| Level | Report Retained | Class / Cost | Equal-Report / Different-Behavior Witness | Lift Charge Against Independent Global Proof |
|---|---|---|---|---|
| **$C^0$** | $\Pi_r(X)=0$, $\mathcal{D}_r \perp \mathcal{D}_s$, $\operatorname{tr}(X)=0$, $\operatorname{tr}(X^2)=30$ | 35D $\mathcal{H}_0(\mathbb{C}^6)$, 15D $\bigoplus \mathcal{D}_r$, 20D $\mathcal{W}$; 19-sphere $S_{30}$ | Four abstract 5D orthogonal subspaces fit in $\mathbb{R}^{35}$ ($20 \le 35$); generic $X \in \mathcal{W}\cap S_{30}$ gives $\|X^2-4X-5I\|_F^2 \approx 458.15 \neq 0$ | **Net global saving = 0:** forces inclusion in 20D $\mathcal{W}$ ($\text{dim}\ 35 \to 20$), but equal-$C^0$-report vectors exist outside the rank-1 cone (`458.15` defect) |
| **$C^1$** | $C^0$ + $X^2 = 4X + 5I_6$, $\Pi_r(X^2)=5I_6$, $120 - \operatorname{tr}(X^3) = 0$, $\Pi_r\Pi_s = \frac{\operatorname{tr}}{6}I$ | 15 independent real linear equations (20D $\mathcal{W}$) + 36 real quadratic equations from Hermitian $X^2=4X+5I_6$ ($6$ diag + $15\times 2$ off-diag); overdetermined at $d=4,5$ too | For any rank-1 $P = vv^*$, choose orthogonal 5D $D_0,D_1,D_2 \subset (6P-I)^\perp$ ($\dim 34$). All $\Pi_r(X)=0$, $\Pi_r\Pi_s = \frac{\operatorname{tr}}{6}I$, $X^2=4X+5I$ hold (`< 1e-12`), matching $d=4,5$ controls | **Net global saving = 0:** $C^1$ lift adds rank-1 spectral pinning $(5^{(1)},(-1)^{(5)})$ but cannot exclude `D_r` subspaces lacking MASA algebra structure |
| **$C^2$** | $C^1$ + abelian MASA generators $P_{r,i}$ + Bargmann 3-cycles $\Delta_{ijk}$ | Full MASA projector structure + 3-cycle phases $\leftrightarrow$ torus system $z \in \mathbb{T}^6, \|A^*z\|_\infty=\|B^*z\|_\infty=1$ | Positive controls at $d=4,5$ satisfy identical $C^2$ identities cleanly (`20` solutions in $d=5$); polynomial projector identities vanish identically on torus solutions | **Faithful equivalence, net elimination = 0:** recovers full triple/vector data on $\mathbb{T}^6$ without supplying a classification-free obstruction to `IsUnbiasedQuadMatrix` |

---

## 4. Multi-Model Audit Ledger

All OpenRouter calls checked `pricing.prompt == "0"` and `pricing.completion == "0"` at runtime; zero API keys printed. Earlier token-exhausted OpenRouter attempts (`8192`-token `nvidia/nemotron-3-ultra-550b-a55b:free`, `recursive/flint-v1.1:free`), HTTP `429` responses (`google/gemma-4-{26b,31b}-it:free`), and an incomplete `xhigh`/`16384`-token `fugu-ultra-v2.0` call were superseded by bounded-reasoning runs below.

| Role | Requested Model | Returned Model | Verdict & Key Contribution | Verified / Falsified Locally |
|---|---|---|---|---|
| **OR Free 1** (`job1_one_ray_r4`) | `nvidia/nemotron-3-ultra-550b-a55b:free` | `nvidia/nemotron-3-ultra-550b-a55b:free` | Spectrum $(5^{(1)},(-1)^{(5)})$, $\dim\mathcal{W}=20$, row-norm $5$, $T^{(r,s)}/5$ doubly stochastic; stalled honestly at coupling of $\widetilde{\mathcal{D}}_r$ algebras | Checked numerically on $d=4,5,6$; `A3` parenthetical `diag(X)=0 (i.e. X ∈ W)` noted as looser than `W` |
| **OR Free 2** (`job2_quartet_r4`) | `nvidia/nemotron-3.5-lightning:free` | `nvidia/nemotron-3.5-lightning:free` | Proposed cubic trace (`B1`), 4th-power CS (`B2`), cubic bound (`B3`), and $k=1$ Welch exclusion $\mathcal{FP}=36 < 96$ (`B4`) | **Falsified `B1, B3, B4`:** `B4` confused $k=1$ ($N^2/d=96$) with $k=2$ Welch bound ($2N^2/(d(d+1))=192/7 \approx 27.43 < 36$) and broke on $d=4$ ($\mathcal{FP}=28<64$) and $d=5$ ($\mathcal{FP}=32<80$); `B1` gave `24` vs `10.83+0.71i` on 4 random `d=6` unitaries; `B2` $\ge 1/d$ is weaker than $\ge 1$ |
| **OR Free 3** (`job3_falsifier`) | `nvidia/nemotron-3.5-super-vl:free` | `nvidia/nemotron-3.5-super-vl:free` | Broke `A2` (`B_0=B_1=B_2=I_6`), `B1` (`d=2`, `5` vs `14`), `B2` ($d$ vs $d^2$ typo), and `B3` ($216$ vs $36$ terms) | **Partially verified, plus falsified Model 3's own `A3` slip:** Model 3 wrote $X = 5vv^* - I$ (should be $6vv^* - I$) claiming $\sum |v_i|^2 = 6/5 \neq 1$; actually $|v_i|^2=1/6$ sums to $1$ |
| **Sakana 1** (`job4_fugu_ultra_r3`) | `fugu-ultra-v2.0` (`high`) | `fugu-ultra-v2.0` | Derived $\operatorname{rk}(i[\mathcal{D}_0,\mathcal{D}_1]) = (d-1)^2 - \delta(H)$ ($\delta(F_d)=\sum(\gcd(\ell,d)-1)$), constructed $C^0/C^1$ countermodel $D_0,D_1,D_2\subset (6vv^*-I)^\perp$, reduced to torus $|z|=|A^*z|=|B^*z|=\mathbf{1}$ | **Checked numerically on $d=3..8$:** DFT defect $\delta(F_d)=(0,1,0,4,0,5)$ and commutator ranks $(4,8,16,21,36,44)$ matched SVD; abstract countermodel residual `< 1e-12`; $d=5$ torus control (`20` solutions) matched |
| **Sakana 2** (`job5_fugu_max`) | `fugu-max` (`high`) | `fugu-max` | Derived cokernel equation $\operatorname{Re}((MA)_{jn}\overline{A_{jn}})=0$, even-$d$ alternating kernel $a_j + a_{j+d/2}=0$ ($\ell=d/2$), and faithful $C^2$ reduction of MASA + Bargmann 3-cycles to torus system | Alternating kernel & torus reduction **checked numerically** (`~1e-16` on $F_4,F_6,F_8$); caught swapped $d=6$ ranks (`F_6` is `20/25`, `S_6` is `16/25`, opposite of `fugu-max`'s prose) and `d=4` diagonal slip `diag(1,1,i,-i)F_4` |

---

## 5. Dependency & Failed-Inference DAG

- `Q6-REDUCE` (`evalReal_q6ResidualPoly_eq_zero_iff`) ──▶ `OneRayQuadBridge` (`isUnbiasedQuadMatrix_iff_common_ray`) ──[NEEDS: `¬∃X` torus infeasibility]──▶ `Q6-HEIGHT` (`q6ResidualPoly_heightTerms`) ──▶ `Q6-WITNESS` (`q6_global_gap_witness_of_no_quad_matrix`, `q6_select_witness_of_no_quad_matrix`, `η = 10^(-6379·9^156)`)
- **Failed Edge 1:** `Q6-REDUCE` ──[BLOCKED by $C^0$ subspaces / generic sphere $S_{30}$]──✘ `dim W = 20` rule-out (`4 × 5 = 20 ≤ 35`, generic $\|X^2-4X-5I\|_F^2 = 458.15$).
- **Failed Edge 2:** Quartet $S_4$ ──[BLOCKED by $k=2$ Welch bound (`192/7 < 36`) & `d=4,5` positive controls]──✘ `Job 2 B4` (`FP = 36 ≥ 96`).
- **Failed Edge 3:** Pairwise $\Pi_r \Pi_s = \frac{\operatorname{tr}}{6}I$ + $X^2=4X+5I$ ──[BLOCKED by `fugu-ultra-v2.0` countermodel $D_0,D_1,D_2 \subset (6P-I)^\perp$]──✘ $C^1$ projection exclusion.
- **Failed Edge 4:** Full MASA + Bargmann $\Delta_{ijk}$ ──[FAITHFUL EQUIVALENCE, no intermediate shortcut]──▶ Open torus feasibility $|z|=|A^*z|=|B^*z|=\mathbf{1}$ (verified invariant at $d=4, 5$).

---

## 6. Claim Hygiene Summary

1. **What this supports:**
   - Exact equivalence between ruling out a traceless Hermitian $X$ with $X^2 = 4X + 5I_6$ and $\operatorname{diag}(B_r^* X B_r) = 0$ and ruling out a common unbiased ray for $(I, A, B)$, wired in Lean 4 (`OneRayQuadBridge.lean`) through `exists_gt_two_eta_of_no_quad_matrix` and `q6_select_witness_of_no_quad_matrix` to `GlobalGapWitness q6Eta` ($\eta = 10^{-6379\cdot 9^{156}}$) without an `ExactTripleClockTerms` hypothesis.
   - Kernel-verified $C^0/C^1$ lemmas (`mub_diag_orthogonality`, `diag_sq_eq_five_of_quad_matrix`, `cubic_trace_gap_identity`), numerical Hadamard commutator/anticommutator defect structure on tested $d=3..8$ matrices, and explicit refutations of naive Welch-bound and $C^0$/$C^1$ projection-only exclusions.
2. **What this does not support:**
   - An unconditional or classification-free conclusion of $S_4 \ge \gamma > 0$ or $\mathcal{V} = \emptyset$ in complex dimension $6$.
   - Any inference from numerical anticommutator rank deficiency (`≤ 20/25` on tested $d=6$ Hadamards) or the unmechanized cross-basis doubly stochastic corollary to non-existence of a common unbiased ray.
3. **Narrowest defensible claim:**
   - Under `∀ A B, MatrixMUBFamily ![1, A, B] → ¬∃ X, IsUnbiasedQuadMatrix ![1, A, B] X`, `GlobalGapWitness q6Eta` and finite `selectWitnessIndex` selection hold in Lean 4 using only standard axioms `[propext, Classical.choice, Quot.sound]`; without triple classification or computer coverage, the obstruction reduces to infeasibility of the coupled torus system $|z| = |A^* z| = |B^* z| = \mathbf{1}$ across all $d=6$ complex Hadamard triples, and any $C^0$/$C^1$ projection-only route is refuted by explicit $D_0,D_1,D_2 \subset (6P-I)^\perp$ models.
4. **Next test needed:**
   - Seek algebraic or arithmetic invariants of an arbitrary complex Hadamard triple $(I_6, A, B)$ capable of obstructing $|z| = |A^* z| = |B^* z| = \mathbf{1}$ without strata classification, or verify `HasOrderThreeClockSymmetry` (`Q6-SYMMETRY`) from such invariants.
