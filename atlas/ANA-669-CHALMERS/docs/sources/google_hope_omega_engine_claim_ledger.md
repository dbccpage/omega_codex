Claim Ledger: Google DeepMind HOPE Reconstruction & Omega-HOPE Pseudoinverse Advancement
========================================================================================

**Paper Key:** `005_mind_and_consciousness/000_google_hope`  

**Paper ID stem:** `001_google_hope_omega_engine`  
**Series:** 100_mathematical_foundations / 001_google_hope  
**Package path:** `omega_engine/research/published/100_mathematical_foundations/001_google_hope/`  
**Source arXiv:** arXiv:2607.21366v1  
**Status:** ALGORITHM_PROPOSAL / FUSED_CLAIM_LEDGER / NUMERICAL_REGRESSION_PASSED  
**Date:** 2026-07-26  
**AuthorityEffect:** `None`  

### Fusion note

This is the **single** master claim ledger for the HOPE package. It replaces the former series-root duplicates:

* `100_mathematical_foundations/001_google_hope_claim_ledger.md` (removed)
* `100_mathematical_foundations/001_google_hope_omega_engine_claim_ledger.md` (removed; content was byte-identical)

Claims below bind the three co-located papers:

| Paper | Path |
|---|---|
| Control law / main | [`001_google_hope_omega_engine.md`](./001_google_hope_omega_engine.md) |
| Mathematical attack memo | [`001_google_hope_omega_engine_mathematical_attack.md`](./001_google_hope_omega_engine_mathematical_attack.md) |
| Pseudoinverse correction note | [`001_google_hope_omega_engine_pseudoinverse_correction.md`](./001_google_hope_omega_engine_pseudoinverse_correction.md) |

Regression evidence paths are package-local (no series `_code/` prefix).

---

Master Claim Ledger Table
-------------------------

| Claim ID | Claim | Claim type | Source location | Source status | Omega status | Evidence | Assumptions | Residuals | Disposition |
|---|---|---|---|---|---|---|---|---|---|
| `HOPE-SRC-001` | Neuron function $f_i(\mathbf{x}) = w_{\text{out}, i} \Psi(\widetilde{\mathbf{w}}_{\text{in}, i} \cdot \widetilde{\mathbf{x}})$ lifts active neuron to operator space $\mathcal{H}$. | `SOURCE_DEFINITION` | Source Section 3, Eq. (2) | SOURCE_DEFINITION | EXTRACTED | Function definition | Non-linear activation $\Psi$ | None | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-002` | Outer product factorization $\langle f_i, f_j \rangle_{\mathcal{H}} = K_{\text{out}}(i,j) K_{\text{in}}(i,j)$ holds for rank-1 tensor layers. | `SOURCE_THEOREM` | Source Section 5, Eqs. (31)–(33) | SOURCE_THEOREM | EXTRACTED | Expectation algebra | Factorized weights | None | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-003` | ReLU activation self-kernel $K_{\text{in}}(i,i)$ has closed-form evaluation under Gaussian surrogate. | `SOURCE_THEOREM` | Source Main Eq. (3); App. E.2, Eq. (79) | SOURCE_THEOREM | EXTRACTED | Gaussian integral evaluation | Gaussian surrogate $P_{\mathcal{X}}$ | $R_{\text{surr}}$ | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-004` | Pruning norm loss is $\Delta \mathcal{E}_{\text{prune}}(k) = \|f_k\|_{\mathcal{H}}^2 = K_{\text{out}}(k,k) K_{\text{in}}(k,k)$. | `SOURCE_THEOREM` | Source Section 6.3, Eq. (6) | SOURCE_THEOREM | EXTRACTED | Operator norm evaluation | Zeroing neuron $k$ | None | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-005` | Realizable single-neuron parent set is $\mathcal{N} = \{w_{\text{out}} \Psi(\widetilde{\mathbf{w}}_{\text{in}} \cdot \widetilde{\mathbf{x}})\}$. | `SOURCE_DEFINITION` | Source Section 7.1, Eq. (7) | SOURCE_DEFINITION | EXTRACTED | Manifold definition | Single-neuron architecture | $R_{\text{real}}$ | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-006` | Exact parent direction maximizes normalized inner product $\max_{\mathbf{u}} \frac{\langle f_i+f_j, f_p(\mathbf{u})\rangle}{\|f_p(\mathbf{u})\|}$. | `SOURCE_THEOREM` | Source Section 7.1.1, Eq. (10) | SOURCE_THEOREM | EXTRACTED | Direction objective derivation | Non-zero parent norm | $R_{\text{dir}}$ | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-007` | Linearized eigenvector proposal $\widehat{\mathbf{u}}$ approximates optimal direction near $\rho = 1$. | `SOURCE_APPROXIMATION` | Source Section 7.1.1, Eqs. (11), (14) | SOURCE_APPROXIMATION | EXTRACTED | Eigenvector expansion | High correlation $\rho \approx 1$ | $R_{\text{dir}}$ | ACCEPTED_APPROXIMATION |
| `HOPE-SRC-008A` | Pairwise published HOPE scale $s_H = \frac{a + b E}{2 E + b}$ (for $m=2$). | `SOURCE_EXPLICIT` | Source Section 7.1.2, Eqs. (12)–(13) | SOURCE_THEOREM | EXTRACTED | Least-squares derivation ($m=2$) | Non-zero parent direction | $R_{\text{desc}}$ | SOURCE_EXPLICIT ($m=2$) |
| `HOPE-SRC-008B` | $m$-way HOPE scale $s_H = \frac{a + b E}{m E + b}$ (for $m > 2$). | `OMEGA_GENERALIZATION` | Omega Engine Extension | OMEGA_DERIVED | EXTRACTED | $m$-way least-squares extension | $m \ge 2$ split | $R_{\text{desc}}$ | OMEGA_GENERALIZATION |
| `HOPE-SRC-009` | Frobenius scale split assigns $w_{\text{out}, p} = \sqrt{s_p^*} \mathbf{v}_{\text{out}}$ and $\widetilde{\mathbf{w}}_{\text{in}, p} = \sqrt{s_p^*} \mathbf{v}_{\text{in}}$. | `SOURCE_DEFINITION` | Source Section 7.2.1, Eq. (15) | SOURCE_DEFINITION | EXTRACTED | Parameter reconstruction | Balanced weight norms | $R_{\text{desc}}$ | ACCEPTED_SPECIFICATION |
| `HOPE-SRC-010` | Batch Normalization reconstruction matches combined mean and variance over running batch statistics. | `SOURCE_THEOREM` | Source Section 7.2.2, Eqs. (16)–(18); App. D | SOURCE_THEOREM | EXTRACTED | BN statistic matching | Running mean/var statistics | $R_{\text{desc}}$ | ACCEPTED_SPECIFICATION |
| `HOPE-C15` | Completeness of $L_2$ guarantees that the best realizable parent neuron exists in non-convex $\mathcal{N}$. | `SOURCE_CLAIM` | Source Appendix B | CONTRADICTED | CONTRADICTED | Ambient space completeness vs non-convex manifold $\mathcal{N}$ | None | $R_{\text{attain}}$ | CONTRADICTED_PROOF_GAP |
| `HOPE-C16` | Neuron merging acts as the inverse of feature splitting and preserves network linear geometry ($M_{\text{HOPE}} \circ S_2 = I$). | `SOURCE_CLAIM` | Source Section 7.1 | CONTRADICTED | CONTRADICTED | $M_{\text{HOPE}} \circ S_2 = \frac{1}{2}I$ signal deletion proof | Equal split $S_2(f)=(f/2, f/2)$ | $R_{\text{exec}}$ | CONTRADICTED_AT_SOURCE |
| `HOPE-OMG-001` | Pairwise equal split $S_2(f) = (f/2, f/2)$ under published scale $s_H$ exhibits $D_{\text{diag}} = 0$ while deleting $50\%$ of executable signal ($R_{\text{exec}} = \frac{1}{2}\|f\|_H$). | `OMEGA_DERIVATION` | Main §1.1; Pseudoinverse note §1; Attack memo §3 | OMEGA_DERIVED | OMEGA_LOCAL_REGRESSION | Float64 PyTorch regression [`experiment_1_split_merge_test.py`](./experiment_1_split_merge_test.py) | Equal function-preserving split | $R_{\text{exec}}$ | PROVEN_LOCAL_REGRESSION |
| `HOPE-OMG-002` | Moore-Penrose Pseudoinverse Lift scale $t_\dagger^* = \frac{m a + b E}{E + b}$ achieves exact $100\%$ signal recovery ($R_{\text{exec}} = 0$) on equal splits. | `OMEGA_DERIVATION` | Main §1.2; Pseudoinverse note §3.2 | OMEGA_DERIVED | OMEGA_LOCAL_REGRESSION | Pseudoinverse scale derivation & [`experiment_1_split_merge_test.py`](./experiment_1_split_merge_test.py) | $\nabla_m^\dagger = \frac{1}{m} \Delta_m$ lift | None | PROVEN_LOCAL_REGRESSION |
| `HOPE-OMG-003` | Aggregate Execution scale $t_\Sigma^* = \frac{c + b E}{E + b}$ minimizes $\|F - t\psi\|^2 / (E+t)^2$ in $\mathcal{H}$. | `OMEGA_DERIVATION` | Main §1.2; Pseudoinverse note §3.3; Attack memo §1 | OMEGA_DERIVED | OMEGA_LOCAL_REGRESSION | Aggregate scale derivation & package regressions | Aggregate execution error minimization | None | PROVEN_LOCAL_REGRESSION |
| `HOPE-OMG-004` | Scale amplitude difference $t_\dagger^* - t_\Sigma^* = \frac{\sum_{r<s} \|f_r - f_s\|^2}{E + b} \ge 0$ matches unequal collinear split metrics. | `OMEGA_DERIVATION` | Main §1.2; Pseudoinverse note §3.4 | OMEGA_DERIVED | OMEGA_LOCAL_REGRESSION | Analytical difference formula & regression run | Collinear unequal split | None | PROVEN_LOCAL_REGRESSION |
| `HOPE-OMG-005A` | Function-preserving Conv-BN-ReLU split/merge amplitude recovery under pseudoinverse scale factor $t_\dagger^*$ achieves $0.000000\%$ exact output recovery vs $22.32\%$ distortion under published scale $s_H$. | `OMEGA_LOCAL_REGRESSION` | Main §2; Pseudoinverse note §4 | OMEGA_DERIVED | OMEGA_LOCAL_REGRESSION | [`experiment_2_conv_bn_relu_test.py`](./experiment_2_conv_bn_relu_test.py) | Net2WiderNet channel duplication | None | PROVEN_EQUAL_SPLIT_AMPLITUDE_ONLY |
| `HOPE-OMG-005B` | Full constrained-parent HOPE descent (direction optimization, non-collinear parent reconstruction, running BN state updates). | `OMEGA_SPECIFICATION` | Core Verdict §4 | OMEGA_SPECIFIED | UNTESTED | Pending full parent optimization & non-collinear Conv-BN-ReLU suite | General non-collinear parent manifold | $R_{\text{realize}}$, $R_{\text{desc}}$ | UNTESTED_NOT_ESTABLISHED |

AuthorityEffect: None.
