# prose bundle for atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics

Part 1. Unique sources: 41.

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/.zenodo.json`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/.zenodo.json`
- sha256: `04f326dad06cd1f0676fd4a90ba907754d8b877590d0979b0ebe84b9438edad9`
- words: 247
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/zenodo_metadata.json`

```json
{
  "title": "Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics",
  "upload_type": "publication",
  "publication_type": "preprint",
  "description": "<p>A finite study of product-of-marginals retraction and its oblique tangent projector, distinguished from highest-order tensor components and nearest-product trace distance. Closed-system and finite-dilation Taylor estimates use declared norm and site budgets. Seven written-only results add finite-jump and mixed Hamiltonian/jump bounds, fixed finite autonomous dilation counterexamples, and a state-acceleration cross-term witness. Nonzero correlation distance alone does not imply entanglement; the two-qubit distance-greater-than-one criterion is attributed to Hall. Scalar Hodge and graded-square examples remain separate from the state-local semigroup coefficient; no quantum-to-cochain dynamics bridge is established. Fourteen ledger claims are mapped separately to numerical examples, seven written-only results, and seven stored conditional abstract Lean declarations. The stored historical replay and the new source-bound supplemental Lean census have separate scopes; no Zenodo deposit is asserted.</p> <p>This edition adds conditional residual-uncertainty and correction-budget analysis with exact scalar arithmetic witnesses. The new analytic consequences are written proofs; no new continuous-time Lean mechanization or numerical trajectory certificate is claimed.</p>",
  "creators": [
    {
      "name": "Carroll, Jeremy H.",
      "affiliation": "Independent Researcher"
    }
  ],
  "access_right": "open",
  "license": "cc-by-4.0",
  "rights": [
    {
      "id": "cc-by-4.0",
      "description": "Manuscript, figures, and documentation (LICENSE)."
    },
    {
      "id": "polyform-noncommercial-1.0.0",
      "description": "Source code, Lean files, notebooks, and release tooling (LICENSE-CODE)."
    }
  ],
  "keywords": [
    "product-state retraction",
    "oblique projection",
    "quantum correlations",
    "trace-norm defect",
    "higher-order tensor components",
    "simplicial cochains",
    "Hodge Laplacian",
    "graded square defect",
    "finite Hamiltonian dynamics",
    "Lean 4",
    "evidence boundaries"
  ],
  "publication_date": "2026-10-23",
  "version": "0.3.0",
  "language": "eng"
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/claim_ledger.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/claim_ledger.md`
- sha256: `a94769443ebb7a1e28cb677658a1569dd2448fc522e4c15bbaca446a71eb4011`
- words: 2201
- also_byte_identical:
  - `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics_claim_ledger.md`

```markdown
# PO-034 claim ledger

Technical preprint v0.1 (0.1.0), dated 2026-10-10. Authority effect: None.

A finite autonomous Hermitian dilation uses one fixed finite-dimensional
carrier, one fixed time-independent Hermitian Hamiltonian, and one fixed
initial total state to reproduce the entire trajectory for all t>=0.
The no-go claims do not address time-by-time or unrestricted time-dependent
dilations. Thirteen ledger claims include six written-only lemmas; the seven
stored conditional abstract Lean declarations cover only C1 and C2.

## **PO034-C1**: Product projector idempotence and marginals

**Type:** Theorem

On traceless Hermitian directions at a normalized product reference, P is idempotent, preserves single-site marginals, and projects onto the algebraic product tangent space. Full-rank densities permit the usual interior manifold interpretation.

**Scope:** Boundary feasibility is separate. The full-space software map is the derivative of the homogeneous extension.

**Numerical evidence:** `coda_higher_cell.k_cell_retraction.k_cell_tangent_projector`, `coda_higher_cell.k_cell_retraction.k_cell_normal_projector`, `coda_higher_cell.k_cell_retraction.verify_marginal_preservation`.

**Regression examples:**

- `code/tests/test_k_cell_retraction.py::test_tangent_projector_idempotence_and_marginals`
- `code/tests/test_k_cell_retraction.py::test_full_space_extension_derivative_and_tiny_trace_linearity`
- `code/tests/test_holonomy_defect_bridge.py::test_single_site_hamiltonian_has_zero_defect_velocity`
- `code/tests/test_holonomy_defect_bridge.py::test_two_site_interaction_defect_and_marginal_annihilation`
- `code/tests/test_holonomy_defect_bridge.py::test_3simplex_cochain_mapping_and_face_holonomies`

### **PO034-C1-NS**: Product projector marginal preservation and no-signalling holonomy bridge

The product tangent projector \(P\) preserves local single-site marginals (\(\operatorname{Tr}_{\setminus j}[P(Z)] = \operatorname{Tr}_{\setminus j}[Z]\)) while the normal defect projector \(Q\) has vanishing single-site marginal traces (\(\operatorname{Tr}_{\setminus j}[Q(Z)] = 0\)). Under two-site entangling Hamiltonian interactions on a simplicial cell, defect speed \(\nu = \|Q[H, \rho]\|_1 > 0\) accumulates boundary edge cochains and face holonomies without perturbing local marginals, matching Cycle 007 formal no-signalling (`LT-NS`), continuous \(U(1)\) torsion exclusion (`LT-U1`), and discrete rotation generators (`LT-A`). Mechanized formal completions are stored in `lean4/quantum_mechanics/` (`NoSignalling.lean`, `RotationGroups.lean`, `H011Circle.lean`).

**Lean scope:** Conditional abstract additive identities; trace/embedding laws are structure fields. No concrete matrix instantiation. Formal completions for LT-A, LT-U1, and LT-NS reside in lean4/quantum_mechanics (RotationGroups.lean, H011Circle.lean, NoSignalling.lean). Stored census only; no fresh build in this review.

## **PO034-C2**: One-site isolation and a distinct highest-order projector

**Type:** Theorem and counterexample

Q annihilates one-site Hamiltonian variations. Proper multi-site support need not be tangent: X1 X2 I3 at |000> has QL=L with trace norm 2. A separate projector R_k=product_j(I-E_j) annihilates reference-factorized proper-support variations.

**Scope:** Q is not R_k for k>2. Neither full support nor a nonzero component alone establishes genuine multipartite entanglement.

**Numerical evidence:** `coda_higher_cell.k_cell_retraction.verify_generalized_tangent_isolation`, `coda_higher_cell.k_cell_retraction.verify_1local_tangent_isolation`, `coda_higher_cell.k_cell_retraction.highest_order_correlation_projector`, `coda_higher_cell.k_cell_retraction.k_cell_boundary_face_projector`.

**Regression examples:**

- `code/tests/test_k_cell_retraction.py::test_one_site_tangent_isolation`
- `code/tests/test_k_cell_retraction.py::test_two_body_counterexample_and_highest_order_isolation`
- `code/tests/test_k_cell_retraction.py::test_full_support_can_commute`

**Lean scope:** One-site embedding identities and vectors explicitly assumed in im(P). No all-proper-support commutator theorem and no R_k formalization.

## **PO034-C3**: Finite-Hamiltonian short-time nonfactorization bound

**Type:** Analytic theorem

For a finite closed system, product initial state, and ||H||_infinity <= g for the whole Hamiltonian, D(t) >= nu*t - 2*(1+k^2)*g^2*t^2 >= nu*t - 6*k^2*g^2*t^2. For nu>0, t<=nu/(12*k^2*g^2) gives D(t)>=nu*t/2.

**Scope:** The code evaluates the weaker formula and compares actual analytic states numerically. Lemma 4.3a (PO034-C3a) is the closed-system site-budget refinement. Lemma 4.3b (PO034-C3b) is the finite-dilation extension. Lemma 4.3d (PO034-C3d) is the finite-jump coefficient with no Hamiltonian. Lemma 4.3e (PO034-C3e) places a bounded Hamiltonian beside that family. The code does not evaluate these lemmas. The mixed quadratic coefficient is \(2(1+k^2)(g+G)^2\). A strictly smaller mixed coefficient is not certified. Lemma 4.3f (PO034-C3f) shows that the state-acceleration bound cannot replace \((g+G)^2\) by \(g^2+G^2\). That lemma does not change the defect coefficient. Zero initial speed does not imply future factorization.

**Numerical evidence:** `coda_higher_cell.defect_bounds.short_time_k_party_defect_lower_bound`, `coda_higher_cell.defect_bounds.evaluate_k_party_trace_defect`.

**Regression examples:**

- `code/tests/test_defect_bounds.py::test_short_time_bound_against_analytic_ghz_state`
- `code/tests/test_defect_bounds.py::test_zero_initial_speed_does_not_imply_future_factorization`
- `code/tests/test_defect_bounds.py::test_classical_separable_state_has_defect_one`

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3a**: Closed-system site-budget refinement of the short-time bound

**Type:** Lemma

For \(H=\sum_\alpha h_\alpha\) on a closed finite system, with each Hermitian \(h_\alpha\) supported on a declared subset \(X_\alpha\), \(g\ge\|H\|_\infty\), and \(g_j=\sum_{\alpha:j\in X_\alpha}\|h_\alpha\|_\infty\), set \(\Gamma=g^2+g\sum_j g_j+\sum_{i\ne j}g_ig_j\). Then \(D(t)\ge\nu t-2\Gamma t^2\). If \(\nu>0\) and \(t\le\nu/(4\Gamma)\), then \(D(t)\ge\nu t/2\). The one-term decomposition \(h_1=H\) with declared support \(X_1=\sigma\) and \(g=\|H\|_\infty\) recovers \(\Gamma=(1+k^2)g^2\).

**Scope:** Package version remains 0.1.0. The global factor \(g\) stays in \(\Gamma\). A redundant decomposition can make \(\Gamma\) larger than the Theorem 4.3 coefficient. Removing \(g\) is not claimed. The reduced-subsystem statement is Lemma 4.3b, not this lemma.

**Witness:** Example 4.3a. For \(k=3\), \(H=X\otimes X\otimes I\), \(g=1\), support \(\{1,2\}\), one has \(g_1=g_2=1\), \(g_3=0\), \(\sum_j g_j=2\), \(\sum_{i\ne j}g_ig_j=2\), \(\Gamma=5\), and \(2\Gamma=10\), against \(2(1+k^2)g^2=20\). Counterexample 4.2a gives \(\nu=2\), so \(D(t)\ge2t-10t^2\) and \(D(t)\ge t\) on \(0\le t\le1/10\). The weaker Theorem 4.3 window is \(0\le t\le1/54\). The site-3 velocity has trace norm \(0\). The site-1 velocity has trace norm \(2|\sin(2t)|\), equal to \(2g_1\) at \(t=\pi/4\). The witness does not evaluate \(D(t)\). It is not a Python test.

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3b**: Reduced site-budget bound on a finite dilation

**Type:** Lemma

For a finite dilation on \(\sigma\sqcup\varepsilon\) with \(k=|\sigma|\ge 2\), Hermitian decomposition of the dilated Hamiltonian, \(g\ge\|H\|_\infty\), and system site budgets \(g_j\), the same \(\Gamma=g^2+g\sum_{j\in\sigma}g_j+\sum_{i\ne j}g_ig_j\) gives \(D_\sigma(t)\ge\nu_\sigma t-2\Gamma t^2\). If \(\nu_\sigma>0\) and \(t\le\nu_\sigma/(4\Gamma)\), then \(D_\sigma(t)\ge\nu_\sigma t/2\). If \(H=H_\sigma\otimes I+I\otimes H_\varepsilon\), the reduced trajectory is the unitary orbit of \(H_\sigma\) and \(\|H_\varepsilon\|_\infty\) does not enter it.

**Scope:** Package version remains 0.1.0. The global factor \(g\) stays in \(\Gamma\). Replacement by \(\max_j g_j\) is not claimed. A Lindblad generator without a finite autonomous Hermitian dilation is not covered. An environment-only summand can inflate \(g\). Example 4.3b is an exact symbolic witness, not a Python test.

**Witness:** Example 4.3b. \(\sigma=\{1,2,3\}\), \(\varepsilon=\{4\}\), \(H=(X\otimes X\otimes I)\otimes|0\rangle\langle0|\), \(g=1\), support \(\{1,2,4\}\), \(g_1=g_2=1\), \(g_3=0\), \(\Gamma=5\), and \(2\Gamma=10\), against the closed three-site leading coefficient \(20\). Initial vector \((|0000\rangle+|0001\rangle)/\sqrt{2}\). Exact reduced defect \(D_\sigma(t)=2ab+2\max(ab,|w|)\) with \(a=(1+\cos^2 t)/2\), \(b=\sin^2 t/2\), \(w=i\cos t\sin t/2\), \(ab=\sin^2 t(1+\cos^2 t)/4\), and \(|w|=|\cos t\sin t|/2\). Then \(\nu_\sigma=1\), so \(D_\sigma(t)\ge t-10t^2\) and \(D_\sigma(t)\ge t/2\) on \(0\le t\le 1/20\). Nonzero eigenvalues \((1\pm\cos t)/2\) on \([0,\pi/2]\) are not constant, so the reduced trajectory is not a unitary orbit. At \(t=\pi/2\), purity is \(1/2\) and \(D_\sigma=1\).

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3c**: Jump trajectory with no finite autonomous Hermitian dilation

**Type:** Lemma

For the two-qubit jump generator \(\mathcal L(\rho)=K\rho K^\dagger-\frac12\{K^\dagger K,\rho\}\) with \(K=|00\rangle\langle11|\) and \(\rho(0)=|11\rangle\langle11|\), one has \(\rho(t)=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|\), \(D(t)=4e^{-t}(1-e^{-t})\), and \(\nu=4\). Thus \(D(t)\ge 4t-6t^2\), and \(D(t)\ge 2t\) on \(0\le t\le 1/3\). The population \(e^{-t}\) is not a finite sum of characters \(e^{-i\omega t}\), so the trajectory is not the reduction of any fixed finite-dimensional autonomous Hermitian evolution with a fixed initial total state for every t>=0.

**Scope:** Package version remains 0.1.0. This is one generator. The finite-jump coefficient with no Hamiltonian is Lemma 4.3d, and it does not recover the coefficient \(6\). A bounded Hamiltonian beside a finite jump family is Lemma 4.3e, and its coefficient does not recover \(6\). Lemma 4.3b's norm \(g\) and site budgets are unavailable. Replacing \(g\) by \(\max_j g_j\) is not claimed. The witness is exact and symbolic, not a Python test.

**Witness:** Lemma 4.3c. \(K=|00\rangle\langle11|\), \(\rho(0)=|11\rangle\langle11|\), \(D(t)=4e^{-t}(1-e^{-t})\), \(\nu=4\), coefficient \(6\), half-speed window \(0\le t\le 1/3\). Obstruction: linear independence of \(e^{-t}\) from \(\{e^{-i\omega t}\}\).

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3d**: Quadratic coefficient for a finite family of jumps

**Type:** Lemma

For \(k\ge 2\) and a finite jump family with no Hamiltonian,
\(\mathcal L(X)=\sum_\alpha\bigl(K_\alpha X K_\alpha^\dagger-\frac12\{K_\alpha^\dagger K_\alpha,X\}\bigr)\)
and \(G\ge\sum_\alpha\|K_\alpha\|_\infty^2\), product initial data gives
\(D(t)\ge\nu t-2(1+k^2)G^2 t^2\ge\nu t-6k^2 G^2 t^2\), where
\(\nu=\|f'(0)\|_1\). If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)G^2)\), then
\(D(t)\ge\nu t/2\). On the Lemma 4.3c data, \(G=1\) and \(k=2\), so the
quadratic coefficient is \(10\) and the half-speed window is \(1/5\), not
the scalar coefficient \(6\) and the window \(1/3\).

**Scope:** Package version remains 0.1.0. No Hamiltonian term. No site budgets. The global factor \(g\) is not removed, and replacement by \(\max_j g_j\) is not claimed. No finite-dilation obstruction is claimed for a general jump family. The witness is the comparison with Lemma 4.3c, not a Python test.

**Witness:** Lemma 4.3c data inside Lemma 4.3d. \(m=1\), \(K=|00\rangle\langle11|\), \(G=1\), \(k=2\), \(\nu=4\), quadratic coefficient \(2(1+4)G^2=10\), half-speed window \(0\le t\le 1/5\). Lemma 4.3c gives coefficient \(6\) and window \(1/3\). At \(t=0\), \(\|\rho'(0)\|_1=2=2G\), so the first-derivative budget is achieved and the quadratic coefficient is not.

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3e**: Quadratic coefficient for a bounded Hamiltonian beside a finite jump family

**Type:** Lemma

For \(k\ge 2\), Hermitian \(H\) with \(g\ge\|H\|_\infty\), and a finite jump family with \(G\ge\sum_\alpha\|K_\alpha\|_\infty^2\), the generator
\(\mathcal L(X)=-i[H,X]+\sum_\alpha\bigl(K_\alpha X K_\alpha^\dagger-\frac12\{K_\alpha^\dagger K_\alpha,X\}\bigr)\)
and product initial data give
\(D(t)\ge\nu t-2(1+k^2)(g+G)^2 t^2\ge\nu t-6k^2(g+G)^2 t^2\),
where \(\nu=\|f'(0)\|_1\). If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)(g+G)^2)\), then
\(D(t)\ge\nu t/2\). The case \(G=0\) recovers the leading coefficient of Theorem 4.3.
The case \(g=0\) recovers Lemma 4.3d. The square \((g+G)^2\) keeps the cross term \(2gG\).
On the commuting witness \(k=2\), \(g=1\), \(G=1\), the quadratic coefficient is \(40\) and the half-speed window is \(1/20\), not the scalar coefficient \(6\) and the window \(1/3\).

**Scope:** Package version remains 0.1.0. No site budgets. The global factor \(g\) is not removed, and replacement by \(\max_j g_j\) is not claimed. The cross term is not removed, and \((g+G)^2\) is not replaced by \(g^2+G^2\). Lemma 4.3f shows that the state-acceleration form of that replacement is false and does not change this defect coefficient. The scalar coefficient \(6\) and the window \(1/3\) are not recovered. No finite-dilation obstruction is claimed for a general mixed family. The witness is exact and symbolic, not a Python test.

**Witness:** \(k=2\), \(m=1\), \(K=|00\rangle\langle11|\), \(H=|00\rangle\langle00|-|11\rangle\langle11|\), \(\rho(0)=|11\rangle\langle11|\), \(g=1\), \(G=1\), \(\nu=4\). Quadratic coefficient \(2(1+4)(1+1)^2=40\). Half-speed window \(0\le t\le 1/20\). \(H\) commutes with the Lemma 4.3c trajectory, so \(D(t)=4e^{-t}(1-e^{-t})\) and Lemma 4.3c still gives coefficient \(6\) and window \(1/3\). At \(t=0\), \(\|\rho'(0)\|_1=2\), while \(2(g+G)=4\), so the first-derivative budget is not achieved and the quadratic coefficient is not sharp. This one trajectory still has no finite autonomous Hermitian dilation.

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C3f**: The acceleration cross term does not drop

**Type:** Lemma

For two qubits, \(S=|0\rangle\langle0|+i|1\rangle\langle1|\), \(H=Z\otimes I\), \(K=S\otimes I\), and \(\rho(0)=|+\rangle\langle+|\otimes|0\rangle\langle0|\), one has \(g=1\), \(G=1\), and \(\|\rho''(0)\|_1=10\). Thus \(4(g^2+G^2)=8<\|\rho''(0)\|_1<16=4(g+G)^2\). The state-acceleration estimate \(\|\rho''(t)\|_1\le 4(g+G)^2\) cannot be replaced by \(\|\rho''(t)\|_1\le 4(g^2+G^2)\). The orbit is the product \(A(t)\otimes|0\rangle\langle0|\) with coherence \(c(t)=\tfrac12 e^{-(1+3i)t}\), so \(D(t)=0\) and \(\nu=0\).

**Scope:** Package version remains 0.1.0. No site budgets. The global factor \(g\) is not removed, and replacement by \(\max_j g_j\) is not claimed. The defect coefficient of Lemma 4.3e is not replaced by \(2(1+k^2)(g^2+G^2)\), and this witness does not establish that the defect replacement is false. The full cross contribution \(8gG\) inside \(4(g+G)^2\) is not achieved. The scalar coefficient \(6\) and the window \(1/3\) are not recovered. No finite-dilation obstruction is claimed for a general mixed family. The witness is exact and symbolic, not a Python test.

**Witness:** \(k=2\), \(m=1\), \(H=Z\otimes I\), \(K=S\otimes I\), \(\rho(0)=|+\rangle\langle+|\otimes|0\rangle\langle0|\), \(g=1\), \(G=1\). Coherence \(c(t)=\tfrac12\exp(-(1+3i)t)\). \(\|\rho'(0)\|_1=\sqrt{10}<4=2(g+G)\). \(\|\rho''(0)\|_1=10\). The gap above \(4(g^2+G^2)\) is \(2\). The acceleration budget \(16\) is not achieved. \(D(t)=0\) and \(\nu=0\). The factor \(e^{-t}\) is not a finite sum of characters, so this one trajectory has no finite autonomous Hermitian dilation.

**Numerical evidence:** None. The Theorem 4.3 code path is unchanged.

**Lean scope:** Not mechanized in this deposit.

## **PO034-C4**: Polar trace-norm duality without a tangent-annihilator claim

**Type:** Theorem and counterexample

A polar partial isometry W has operator norm at most one and pairs with the residual to its trace norm. A normal residual can have an optimal witness with nonzero tangent pairing.

**Scope:** Numerical SVD; singular-value cutoffs contribute to the returned full complex alignment error. No nearest-tangent or entanglement certificate.

**Numerical evidence:** `coda_higher_cell.defect_bounds.schatten1_dual_witness`.

**Regression examples:**

- `code/tests/test_defect_bounds.py::test_polar_witness_does_not_annihilate_tangents`
- `code/tests/test_defect_bounds.py::test_complex_polar_alignment`
- `code/tests/test_defect_bounds.py::test_zero_and_thresholded_witness`

**Lean scope:** Not mechanized in this deposit.

## **PO034-C5**: Finite scalar Hodge decomposition

**Type:** Standard finite theorem

Constant-coefficient scalar cochains decompose orthogonally into im(d_prev), im(d_next*), and ker(Delta). Components are unique; potentials need not be. The hollow triangle cycle disappears on filling.

**Scope:** Requires declared incidence, orientation, and coefficients. No general sheaf or protected-entanglement interpretation is supplied.

**Numerical evidence:** `coda_higher_cell.simplicial_complex.simplicial_laplacian`, `coda_higher_cell.simplicial_complex.hodge_decomposition`, `coda_higher_cell.simplicial_complex.simplicial_boundary_matrix`.

**Regression examples:**

- `code/tests/test_simplicial_laplacian.py::test_incidence_nilpotence`
- `code/tests/test_simplicial_laplacian.py::test_hollow_filled_triangle_and_complex_hodge`

**Lean scope:** Not mechanized in this deposit.

## **PO034-C6**: Graded-square sign and separate semigroup coefficient

**Type:** Finite algebra and analytic proposition

With C=dh(q+1)dv(p)-dv(p+1)dh(q) and D=dh+(-1)^p dv, D^2=dh^2+dv^2+(-1)^p C. Independently, a C^2 retraction gives mixed semigroup coefficient P A n + D^2Pi(Am,n), tangent under the genuine retraction hypotheses.

**Scope:** The example double complex has nilpotent vertical maps. A supplied Hessian vector is not certified as a retraction Hessian. No equality between square and semigroup defects or non-Abelian model is established.

**Numerical evidence:** `coda_higher_cell.bicomplex_ddc.bicomplex_curvature_tensor`, `coda_higher_cell.bicomplex_ddc.semigroup_defect_tensor`.

**Regression examples:**

- `code/tests/test_bicomplex_and_prime_triad.py::test_commuting_double_complex_is_nilpotent`
- `code/tests/test_bicomplex_and_prime_triad.py::test_noncommuting_square_and_totalized_sign`
- `code/tests/test_bicomplex_and_prime_triad.py::test_semigroup_coefficient_checks_tangency_and_inputs`

**Lean scope:** Not mechanized in this deposit.

## **PO034-C7**: Metadata, aligned adapter losses, and local policy scaffold

**Type:** Local protocol schema

Carrier degree equals simplex cardinality minus one. Adapter loss is the trace norm of an ambient defect minus a sum of supplied common-space lifts. Continuation applies local policies to declared evidence; the seven-label trace always reports receipt_verified=False.

**Scope:** No executed DDC, automatic gluing, external Prime algorithm, or authority. Scalar residual equality does not establish a cycle, and evidence identifiers do not replay their contents.

**Numerical evidence:** `coda_higher_cell.prime_triad_bridge.prime_triad_carrier_declaration`, `coda_higher_cell.prime_triad_bridge.adapter_loss_ledger`, `coda_higher_cell.prime_triad_bridge.can_continue_predicate`.

**Regression examples:**

- `code/tests/test_bicomplex_and_prime_triad.py::test_carrier_declaration_requires_evidence_identifiers`
- `code/tests/test_bicomplex_and_prime_triad.py::test_adapter_loss_requires_aligned_operators`
- `code/tests/test_bicomplex_and_prime_triad.py::test_cycle_requires_declared_complete_state_identity`

**Lean scope:** Not mechanized in this deposit.

The exact exercise runner checks only small finite algebra. The stored Lean report lists seven conditional declarations; it is not a fresh build receipt. See the review receipt for performed checks and unavailable replay gates.

**PO034-C8**: §4.3 gives the written density-state perturbation and observed-cochain bounds. The new supplemental census proves the normed factor-replacement and residual bounds under explicit path-step estimates; the concrete density-matrix instantiation remains a written proof. See `lean4/projection_axiom_census.json`. Scalar examples in `docs/residual_error_budget/` validate supplied-bound arithmetic only.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/claim_ledger.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/claim_ledger.yaml`
- sha256: `7303024f9f367cce9687bba72652e9751d9d43f849244618877ec9b21da601ef`
- words: 2811

```yaml
paper_id: higher_cell_cochain_projection_and_retraction_dynamics
title: Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics
version: 0.3.0
date: '2026-10-23'
status: unpublished technical preprint; first publication review candidate; deposition unverified
authority_effect: None
evidence_policy: Analytic statements, numerical tests, conditional abstract Lean proofs, and protocol
  metadata are separate evidence scopes.
claims:
- id: PO034-C1
  name: Product projector idempotence and marginals
  claim_type: Theorem
  statement: On traceless Hermitian directions at a normalized product reference, P is idempotent, preserves
    single-site marginals, and projects onto the algebraic product tangent space. Full-rank densities
    permit the usual interior manifold interpretation. Normal defect projector Q has vanishing single-site marginal traces (Tr_{\setminus j}[Q(Z)] = 0).
  scope: Boundary feasibility is separate. The full-space software map is the derivative of the homogeneous
    extension. Continuous U(1) transport requires an infinite period lattice distinct from finite torsion.
  bridge_claims:
  - id: PO034-C1-NS
    name: Product projector marginal preservation and no-signalling holonomy bridge
    statement: The product tangent projector P preserves local single-site marginals (Tr_{\setminus j}[P(Z)] = Tr_{\setminus j}[Z]) while the normal defect projector Q has vanishing single-site marginal traces (Tr_{\setminus j}[Q(Z)] = 0). Under two-site entangling Hamiltonian interactions on a simplicial cell, defect speed nu = ||Q[H, rho]||_1 > 0 accumulates boundary edge cochains and face holonomies without perturbing local marginals, matching Cycle 007 formal no-signalling (LT-NS / NoSignallingBA), continuous U(1) torsion exclusion (LT-U1), and discrete rotation generators (LT-A).
    lean4_reference: lean4/quantum_mechanics/NoSignalling.lean
    python_bridge: coda_higher_cell.cochain_holonomy_bridge
  code_evidence:
    module: coda_higher_cell.k_cell_retraction
    functions:
    - k_cell_tangent_projector
    - k_cell_normal_projector
    - verify_marginal_preservation
    tests:
    - code/tests/test_k_cell_retraction.py::test_tangent_projector_idempotence_and_marginals
    - code/tests/test_k_cell_retraction.py::test_full_space_extension_derivative_and_tiny_trace_linearity
    - code/tests/test_holonomy_defect_bridge.py::test_single_site_hamiltonian_has_zero_defect_velocity
    - code/tests/test_holonomy_defect_bridge.py::test_two_site_interaction_defect_and_marginal_annihilation
    - code/tests/test_holonomy_defect_bridge.py::test_3simplex_cochain_mapping_and_face_holonomies
    status: numerical_examples
  lean4_evidence:
    module: HigherCell.Theorem41_Idempotence
    theorems:
    - HigherCell.theorem41_marginal_preservation
    - HigherCell.theorem41_idempotence
    - HigherCell.theorem41_normal_annihilates_tangent
    scope: Conditional abstract additive identities; trace/embedding laws are structure fields. No concrete
      matrix instantiation. Formal completions for LT-A, LT-U1, and LT-NS reside in lean4/quantum_mechanics (RotationGroups.lean, H011Circle.lean, NoSignalling.lean). Stored census only; no fresh build in this review.
    status: conditional_abstract
- id: PO034-C2
  name: One-site isolation and a distinct highest-order projector
  claim_type: Theorem and counterexample
  statement: 'Q annihilates one-site Hamiltonian variations. Proper multi-site support need not be tangent:
    X1 X2 I3 at |000> has QL=L with trace norm 2. A separate projector R_k=product_j(I-E_j) annihilates
    reference-factorized proper-support variations.'
  scope: Q is not R_k for k>2. Neither full support nor a nonzero component alone establishes genuine multipartite
    entanglement.
  code_evidence:
    module: coda_higher_cell.k_cell_retraction
    functions:
    - verify_generalized_tangent_isolation
    - verify_1local_tangent_isolation
    - highest_order_correlation_projector
    - k_cell_boundary_face_projector
    tests:
    - code/tests/test_k_cell_retraction.py::test_one_site_tangent_isolation
    - code/tests/test_k_cell_retraction.py::test_two_body_counterexample_and_highest_order_isolation
    - code/tests/test_k_cell_retraction.py::test_full_support_can_commute
    status: numerical_examples
  lean4_evidence:
    module: HigherCell.Theorem42_Isolation
    theorems:
    - HigherCell.theorem42_P_sigma_one_local
    - HigherCell.theorem42_one_local_isolation
    - HigherCell.theorem42_tangent_isolation
    - HigherCell.theorem42_tangent_fixed
    scope: One-site embedding identities and vectors explicitly assumed in im(P). No all-proper-support
      commutator theorem and no R_k formalization.
    status: conditional_abstract
- id: PO034-C3
  name: Finite-Hamiltonian short-time nonfactorization bound
  claim_type: Analytic theorem
  statement: For a finite closed system, product initial state, and ||H||_infinity <= g for the whole
    Hamiltonian, D(t) >= nu*t - 2*(1+k^2)*g^2*t^2 >= nu*t - 6*k^2*g^2*t^2. For nu>0, t<=nu/(12*k^2*g^2)
    gives D(t)>=nu*t/2.
  scope: The code evaluates the weaker formula and compares actual analytic states numerically. Lemma
    4.3a (PO034-C3a) is the closed-system site-budget refinement. Lemma 4.3b (PO034-C3b) is the finite-dilation
    extension. Lemma 4.3d (PO034-C3d) is the finite-jump coefficient with no Hamiltonian. Lemma 4.3e (PO034-C3e)
    places a bounded Hamiltonian beside that family. The code does not evaluate these lemmas. The mixed
    quadratic coefficient is 2*(1+k^2)*(g+G)^2. A strictly smaller mixed coefficient is not certified.
    Lemma 4.3f (PO034-C3f) shows that the state-acceleration bound cannot replace (g+G)^2 by g^2+G^2.
    That lemma does not change the defect coefficient. Zero initial speed does not imply future factorization.
  code_evidence:
    module: coda_higher_cell.defect_bounds
    functions:
    - short_time_k_party_defect_lower_bound
    - evaluate_k_party_trace_defect
    tests:
    - code/tests/test_defect_bounds.py::test_short_time_bound_against_analytic_ghz_state
    - code/tests/test_defect_bounds.py::test_zero_initial_speed_does_not_imply_future_factorization
    - code/tests/test_defect_bounds.py::test_classical_separable_state_has_defect_one
    status: numerical_examples
  lean4_evidence:
    status: not_mechanized
    scope: Not mechanized in this deposit.
- id: PO034-C3a
  name: Closed-system site-budget refinement of the short-time bound
  claim_type: Lemma
  statement: For H = sum_alpha h_alpha on a closed finite system, with each Hermitian h_alpha supported
    on a declared subset X_alpha, g >= ||H||_infinity, and g_j = sum_{alpha:j in X_alpha} ||h_alpha||_infinity,
    Gamma = g^2 + g*sum_j g_j + sum_{i != j} g_i*g_j. Then D(t) >= nu*t - 2*Gamma*t^2. If nu>0 and t <=
    nu/(4*Gamma), then D(t) >= nu*t/2. The one-term decomposition h_1 = H with declared support X_1 =
    sigma and g = ||H||_infinity recovers Gamma = (1+k^2)*g^2.
  scope: Package version remains 0.1.0. The global factor g stays in Gamma. A redundant decomposition
    can make Gamma larger than the Theorem 4.3 coefficient. Removing g is not claimed. The reduced-subsystem
    statement is Lemma 4.3b, not this lemma. Example 4.3a is an exact symbolic witness, not a Python test,
    and it does not evaluate D(t).
  witness: Example 4.3a. k=3, H=X tensor X tensor I, g=1, support {1,2}, g_1=g_2=1, g_3=0. Then sum_j
    g_j=2, sum_{i != j} g_i g_j=2, Gamma=5, and 2*Gamma=10, against 2*(1+k^2)*g^2=20. Counterexample 4.2a
    gives nu=2, so D(t)>=2t-10t^2 and D(t)>=t on 0<=t<=1/10. The weaker Theorem 4.3 window is 0<=t<=1/54.
    The site-3 marginal is |0><0|, so its velocity has trace norm 0. The site-1 marginal is diag(cos^2
    t, sin^2 t), so its velocity has trace norm 2|sin(2t)|, equal to 2*g_1 at t=pi/4. The witness does
    not evaluate D(t).
  code_evidence:
    module: none
    note: Example 4.3a is the witness. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Closed finite product carrier, Hermitian declared-support decomposition, whole-Hamiltonian
      norm bound, product initial state.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3a (Site-budget refinement on a closed system)'
    execution_status: not_executed
- id: PO034-C3b
  name: Reduced site-budget bound on a finite dilation
  claim_type: Lemma
  statement: For a finite dilation on sigma disjoint-union epsilon with k=|sigma|>=2, a Hermitian decomposition
    of the dilated Hamiltonian, g >= ||H||_infinity, and system site budgets g_j, the same Gamma = g^2
    + g*sum_{j in sigma} g_j + sum_{i != j} g_i*g_j gives D_sigma(t) >= nu_sigma*t - 2*Gamma*t^2. If nu_sigma>0
    and t <= nu_sigma/(4*Gamma), then D_sigma(t) >= nu_sigma*t/2. If H = H_sigma tensor I + I tensor H_epsilon,
    the reduced trajectory is the unitary orbit of H_sigma and ||H_epsilon||_infinity does not enter it.
  scope: Package version remains 0.1.0. The global factor g stays in Gamma. Replacement by max_j g_j is
    not claimed. A Lindblad generator without a finite autonomous Hermitian dilation is not covered. An
    environment-only summand can inflate g. Example 4.3b is an exact symbolic witness, not a Python test.
  witness: Example 4.3b. sigma={1,2,3}, epsilon={4}, H=(X tensor X tensor I) tensor |0><0|, g=1, support
    {1,2,4}, g_1=g_2=1, g_3=0, Gamma=5, and 2*Gamma=10, against the closed three-site leading coefficient
    20. Initial vector (|0000>+|0001>)/sqrt(2). Exact reduced defect D_sigma=2*ab+2*max(ab,|w|) with a=(1+cos(t)^2)/2,
    b=sin(t)^2/2, w=i*cos(t)*sin(t)/2, ab=sin(t)^2*(1+cos(t)^2)/4, and |w|=|cos(t)*sin(t)|/2. Then nu_sigma=1,
    so D_sigma >= t-10*t^2 and D_sigma >= t/2 on 0<=t<=1/20. Nonzero eigenvalues (1±cos(t))/2 on [0, pi/2]
    are not constant, so the reduced trajectory is not a unitary orbit. At t=pi/2, purity is 1/2 and D_sigma=1.
  code_evidence:
    module: none
    note: Example 4.3b is the witness. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Finite total carrier, fixed Hermitian Hamiltonian, declared system site budgets, product
      reduced initial state.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3b (Reduced site-budget bound on a finite dilation)'
    execution_status: not_executed
- id: PO034-C3c
  name: Jump trajectory with no finite autonomous Hermitian dilation
  claim_type: Lemma
  statement: For the two-qubit jump generator L(rho)=K rho K^dagger - (1/2){K^dagger K, rho} with K=|00><11|
    and rho(0)=|11><11|, rho(t)=(1-e^{-t})|00><00|+e^{-t}|11><11|, D(t)=4*e^{-t}*(1-e^{-t}), and nu=4.
    Thus D(t)>=4*t-6*t^2, and D(t)>=2*t on 0<=t<=1/3. The population e^{-t} is not a finite sum of characters
    e^{-i*omega*t}, so the trajectory is not the reduction of any fixed finite-dimensional autonomous
    Hermitian evolution with a fixed initial total state for all t>=0.
  scope: Package version remains 0.1.0. This is one generator. The finite-jump coefficient with no Hamiltonian
    is Lemma 4.3d, and it does not recover the coefficient 6. A bounded Hamiltonian beside a finite jump
    family is Lemma 4.3e, and its coefficient does not recover 6. Lemma 4.3b's norm g and site budgets
    are unavailable. Replacement of g by max_j g_j is not claimed. The witness is exact and symbolic,
    not a Python test.
  witness: Lemma 4.3c. K=|00><11|, rho(0)=|11><11|, D(t)=4*exp(-t)*(1-exp(-t)), nu=4, coefficient 6, half-speed
    window 0<=t<=1/3. Obstruction is linear independence of exp(-t) from the characters exp(-i*omega*t).
  code_evidence:
    module: none
    note: Lemma 4.3c is the witness. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Two-qubit jump K=|00><11|, fixed initial state |11><11|, all t>=0; no-go model is fixed
      finite autonomous Hermitian evolution.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3c (A jump trajectory with no finite autonomous Hermitian dilation)'
    execution_status: not_executed
- id: PO034-C3d
  name: Quadratic coefficient for a finite family of jumps
  claim_type: Lemma
  statement: For k>=2 and a finite jump family with no Hamiltonian, L(X)=sum_alpha (K_alpha X K_alpha^dagger
    - (1/2){K_alpha^dagger K_alpha, X}) and G >= sum_alpha ||K_alpha||_infinity^2, product initial data
    gives D(t) >= nu*t - 2*(1+k^2)*G^2*t^2 >= nu*t - 6*k^2*G^2*t^2, where nu=||f'(0)||_1. If nu>0 and
    t <= nu/(4*(1+k^2)*G^2), then D(t) >= nu*t/2. On the Lemma 4.3c data, G=1 and k=2, so the quadratic
    coefficient is 10 and the half-speed window is 1/5, not the scalar coefficient 6 and the window 1/3.
  scope: Package version remains 0.1.0. No Hamiltonian term. No site budgets. The global factor g is not
    removed, and replacement by max_j g_j is not claimed. No finite-dilation obstruction is claimed for
    a general jump family. The witness is the comparison with Lemma 4.3c, not a Python test.
  witness: Lemma 4.3c data inside Lemma 4.3d. m=1, K=|00><11|, G=1, k=2, nu=4, quadratic coefficient 2*(1+4)*G^2=10,
    half-speed window 0<=t<=1/5. Lemma 4.3c gives coefficient 6 and window 1/3. At t=0, ||rho'(0)||_1=2=2*G,
    so the first-derivative budget is achieved and the quadratic coefficient is not.
  code_evidence:
    module: none
    note: Lemma 4.3d is the derivation. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Finite product carrier, finite jump family, no Hamiltonian, G bounds summed squared jump
      norms, product initial state.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3d (Quadratic coefficient for a finite family of jumps)'
    execution_status: not_executed
- id: PO034-C3e
  name: Quadratic coefficient for a bounded Hamiltonian beside a finite jump family
  claim_type: Lemma
  statement: For k>=2, H Hermitian with g >= ||H||_infinity, and a finite jump family with G >= sum_alpha
    ||K_alpha||_infinity^2, the generator L(X)=-i[H,X]+sum_alpha (K_alpha X K_alpha^dagger - (1/2){K_alpha^dagger
    K_alpha, X}) and product initial data give D(t) >= nu*t - 2*(1+k^2)*(g+G)^2*t^2 >= nu*t - 6*k^2*(g+G)^2*t^2,
    where nu=||f'(0)||_1. If nu>0 and t <= nu/(4*(1+k^2)*(g+G)^2), then D(t) >= nu*t/2. G=0 recovers the
    leading coefficient of Theorem 4.3. g=0 recovers Lemma 4.3d. The square (g+G)^2 keeps the cross term
    2*g*G. On the commuting witness k=2, g=1, G=1, the quadratic coefficient is 40 and the half-speed
    window is 1/20, not the scalar coefficient 6 and the window 1/3.
  scope: Package version remains 0.1.0. No site budgets. The global factor g is not removed, and replacement
    by max_j g_j is not claimed. The cross term is not removed, and (g+G)^2 is not replaced by g^2+G^2.
    Lemma 4.3f shows that the state-acceleration form of that replacement is false and does not change
    this defect coefficient. The scalar coefficient 6 and the window 1/3 are not recovered. No finite-dilation
    obstruction is claimed for a general mixed family. The witness is exact and symbolic, not a Python
    test.
  witness: k=2, m=1, K=|00><11|, H=|00><00|-|11><11|, rho(0)=|11><11|, g=1, G=1, nu=4. Quadratic coefficient
    2*(1+4)*(1+1)^2=40. Half-speed window 0<=t<=1/20. H commutes with the Lemma 4.3c trajectory, so D(t)=4*exp(-t)*(1-exp(-t))
    and Lemma 4.3c still gives coefficient 6 and window 1/3. At t=0, ||rho'(0)||_1=2, while 2*(g+G)=4,
    so the first-derivative budget is not achieved and the quadratic coefficient is not sharp. This one
    trajectory still has no finite autonomous Hermitian dilation.
  code_evidence:
    module: none
    note: Lemma 4.3e is the derivation. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Finite product carrier, bounded Hermitian Hamiltonian, finite jump family, g and G bounds,
      product initial state.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3e (Quadratic coefficient for a bounded Hamiltonian beside jumps)'
    execution_status: not_executed
- id: PO034-C3f
  name: The acceleration cross term does not drop
  claim_type: Lemma
  statement: For two qubits, S=|0><0|+i|1><1|, H=Z tensor I, K=S tensor I, and rho(0)=|+><+| tensor |0><0|,
    one has g=1, G=1, and ||rho''(0)||_1=10. Thus 4*(g^2+G^2)=8 < ||rho''(0)||_1 < 16=4*(g+G)^2. The state-acceleration
    estimate ||rho''(t)||_1 <= 4*(g+G)^2 cannot be replaced by ||rho''(t)||_1 <= 4*(g^2+G^2). The orbit
    is the product A(t) tensor |0><0| with coherence c(t)=(1/2)*exp(-(1+3i)*t), so D(t)=0 and nu=0.
  scope: Package version remains 0.1.0. No site budgets. The global factor g is not removed, and replacement
    by max_j g_j is not claimed. The defect coefficient of Lemma 4.3e is not replaced by 2*(1+k^2)*(g^2+G^2),
    and this witness does not establish that the defect replacement is false. The full cross contribution
    8*g*G inside 4*(g+G)^2 is not achieved. The scalar coefficient 6 and the window 1/3 are not recovered.
    No finite-dilation obstruction is claimed for a general mixed family. The witness is exact and symbolic,
    not a Python test.
  witness: k=2, m=1, H=Z tensor I, K=S tensor I, rho(0)=|+><+| tensor |0><0|, g=1, G=1. Coherence c(t)=(1/2)*exp(-(1+3i)*t).
    ||rho'(0)||_1=sqrt(10)<4=2*(g+G). ||rho''(0)||_1=10. The gap above 4*(g^2+G^2) is 2. The acceleration
    budget 16 is not achieved. D(t)=0 and nu=0. The factor exp(-t) is not a finite sum of characters,
    so this one trajectory has no finite autonomous Hermitian dilation.
  code_evidence:
    module: none
    note: Lemma 4.3f is the derivation. The Theorem 4.3 code path is unchanged.
    status: not_executed
  lean4_evidence:
    scope: Not mechanized in this deposit.
    status: not_mechanized
  written_evidence:
    assumptions: Two qubits with the displayed H, K and product initial state; acceleration statement
      only, all-time autonomous no-go model.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### Lemma 4.3f (The acceleration cross term does not drop)'
    execution_status: not_executed
- id: PO034-C4
  name: Polar trace-norm duality without a tangent-annihilator claim
  claim_type: Theorem and counterexample
  statement: A polar partial isometry W has operator norm at most one and pairs with the residual to its
    trace norm. A normal residual can have an optimal witness with nonzero tangent pairing.
  scope: Numerical SVD; singular-value cutoffs contribute to the returned full complex alignment error.
    No nearest-tangent or entanglement certificate.
  code_evidence:
    module: coda_higher_cell.defect_bounds
    functions:
    - schatten1_dual_witness
    tests:
    - code/tests/test_defect_bounds.py::test_polar_witness_does_not_annihilate_tangents
    - code/tests/test_defect_bounds.py::test_complex_polar_alignment
    - code/tests/test_defect_bounds.py::test_zero_and_thresholded_witness
    status: numerical_examples
  lean4_evidence:
    status: not_mechanized
    scope: Not mechanized in this deposit.
- id: PO034-C5
  name: Finite scalar Hodge decomposition
  claim_type: Standard finite theorem
  statement: Constant-coefficient scalar cochains decompose orthogonally into im(d_prev), im(d_next*),
    and ker(Delta). Components are unique; potentials need not be. The hollow triangle cycle disappears
    on filling.
  scope: Requires declared incidence, orientation, and coefficients. No general sheaf or protected-entanglement
    interpretation is supplied.
  code_evidence:
    module: coda_higher_cell.simplicial_complex
    functions:
    - simplicial_laplacian
    - hodge_decomposition
    - simplicial_boundary_matrix
    tests:
    - code/tests/test_simplicial_laplacian.py::test_incidence_nilpotence
    - code/tests/test_simplicial_laplacian.py::test_hollow_filled_triangle_and_complex_hodge
    status: numerical_examples
  lean4_evidence:
    status: not_mechanized
    scope: Not mechanized in this deposit.
- id: PO034-C6
  name: Graded-square sign and separate semigroup coefficient
  claim_type: Finite algebra and analytic proposition
  statement: With C=dh(q+1)dv(p)-dv(p+1)dh(q) and D=dh+(-1)^p dv, D^2=dh^2+dv^2+(-1)^p C. Independently,
    a C^2 retraction gives mixed semigroup coefficient P A n + D^2Pi(Am,n), tangent under the genuine
    retraction hypotheses.
  scope: The example double complex has nilpotent vertical maps. A supplied Hessian vector is not certified
    as a retraction Hessian. No equality between square and semigroup defects or non-Abelian model is
    established.
  code_evidence:
    module: coda_higher_cell.bicomplex_ddc
    functions:
    - bicomplex_curvature_tensor
    - semigroup_defect_tensor
    tests:
    - code/tests/test_bicomplex_and_prime_triad.py::test_commuting_double_complex_is_nilpotent
    - code/tests/test_bicomplex_and_prime_triad.py::test_noncommuting_square_and_totalized_sign
    - code/tests/test_bicomplex_and_prime_triad.py::test_semigroup_coefficient_checks_tangency_and_inputs
    status: numerical_examples
  lean4_evidence:
    status: not_mechanized
    scope: Not mechanized in this deposit.
- id: PO034-C7
  name: Metadata, aligned adapter losses, and local policy scaffold
  claim_type: Local protocol schema
  statement: Carrier degree equals simplex cardinality minus one. Adapter loss is the trace norm of an
    ambient defect minus a sum of supplied common-space lifts. Continuation applies local policies to
    declared evidence; the seven-label trace always reports receipt_verified=False.
  scope: No executed DDC, automatic gluing, external Prime algorithm, or authority. Scalar residual equality
    does not establish a cycle, and evidence identifiers do not replay their contents.
  code_evidence:
    module: coda_higher_cell.prime_triad_bridge
    functions:
    - prime_triad_carrier_declaration
    - adapter_loss_ledger
    - can_continue_predicate
    tests:
    - code/tests/test_bicomplex_and_prime_triad.py::test_carrier_declaration_requires_evidence_identifiers
    - code/tests/test_bicomplex_and_prime_triad.py::test_adapter_loss_requires_aligned_operators
    - code/tests/test_bicomplex_and_prime_triad.py::test_cycle_requires_declared_complete_state_identity
    status: numerical_examples
  lean4_evidence:
    status: not_mechanized
    scope: Not mechanized in this deposit.
- id: PO034-C8
  name: Robust product defects and observed cochains
  claim_type: Proposition
  statement: Product-retraction residuals vary by at most (k+1) times the trace-norm state change; bounded
    observations and quotient distances inherit the corresponding radius.
  scope: Finite density states on a fixed factorization and a declared bounded linear observation; the
    constant is not claimed optimal.
  code_evidence:
    module: none
    note: The general norm inequality is a written proof. The separate residual_error_budget companion
      tests only the supplied scalar intervals.
    status: not_executed
  lean4_evidence:
    scope: Concrete density-matrix instantiation not mechanized. General normed bound is formalized in
      supplemental_lean_evidence.
    status: not_mechanized
  written_evidence:
    assumptions: Density operators on a common finite product carrier; validated trace-norm state and
      evaluation-error radii; a declared bounded observation for the cochain consequence.
    proof_location:
      path: higher_cell_cochain_projection_and_retraction_dynamics.md
      heading: '### 4.3 Robust product defects and observed cochains (PO034-C8)'
    execution_status: not_executed
  supplemental_lean_evidence:
    module: ProjectionBounds
    scope: General real/normed inequalities formalized; concrete continuous quantum instantiation remains
      conditional
    census: lean4/projection_axiom_census.json
supplemental_formalization:
  date: '2026-10-23'
  module: ProjectionBounds
  theorems:
  - ProjectionBounds.lowerRate_le
  - ProjectionBounds.uncertain_onset
  - ProjectionBounds.half_slope_window
  - ProjectionBounds.zero_curvature
  - ProjectionBounds.uncertainty_explains_rate
  - ProjectionBounds.correction_window_iff
  - ProjectionBounds.zero_rate_window
  - ProjectionBounds.safe_horizon
  - ProjectionBounds.exhausted_budget
  - ProjectionBounds.transported_jump_bound
  - ProjectionBounds.corrected_step
  - ProjectionBounds.path_bound
  - ProjectionBounds.factor_replacement_bound
  - ProjectionBounds.defect_difference
  - ProjectionBounds.product_defect_uncertainty
  - ProjectionBounds.observed_defect_interval
  - ProjectionBounds.observed_residual_bound
  - ProjectionBounds.accumulated_budget
  - ProjectionBounds.residual_difference
  - ProjectionBounds.product_residual_uncertainty
  scope: Real/normed inequalities under explicit analytic and physical premises
  census: lean4/projection_axiom_census.json
  replay: python tools/replay_projection_bounds.py
  no_custom_axioms: true

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics.md`
- sha256: `bd152a54bc44887280527130e240caa05090457d00996ca122b67bca3cd6d4af`
- words: 8828

```markdown
# Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics

**Jeremy H. Carroll**  
**Series:** 002_PROJECTION_OBSTRUCTION (PO-034)  
**Date:** 2026-10-23\
**Version:** v0.3 (0.3.0), technical preprint candidate  
**Status:** Unpublished technical preprint; first publication review candidate; deposition not verified  
**License:** CC-BY-4.0 for the manuscript; PolyForm Noncommercial 1.0.0 for code and Lean sources  
**Authority effect:** None

## Abstract

Product-of-marginals retraction gives a finite diagnostic for departure from a fully factorized quantum-state model. At a product reference state, its derivative is an idempotent oblique projector that preserves every single-site marginal. We distinguish its complementary residual from a different projector onto the highest-order tensor component. Single-site Hamiltonian terms are tangent, whereas a two-site interaction can generate a nonzero product-state residual inside a three-site cell. A worked counterexample corrects the stronger isolation claim in the earlier candidate.

For a finite, closed system with product initial data and a bound on the operator norm of the entire Hamiltonian, we derive a quadratic lower bound on distance to the product of marginals. Lemma 4.3a refines that coefficient by the site budgets of a declared interaction decomposition. Lemma 4.3b carries the same coefficient to the reduced state on a declared subsystem of a finite dilation. The global norm remains in the coefficient. Lemma 4.3c treats one jump generator with no finite autonomous Hermitian dilation. Lemma 4.3d gives a coarser quadratic coefficient for a finite family of jumps and no Hamiltonian; on the Lemma 4.3c data the coefficient is \(10\), not \(6\). Lemma 4.3e puts a bounded Hamiltonian beside that family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\). On a commuting witness with \(g=G=1\) and \(k=2\) it equals \(40\), not \(6\). Lemma 4.3f shows that the state-acceleration bound used for that square cannot replace \((g+G)^2\) by \(g^2+G^2\): a product witness has \(\|\rho''(0)\|_1=10>8\), while \(D(t)=0\). This distance measures total failure of factorization, including classical correlations; nonzero distance alone does not establish entanglement or genuine multipartite entanglement. For two qubits, however, distance greater than one is sufficient for entanglement (Hall, 2013). We then give the explicit observation needed to turn residuals into simplicial cochains, review finite scalar Hodge decomposition, fix a graded-square sign convention, and derive a separate state-local semigroup defect coefficient. No identity between these two defects is assumed. The package supplies numerical examples and conditional abstract Lean proofs of projector identities. Evidence scope and unfinished formal replay obligations are stated explicitly.

## 1. Scope, notation, and contribution

All Hilbert spaces, matrices, simplicial complexes, and examples in this paper are finite. The contribution is a consistent account of which projection diagnostic answers which question, with proofs, counterexamples, and a reproducible computational package. The basic projector and Hodge identities are standard finite algebra; this paper does not claim a new complete theory of topology or non-Abelian geometry.

Two indices must remain separate:

| Symbol | Meaning | Three-site example |
|---|---|---|
| \(k\) | Number of quantum subsystems in a support \(\sigma\) | \(k=3\) |
| \(p\) | Simplicial dimension and cochain degree | \(p=k-1=2\) |
| \(q\) | An independently declared memory grade | Not a subsystem count |
| \(Q\) | Complement of the fully factorized tangent projector | Retains two-site and three-site components |
| \(R_k\) | Highest-order reference-dependent component projector | Removes proper-support components |

An abstract \(p\)-simplex has \(p+1\) vertices. A hyperedge of cardinality \(k\) does not by itself supply a simplicial boundary: one must declare a complex containing its faces.

Here a **finite autonomous Hermitian dilation** means one fixed
finite-dimensional total carrier, one fixed time-independent Hermitian
Hamiltonian, and one fixed initial total state whose reduction reproduces
the entire specified trajectory for every \(t\ge0\). The no-go statements
in Lemmas 4.3c and 4.3f use this meaning. They do not address time-by-time
dilations or unrestricted time-dependent Hamiltonians.

The paper assigns no operational authorization or institutional standing. A mathematical witness, an integrity check, and a policy decision have different meanings.

## 2. Product retraction and its derivative

Let \(\sigma=\{1,\ldots,k\}\), with \(k\ge2\), and let
\[
\mathcal H_\sigma=\bigotimes_{j=1}^k\mathcal H_j,\qquad
\dim\mathcal H_j=d_j<\infty.
\]
Write \(\tau_j Z=\operatorname{Tr}_{\sigma\setminus\{j\}}Z\).
Density matrices are positive semidefinite Hermitian matrices of trace one.
The ambient affine space is the trace-one Hermitian space; its translation space
\(\mathcal B_0\) consists of traceless Hermitian matrices.

For a density matrix \(S\), define
\[
\Pi(S)=\bigotimes_{j=1}^k\tau_j S.
\]
This map preserves the single-site marginals and fixes every product density.
At a reference
\(\rho=\bigotimes_j\rho_j\), with \(\operatorname{Tr}\rho_j=1\), write
\[
\iota_j z_j=
\rho_1\otimes\cdots\otimes\rho_{j-1}\otimes z_j
\otimes\rho_{j+1}\otimes\cdots\otimes\rho_k.
\]
For \(Z\in\mathcal B_0\), differentiation on the trace-one affine space gives
\[
PZ=D\Pi_\rho Z=\sum_{j=1}^k\iota_j(\tau_j Z),\qquad Q=I-P.
\]

### 2.1 Boundary states and the full-space extension

For full-rank factors, the product densities form a smooth manifold locally.
At pure or rank-deficient factors, positivity introduces a boundary.
At any product reference, \(\operatorname{im}P\) is the tangent space of the smooth algebraic product manifold formed from normalized Hermitian factors; \(\mathcal B_0\) is the ambient variation space. It is not the set of all feasible two-sided density-matrix velocities at a boundary point.

The software accepts arbitrary matrix perturbations through a separately
declared homogeneous extension, defined near \(\operatorname{Tr}S=1\):
\[
\widehat\Pi(S)=(\operatorname{Tr}S)^{1-k}
              \bigotimes_j\tau_j S.
\]
Its derivative is
\[
\widehat PZ=\sum_j\iota_j(\tau_j Z)
            -(k-1)\operatorname{Tr}(Z)\rho.
\]
It restricts to \(P\) on trace-zero directions. Its full-space image contains
the radial direction \(\rho\) as well as the algebraic tangent space.
The correction term is not the unrestricted derivative of the unnormalized
map \(S\mapsto\bigotimes_j\tau_j S\). The code applies it linearly, without a
trace-dependent numerical threshold.

## 3. Projector identities and the locality correction

### Theorem 4.1 (Idempotence, marginals, and kernel)

On \(\mathcal B_0\),
\[
P^2=P,\qquad \tau_j(PZ)=\tau_j Z,
\]
and
\[
\operatorname{im}P
 =\left\{\sum_j\iota_j z_j:\ z_j=z_j^\dagger,\
                 \operatorname{Tr}z_j=0\right\},
\qquad
\ker P=\{Z:\tau_j Z=0\ \text{for every }j\}.
\]
The image is the algebraic product tangent space described in Section 2.1.

**Proof.** For trace-zero \(z_j\), normalization of the other factors gives
\[
\tau_l(\iota_j z_j)=
\begin{cases}
z_j,&l=j,\\
0,&l\ne j.
\end{cases}
\]
Since \(\operatorname{Tr}\tau_j Z=\operatorname{Tr}Z=0\), this identity
immediately gives marginal preservation. Applying it twice gives \(P^2Z=PZ\).
Each \(PZ\) lies in the displayed sum, and \(P\) fixes every vector in that sum.
Finally, \(PZ=0\) implies \(\tau_j Z=\tau_j(PZ)=0\); the converse follows
from the definition. \(\square\)

Consequently, \(Q^2=Q\), \(PQ=QP=0\), and every single-site marginal of \(QZ\)
vanishes. The term “normal” refers to the chosen complementary subspace;
an oblique \(P\) need not define an orthogonal projection.

### Theorem 4.2 (One-site tangent isolation)

For a Hermitian operator \(h_j\) acting only on site \(j\),
\[
Q\bigl(-i[h_j\otimes I_{\sigma\setminus\{j\}},\rho]\bigr)=0.
\]

**Proof.** The commutator is
\(\iota_j(-i[h_j,\rho_j])\), whose local factor has trace zero.
Theorem 4.1 fixes this elementary tangent vector. Linearity also annihilates
any sum of one-site commutators. \(\square\)

This theorem does not extend to every interaction with support smaller
than \(k\). For \(X\subsetneq\sigma\),
\[
-i[h_X\otimes I,\rho]
 =-i[h_X,\rho_X]\otimes\rho_{\sigma\setminus X},
\]
but \(-i[h_X,\rho_X]\) need not be a sum of one-site variations.

### Counterexample 4.2a (Two-site residual inside a triangle)

Let \(k=3\), \(\rho=|000\rangle\langle000|\), and
\(H=X_1X_2\otimes I_3\), where \(X\) is Pauli \(X\).
Then
\[
L=-i[H,\rho]
 =-i\bigl(|110\rangle\langle000|-|000\rangle\langle110|\bigr).
\]
Every single-site marginal of \(L\) is zero. Thus
\[
PL=0,\qquad QL=L,\qquad \|QL\|_1=2.
\]
The support has size two, strictly smaller than three. The spectator-site
marginal is zero, but that fact does not establish \(QL=0\).
At later times the state is a correlated two-qubit state tensored with
\(|0\rangle\langle0|\); it has no genuine three-party entanglement.

Full support is also insufficient for a nonzero residual: any Hamiltonian
commuting with the reference state has \(L=0\).

### Proposition 4.2b (A distinct highest-order projector)

Let \(E_j Z\) replace subsystem \(j\) by \(\rho_j\), retaining the reduced
operator on all other subsystems, with tensor factors restored to their
declared order:
\[
E_j Z=\rho_j\otimes_j\operatorname{Tr}_j Z,\qquad
R_k=\prod_{j=1}^k(I-E_j).
\]
Here \(\otimes_j\) means insertion at site \(j\).
The \(E_j\) are commuting idempotents: \(E_j^2=E_j\) and
\(E_iE_j=E_jE_i\). Therefore \(R_k^2=R_k\).
If \(Z=Z_X\otimes\rho_{\sigma\setminus X}\) for a proper subset \(X\),
choose \(j\notin X\). Then \(E_jZ=Z\), so \(R_kZ=0\).
This establishes proper-support annihilation for **\(R_k\)**.

The highest-order projector selects the tensor component with a traceless
local factor at every site. It is reference-dependent and is not a connected
information measure; its nonzero value alone is not an entanglement witness. For \(k=2\), it agrees with
\(Q\) on trace-zero perturbations. For \(k>2\), \(Q\) also retains intermediate
orders. In Counterexample 4.2a, \(R_3L=0\) while \(QL=L\).

## 4. Short-time distance and dual witnesses

### Theorem 4.3 (A finite-Hamiltonian lower bound)

Let \(H=H^\dagger\) act on the closed finite system \(\mathcal H_\sigma\).
Assume \(\|H\|_\infty\le g\), \(g>0\), and product initial data \(\rho(0)=\rho\).
Set
\[
\rho(t)=e^{-itH}\rho e^{itH},\quad
D(t)=\|\rho(t)-\Pi(\rho(t))\|_1,\quad
\nu=\|Q(-i[H,\rho])\|_1.
\]
For every \(t\ge0\),
\[
D(t)\ge\nu t-2(1+k^2)g^2t^2
       \ge\nu t-6k^2g^2t^2.
\]
If \(\nu>0\) and \(0\le t\le t_*=\nu/(12k^2g^2)\), then
\(D(t)\ge\nu t/2\), strictly positive for \(t>0\).

**Proof.** Unitary invariance of the trace norm and the commutator estimate
\(\|[H,Z]\|_1\le2\|H\|_\infty\|Z\|_1\) imply uniformly in time
\[
\|\rho'(t)\|_1\le2g,\qquad
\|\rho''(t)\|_1\le4g^2.
\]
Partial trace is trace-norm contractive on Hermitian inputs, so each
single-site marginal obeys the same two bounds. Every marginal density has
trace norm one. Differentiating
\(F(t)=\bigotimes_j\rho_j(t)\), and using trace-norm multiplicativity on
tensor products, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le \sum_j\|\rho_j''(t)\|_1
 +\sum_{i\ne j}\|\rho_i'(t)\|_1\|\rho_j'(t)\|_1\\
&\le4kg^2+4k(k-1)g^2=4k^2g^2.
\end{aligned}
\]
For \(f(t)=\rho(t)-F(t)\), we have \(f(0)=0\), \(f'(0)=n=QL\), and
\(\|f''(t)\|_1\le4(1+k^2)g^2\). The integral remainder gives
\[
f(t)=tn+\int_0^t(t-s)f''(s)\,ds,\qquad
\|f(t)-tn\|_1\le2(1+k^2)g^2t^2.
\]
The reverse triangle inequality establishes the first bound; the second is
weaker for \(k\ge2\). The stated window makes the weaker quadratic term
at most \(\nu t/2\). \(\square\)

Here \(g\) bounds the **whole Hamiltonian**, not
\(\max_j\sum_{X\ni j}\|h_X\|_\infty\).
An interaction decomposition supplies a valid, possibly loose choice
\(g=\sum_X\|h_X\|_\infty\). Lemma 4.3a is the closed-system refinement
that uses the site budgets of a declared decomposition. The global norm
remains in the coefficient. Lemma 4.3b extends that coefficient to the
reduced state of a declared subsystem inside a finite dilation. Lemma 4.3c
is one jump trajectory with no finite autonomous Hermitian dilation. Lemma 4.3d
gives a quadratic coefficient for a finite family of jumps and no
Hamiltonian. On the Lemma 4.3c data that coefficient is \(10\), not the
scalar coefficient \(6\). Lemma 4.3e puts a bounded Hamiltonian beside
that family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\). It is
not the scalar coefficient \(6\). Lemma 4.3f shows that the
acceleration estimate producing the square cannot replace
\((g+G)^2\) by \(g^2+G^2\). The defect coefficient is unchanged.

### Lemma 4.3a (Site-budget refinement on a closed system)

Let
\[
H=\sum_{\alpha=1}^{N}h_\alpha
\]
on the closed finite system \(\mathcal H_\sigma\), where each
\(h_\alpha=h_\alpha^\dagger\) is supported on a declared subset
\(X_\alpha\subseteq\sigma\) and is extended by the identity on the
complement. Let \(g\ge\|H\|_\infty\) and
\[
g_j=\sum_{\alpha:\,j\in X_\alpha}\|h_\alpha\|_\infty.
\]
Keep the product initial state, \(D\), \(\nu\), and
\(f(t)=\rho(t)-\bigotimes_j\rho_j(t)\) of Theorem 4.3. Set
\[
\Gamma
=g^2+g\sum_{j=1}^k g_j+\sum_{i\ne j}g_ig_j.
\]
Then, for every \(t\ge0\),
\[
D(t)\ge\nu t-2\Gamma t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4\Gamma)\), then \(D(t)\ge\nu t/2\).

On the one-term decomposition \(h_1=H\), with declared support \(X_1=\sigma\) and \(g=\|H\|_\infty\), one has
\(g_j=g\) and \(\Gamma=(1+k^2)g^2\), so the quadratic coefficient equals
the leading coefficient of Theorem 4.3. A decomposition with some
\(g_j<g\) can make \(\Gamma\) strictly smaller. A redundant decomposition
can make \(\Gamma\) larger. Theorem 4.3 remains available unchanged.

**Proof.** If \(K=I_j\otimes A\) on \(\mathcal H_j\otimes\mathcal H_R\),
with \(R=\sigma\setminus\{j\}\), then \(\tau_j([K,Z])=0\) for every
matrix \(Z\). In a product basis the kept matrix element is
\[
\sum_b[K,Z]_{(ab),(a'b)}
=\sum_{b,b''}A_{bb''}Z_{(ab''),(a'b)}
-\sum_{b,b''}Z_{(ab),(a'b'')}A_{b''b}.
\]
Renaming \(b''\leftrightarrow b\) in the second sum produces the first,
because the scalar matrix elements of \(A\) commute with those of \(Z\).
Terms of \(H\) supported off site \(j\) therefore drop out:
\[
\tau_j([H,Z])
=\tau_j\Bigl(\Bigl[\sum_{j\in X_\alpha}h_\alpha,\,Z\Bigr]\Bigr).
\]
The commutator estimate
\(\|[B,Z]\|_1\le2\|B\|_\infty\|Z\|_1\) and trace-norm contractivity of
the partial trace on Hermitian inputs give
\(\|\rho'(t)\|_1\le2g\) and \(\|\rho''(t)\|_1\le4g^2\), as in Theorem 4.3.
The same two facts, applied only to the terms that meet site \(j\) and
using \(\|\rho(t)\|_1=1\), give \(\|\rho_j'(t)\|_1\le2g_j\). Since
\(\rho_j''=\tau_j(-i[H,\rho'])\) and \(\|\rho'(t)\|_1\le2g\),
\[
\|\rho_j''(t)\|_1
\le\sum_{j\in X_\alpha}2\|h_\alpha\|_\infty\|\rho'(t)\|_1
\le4gg_j.
\]
Every marginal density has trace norm one.
The product rule and trace-norm multiplicativity give
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j4gg_j+\sum_{i\ne j}(2g_i)(2g_j)\\
&=4g\sum_jg_j+4\sum_{i\ne j}g_ig_j.
\end{aligned}
\]
Hence \(\|f''(t)\|_1\le4\Gamma\). As in Theorem 4.3,
\(f(t)=tn+\int_0^t(t-s)f''(s)\,ds\), so the remainder has trace norm at
most \(4\Gamma\cdot t^2/2=2\Gamma t^2\). The reverse triangle inequality
gives the bound.
If \(\nu>0\), then \(\|H\|_\infty>0\), so \(g>0\) and \(\Gamma\ge g^2>0\).
The stated window makes the quadratic term at most \(\nu t/2\).
The one-term identities are substitutions. \(\square\)

The factor \(g\) in \(\Gamma\) is the global operator-norm budget. The
lemma does not replace it by \(\max_j g_j\). If the state on \(\sigma\)
is only the reduction of a larger closed system, this closed-system
argument does not apply by itself. Lemma 4.3b treats that reduction
when a finite autonomous Hermitian dilation is declared. Neither lemma removes
\(g\).

### Example 4.3a (A strictly sharper coefficient)

Take \(k=3\), \(\rho=|000\rangle\langle000|\), and
\(H=X\otimes X\otimes I\), so \(\|H\|_\infty=1\). Use the one-term
decomposition supported on \(\{1,2\}\), with \(g=1\), \(g_1=g_2=1\),
and \(g_3=0\). Then
\[
\sum_j g_j=2,\qquad
\sum_{i\ne j}g_ig_j=2,\qquad
\Gamma=5.
\]
The quadratic coefficient is \(2\Gamma=10\). Theorem 4.3 with the same
\(g\) has leading coefficient \(2(1+k^2)g^2=20\). The exact state is
\[
|\psi(t)\rangle=\cos t\,|000\rangle-i\sin t\,|110\rangle.
\]
The site-3 marginal is \(|0\rangle\langle0|\) for every \(t\), so its
velocity has trace norm \(0=2g_3\). The site-1 marginal is
\(\operatorname{diag}(\cos^2 t,\sin^2 t)\), with
\[
\|\rho_1'(t)\|_1=2|\sin(2t)|,
\]
equal to \(2g_1\) at \(t=\pi/4\). Counterexample 4.2a gives \(\nu=2\).
Thus \(D(t)\ge2t-10t^2\), and \(D(t)\ge t\) for \(0\le t\le1/10\).
The published Theorem 4.3 window on these data, using the weaker
coefficient \(54g^2\), is only \(0\le t\le1/54\).

This example is an exact symbolic witness. It is not a Python test, and
it does not evaluate \(D(t)\) itself. The code path for Theorem 4.3 is
unchanged and still uses the weaker coefficient.

### Lemma 4.3b (Reduced site-budget bound on a finite dilation)

Let the closed finite carrier be the disjoint union
\(\sigma\sqcup\varepsilon\), with \(k=|\sigma|\ge 2\) and \(\varepsilon\)
nonempty. Let
\[
H=\sum_{\alpha=1}^{N}h_\alpha
\]
be Hermitian on \(\mathcal H_\sigma\otimes\mathcal H_\varepsilon\), where
each \(h_\alpha=h_\alpha^\dagger\) is supported on a declared subset
\(X_\alpha\) of the full site set and is extended by the identity off
that subset. Let \(g\ge\|H\|_\infty\) and, for each system site
\(j\in\sigma\),
\[
g_j=\sum_{\alpha:\,j\in X_\alpha}\|h_\alpha\|_\infty.
\]
A term supported only on \(\varepsilon\) contributes to no system budget
\(g_j\). Let
\[
\rho_{\mathrm{tot}}(t)=e^{-itH}\rho_{\mathrm{tot}}(0)e^{itH},\qquad
\rho_\sigma(t)=\tau_\varepsilon(\rho_{\mathrm{tot}}(t)),
\]
and write \(\rho_j(t)\) for the single-site marginal of
\(\rho_\sigma(t)\). Assume
\(\rho_\sigma(0)=\bigotimes_{j\in\sigma}\rho_j(0)\). Set
\(f(t)=\rho_\sigma(t)-\bigotimes_{j\in\sigma}\rho_j(t)\),
\[
D_\sigma(t)=\|f(t)\|_1,\qquad
\nu_\sigma=\|f'(0)\|_1,
\]
and
\[
\Gamma
=g^2+g\sum_{j\in\sigma}g_j+\sum_{\substack{i,j\in\sigma\\ i\ne j}}g_ig_j.
\]
Then, for every \(t\ge 0\),
\[
D_\sigma(t)\ge\nu_\sigma t-2\Gamma t^2.
\]
If \(\nu_\sigma>0\) and \(0\le t\le\nu_\sigma/(4\Gamma)\), then
\(D_\sigma(t)\ge\nu_\sigma t/2\).

If instead \(H=H_\sigma\otimes I_\varepsilon+I_\sigma\otimes H_\varepsilon\),
then for every initial total state
\[
\rho_\sigma(t)=e^{-itH_\sigma}\rho_\sigma(0)e^{itH_\sigma}.
\]
The norm of \(H_\varepsilon\) does not appear in this trajectory. When
\(\rho_\sigma(0)\) is a site product and \(g\ge\|H_\sigma\|_\infty\),
Lemma 4.3a applies on \(\sigma\) with the site budgets of \(H_\sigma\)
alone.

The factor \(g\) remains in \(\Gamma\). The lemma does not replace it
by \(\max_j g_j\). A reduced generator supplied only as a Lindblad map,
without a finite autonomous Hermitian dilation and a declared norm bound, is not
covered. An environment-only summand can make the admitted \(g\) larger
than the norm of a particular reduced generator.

**Proof.** Lemma 4.3a’s single-site identity, applied on the dilated
carrier, gives
\(\tau_j([H,Z])=\tau_j([\sum_{j\in X_\alpha}h_\alpha,Z])\)
for every matrix \(Z\). Partial trace is trace-norm contractive on
Hermitian inputs, and
\(\|[B,Z]\|_1\le 2\|B\|_\infty\|Z\|_1\). Hence
\(\|\rho_{\mathrm{tot}}'(t)\|_1\le 2g\) and
\(\|\rho_{\mathrm{tot}}''(t)\|_1\le 4g^2\), and the contracted system
derivatives obey the same two bounds. Keeping only the terms that meet
system site \(j\), and using
\(\|\rho_{\mathrm{tot}}'(t)\|_1\le 2g\), gives
\(\|\rho_j'(t)\|_1\le 2g_j\) and \(\|\rho_j''(t)\|_1\le 4gg_j\).

Every system marginal is a density matrix. Differentiating
\(F(t)=\bigotimes_{j\in\sigma}\rho_j(t)\) and using trace-norm
multiplicativity, as in Theorem 4.3, yields
\[
\|F''(t)\|_1
\le\sum_{j\in\sigma}4gg_j+\sum_{\substack{i,j\in\sigma\\ i\ne j}}4g_ig_j.
\]
Thus \(\|f''(t)\|_1\le 4\Gamma\). The integral remainder gives
\(f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds\), so the remainder has trace
norm at most \(2\Gamma t^2\). The reverse triangle inequality is the
bound. If \(\nu_\sigma>0\), then \(\|H\|_\infty>0\), so \(g>0\) and
\(\Gamma\ge g^2>0\). The stated window makes the quadratic term at most
\(\nu_\sigma t/2\).

For the decoupled identity, \(H_\sigma\otimes I\) commutes with
\(I\otimes H_\varepsilon\), so
\(e^{-itH}=e^{-itH_\sigma}\otimes e^{-itH_\varepsilon}\).
In a product basis, conjugation by \(I\otimes V\) does not change the
partial trace over \(\varepsilon\). The summed matrix element is
\[
\sum_b\sum_{c,c'}V_{bc}Z_{(ac),(a'c')}V^*_{bc'}
=\sum_c Z_{(ac),(a'c)},
\]
because \(\sum_b V^*_{bc'}V_{bc}=\delta_{c'c}\). Therefore
\(\tau_\varepsilon((U\otimes V)Z(U^\dagger\otimes V^\dagger))
=U\,\tau_\varepsilon(Z)\,U^\dagger\).
Applied to \(\rho_{\mathrm{tot}}(0)\), this is the reduced unitary
orbit. Lemma 4.3a applies on that orbit, and \(\|H_\varepsilon\|_\infty\)
is not an input. \(\square\)

### Example 4.3b (A non-unitary reduced witness)

Take \(\sigma=\{1,2,3\}\), \(\varepsilon=\{4\}\), and
\[
H=(X\otimes X\otimes I)\otimes|0\rangle\langle0|,
\]
so \(\|H\|_\infty=1\). Use the one-term decomposition supported on
\(\{1,2,4\}\), with \(g=1\), \(g_1=g_2=1\), and \(g_3=0\). Then
\[
\sum_{j\in\sigma}g_j=2,\qquad
\sum_{\substack{i,j\in\sigma\\ i\ne j}}g_ig_j=2,\qquad
\Gamma=5.
\]
The quadratic coefficient is \(2\Gamma=10\). Theorem 4.3 on a closed
three-site system with the same \(g\) has leading coefficient
\(2(1+k^2)g^2=20\).

Let \(|\Psi(0)\rangle=(|0000\rangle+|0001\rangle)/\sqrt{2}\). The system
reduction is \(|000\rangle\langle000|\). Here \(H|0001\rangle=0\), while
on the environment-\(|0\rangle\) sector \(H\) acts as
\(X\otimes X\otimes I\). Thus
\[
|\Psi(t)\rangle
=\frac1{\sqrt2}
\Big(\big(\cos t\,|000\rangle-i\sin t\,|110\rangle\big)|0\rangle
+|000\rangle|1\rangle\Big).
\]
The environment branches are orthogonal, so
\[
\rho_\sigma(t)
=\frac12|\varphi(t)\rangle\langle\varphi(t)|
+\frac12|000\rangle\langle000|,
\]
where \(|\varphi(t)\rangle=\cos t\,|000\rangle-i\sin t\,|110\rangle\).

Let \(c=\cos t\), \(s=\sin t\), \(a=(1+c^2)/2\), \(b=s^2/2\), and
\(w=ics/2\). Then \(a+b=1\), and the only nonzero computational matrix
elements of \(\rho_\sigma\) are
\[
\langle000|\rho_\sigma|000\rangle=a,\quad
\langle110|\rho_\sigma|110\rangle=b,\quad
\langle000|\rho_\sigma|110\rangle=w.
\]
The site-3 marginal is \(|0\rangle\langle0|\). The site-1 and site-2
marginals are \(\operatorname{diag}(a,b)\). Set
\(F=\operatorname{diag}(a,b)\otimes\operatorname{diag}(a,b)\otimes|0\rangle\langle0|\).
The difference \(f=\rho_\sigma-F\) is zero off
\(\operatorname{span}\{|000\rangle,|100\rangle,|010\rangle,|110\rangle\}\).
On that span its diagonal entries are \(ab,-ab,-ab,ab\), and its only
off-diagonal entry is \(w\) between \(|000\rangle\) and \(|110\rangle\).
The eigenvalues are \(-ab,-ab,ab+|w|,ab-|w|\).
The singular values are \(ab,ab,ab+|w|,|ab-|w||\), so
\[
D_\sigma(t)=2ab+2\max(ab,|w|),
\]
with \(ab=s^2(1+c^2)/4\) and \(|w|=|cs|/2\).

On a right neighborhood of \(0\), \(ab\le|w|\) and
\[
D_\sigma(t)
=|\sin t\cos t|+\frac12\sin^2 t\,(1+\cos^2 t).
\]
The right derivative at \(0\) is \(1\). Since \(f(0)=0\),
\(\nu_\sigma=\|f'(0)\|_1=1\). Therefore
\(D_\sigma(t)\ge t-10t^2\), and \(D_\sigma(t)\ge t/2\) for
\(0\le t\le 1/20\).

For \(t\in[0,\pi/2]\) the nonzero eigenvalues of \(\rho_\sigma(t)\) are
\((1\pm\cos t)/2\). They are not constant, so the reduced trajectory is
not a unitary orbit on \(\mathcal H_\sigma\). At \(t=\pi/2\) the state
is \(\tfrac12|000\rangle\langle000|+\tfrac12|110\rangle\langle110|\),
with purity \(1/2\) and \(D_\sigma=1\).

This example is an exact symbolic witness. It is not a Python test.
The code path for Theorem 4.3 is unchanged and still uses the weaker
coefficient.

### Lemma 4.3c (A jump trajectory with no finite autonomous Hermitian dilation)

Let \(k=2\) and
\[
\mathcal L(\rho)
=K\rho K^\dagger-\frac12\{K^\dagger K,\rho\},\qquad
K=|00\rangle\langle11|.
\]
Set \(\rho(0)=|11\rangle\langle11|\). Then, for every \(t\ge 0\),
\[
\rho(t)
=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|.
\]
Both single-site marginals equal
\((1-e^{-t})|0\rangle\langle0|+e^{-t}|1\rangle\langle1|\), and
\[
D(t)=4e^{-t}(1-e^{-t}),\qquad
\nu=\|f'(0)\|_1=4.
\]
Hence \(D(t)\ge 4t-6t^2\). If \(0\le t\le 1/3\), then \(D(t)\ge 2t\).

No fixed finite-dimensional time-independent Hermitian Hamiltonian,
with a fixed initial total state, has this reduced trajectory for all \(t\ge 0\). The obstruction is that the
population \(\langle11|\rho(t)|11\rangle=e^{-t}\) is not a finite sum of
characters \(e^{-i\omega t}\). Lemma 4.3b therefore supplies neither a
norm \(g\) nor site budgets \(g_j\). The quadratic lower bound still
holds for this one generator, with coefficient \(6\), by the scalar
inequality in the proof. Replacing \(g\) by \(\max_j g_j\) is not
settled. Lemma 4.3d gives a coarser coefficient for a finite family of
jumps and no Hamiltonian. It does not recover the coefficient \(6\).
Lemma 4.3e puts a bounded Hamiltonian beside that family. The resulting
coefficient is \(2(1+k^2)(g+G)^2\), not \(6\).

**Proof.** Let \(p(t)=\langle11|\rho(t)|11\rangle\). On diagonal states
the generator acts by
\(\mathcal L(|11\rangle\langle11|)=|00\rangle\langle00|-|11\rangle\langle11|\)
and \(\mathcal L(|00\rangle\langle00|)=0\). Thus \(\dot p=-p\) with
\(p(0)=1\), so \(p(t)=e^{-t}\) and
\(\rho(t)=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|\).
The partial traces are the stated marginals. Their product is diagonal,
with entries
\((1-e^{-t})^2\), \((1-e^{-t})e^{-t}\), \((1-e^{-t})e^{-t}\), and
\(e^{-2t}\). Subtracting from \(\rho(t)\) leaves the diagonal
\[
e^{-t}(1-e^{-t})\cdot(1,-1,-1,1).
\]
The trace norm is \(D(t)=4e^{-t}(1-e^{-t})\). At \(t=0\) the derivative
of this diagonal matrix is \(\operatorname{diag}(1,-1,-1,1)\), whose
trace norm is \(4\). Since \(f(0)=0\), one has \(\nu=4\).

Set \(u(t)=e^{-t}-e^{-2t}\), so \(D=4u\), \(u(0)=0\), and \(u'(0)=1\).
Then
\[
u''(t)+3=e^{-t}-4e^{-2t}+3.
\]
With \(s=e^{-t}\in(0,1]\),
\[
s-4s^2+3=-4(s-1)\bigl(s+\tfrac34\bigr).
\]
The right-hand side is nonnegative on \((0,1]\). Thus \(u''\ge-3\).
The function \(u'(t)-(1-3t)\) vanishes at \(0\) and has nonnegative
derivative, so \(u'(t)\ge 1-3t\). Integrating from \(0\) gives
\(u(t)\ge t-\tfrac32 t^2\). Therefore \(D(t)\ge 4t-6t^2\). On
\(0\le t\le 1/3\) the quadratic term is at most \(2t\), and
\(D(t)\ge 2t\).

Suppose a fixed finite-dimensional time-independent Hermitian \(H\) and a density
\(\rho_{\mathrm{tot}}\) satisfy
\(\tau(e^{-itH}\rho_{\mathrm{tot}}e^{itH})=\rho(t)\) for every \(t\ge 0\).
In an eigenbasis of \(H\), the population
\(\langle11|\rho(t)|11\rangle\) would be a finite sum
\(\sum_k c_k e^{-i\omega_k t}\) with real frequencies \(\omega_k\).
The functions \(e^{\lambda t}\) for distinct complex \(\lambda\) are
linearly independent on \([0,\infty)\): a shortest nontrivial relation
\(\sum_j c_j e^{\lambda_j t}=0\), differentiated and subtracted against
\(\lambda_n\) times itself, produces a shorter relation. The exponent
\(-1\) is not equal to any \(-i\omega_k\). Independence forces the
coefficient of \(e^{-t}\) to vanish, contradicting
\(\langle11|\rho(t)|11\rangle=e^{-t}\). Hence no such finite autonomous Hermitian
dilation exists. \(\square\)

### Lemma 4.3d (Quadratic coefficient for a finite family of jumps)

Let \(k\ge 2\), and let the carrier be a finite product of \(k\) sites. Let
\[
\mathcal L(X)
=\sum_{\alpha=1}^{m}
\Bigl(
K_\alpha X K_\alpha^\dagger
-\frac12\{K_\alpha^\dagger K_\alpha,\,X\}
\Bigr),
\]
with no Hamiltonian term. Let
\[
G\ge\sum_{\alpha=1}^{m}\|K_\alpha\|_\infty^2.
\]
Let \(\rho(0)\) be a product of its single-site marginals, and let
\(\rho(t)=\exp(t\mathcal L)\rho(0)\). Keep \(D\), \(f\), and the
single-site marginals of Theorem 4.3, and set
\(\nu=\|f'(0)\|_1\). Then, for every \(t\ge 0\),
\[
D(t)
\ge\nu t-2(1+k^2)G^2t^2
\ge\nu t-6k^2G^2t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)G^2)\), then
\(D(t)\ge\nu t/2\). The weaker coefficient yields the same conclusion
on the smaller window \(0\le t\le\nu/(12k^2G^2)\).

The bound is a uniform second-derivative estimate, not an exact defect
formula. On the data of Lemma 4.3c one may take \(m=1\),
\(K_1=|00\rangle\langle11|\), and \(G=1\). Then
\(2(1+k^2)G^2=10\) and the half-speed window is \(0\le t\le 1/5\).
Lemma 4.3c’s coefficient is \(6\) and its window is \(0\le t\le 1/3\).
Those sharper scalar values are not recovered. At \(t=0\),
\(\|\rho'(0)\|_1=2=2G\), so the first-derivative budget is achieved on
that example. The quadratic coefficient is not.

No Hamiltonian summand is included in this lemma. Lemma 4.3e puts a
bounded Hamiltonian beside the same jump family and replaces the
quadratic coefficient by \(2(1+k^2)(g+G)^2\). That extension does not
recover the coefficient \(6\). The supports of the jumps are not
used, and \(G\) is not replaced by a maximum over sites. The global
factor \(g\) of Lemmas 4.3a and 4.3b is not removed, and replacement of
\(g\) by \(\max_j g_j\) is not claimed. The population argument of
Lemma 4.3c is not extended: this lemma does not assert that a general
jump trajectory lacks a finite autonomous Hermitian dilation.

**Proof.** For every matrix \(K\),
\(\|K\|_\infty^2=\|K^\dagger K\|_\infty\), because
\(\|K\|_\infty^2=\sup_{\|v\|=1}\langle v,K^\dagger K v\rangle\) and
\(K^\dagger K\) is positive. For every matrix \(X\) and all bounded \(B,C\),
\[
\|BXC\|_1\le\|B\|_\infty\|X\|_1\|C\|_\infty.
\]
Indeed \(\|X\|_1=\sup_{\|W\|_\infty\le 1}|\operatorname{Tr}(W^\dagger X)|\),
and
\[
\begin{aligned}
|\operatorname{Tr}(W^\dagger BXC)|
&=|\operatorname{Tr}((CW^\dagger B)X)|\\
&\le\|CW^\dagger B\|_\infty\|X\|_1\\
&\le\|C\|_\infty\|W\|_\infty\|B\|_\infty\|X\|_1.
\end{aligned}
\]
If \(\|W\|_\infty\le 1\), the right-hand side is at most
\(\|B\|_\infty\|C\|_\infty\|X\|_1\). Taking the supremum gives the
sandwich. Thus \(\|KXK^\dagger\|_1\le\|K\|_\infty^2\|X\|_1\) and
\(\|K^\dagger KX\|_1\le\|K\|_\infty^2\|X\|_1\), and the same bound holds
for \(XK^\dagger K\). Each jump contributes at most
\(2\|K_\alpha\|_\infty^2\|X\|_1\), so
\[
\|\mathcal L(X)\|_1\le 2G\|X\|_1
\]
for every matrix \(X\).

The generator \(\mathcal L\) is trace-annihilating and Hermiticity-preserving. For the trace,
\(\operatorname{Tr}(KXK^\dagger)=\operatorname{Tr}(K^\dagger KX)\) and
\(\operatorname{Tr}(\{K^\dagger K,X\})=2\operatorname{Tr}(K^\dagger KX)\).
For the adjoint,
\((KXK^\dagger)^\dagger=KX^\dagger K^\dagger\) and
\((K^\dagger KX)^\dagger=X^\dagger K^\dagger K\), so the formula for
\(\mathcal L(X^\dagger)\) is \(\mathcal L(X)^\dagger\). The bound
\(\|\mathcal L(X)\|_1\le 2G\|X\|_1\) makes
\(\sum_n t^n/n!\,\mathcal L^n(\rho(0))\) absolutely convergent. Call the
sum \(\rho(t)\). Termwise differentiation, dominated by the same
scalar majorant, gives \(\rho'(t)=\mathcal L(\rho(t))\). For \(n\ge 1\),
\(\mathcal L^n(\rho(0))\) is Hermitian and has trace zero, so
\(\rho(t)\) is Hermitian and \(\operatorname{Tr}\rho(t)=1\). The exponential semigroup \(e^{t\mathcal L}\) preserves trace and Hermiticity.

Let \(A=-\tfrac12\sum_\alpha K_\alpha^\dagger K_\alpha\), and write
\(\mathcal J(X)=\sum_\alpha K_\alpha XK_\alpha^\dagger\), so
\(\mathcal L(X)=\mathcal J(X)+AX+XA\). The matrix \(A\) is Hermitian.
Set \(\Phi_t(X)=e^{tA}Xe^{tA}\). Then
\(\frac{d}{dt}\Phi_t(X)=A\Phi_t(X)+\Phi_t(X)A\).
The same sandwich gives
\(\|\mathcal J(X)\|_1\le G\|X\|_1\). Also
\(\langle v,Av\rangle=-\tfrac12\sum_\alpha\|K_\alpha v\|^2\le 0\).
For \(t\ge 0\) and any vector \(v\),
\[
\frac{d}{dt}\|e^{tA}v\|^2
=2\langle e^{tA}v,\,A e^{tA}v\rangle\le 0,
\]
so \(\|e^{tA}\|_\infty\le 1\) and \(\|\Phi_t(X)\|_1\le\|X\|_1\).

If \(\delta'(t)=\mathcal L(\delta(t))\) and \(\delta(0)=0\), the bound on
\(\mathcal L\) gives
\(\|\delta(t)\|_1\le\int_0^t 2G\|\delta(s)\|_1\,ds\). Iterating and
writing \(M(t)=\sup_{0\le s\le t}\|\delta(s)\|_1\) produces
\(\|\delta(t)\|_1\le M(t)(2Gt)^n/n!\) for every \(n\), hence
\(\delta(t)=0\). The linear equation therefore has at most one
solution.

Define \(\rho_0(t)=\Phi_t(\rho(0))\) and
\[
\rho_{n+1}(t)
=\int_0^t\Phi_{t-s}(\mathcal J(\rho_n(s)))\,ds.
\]
The norm bounds give \(\|\rho_0(t)\|_1\le 1\). If
\(\|\rho_n(s)\|_1\le (Gs)^n/n!\), then
\[
\|\rho_{n+1}(t)\|_1
\le\int_0^t G\frac{(Gs)^n}{n!}\,ds
=\frac{(Gt)^{n+1}}{(n+1)!}.
\]
Thus \(\sum_n\|\rho_n(t)\|_1\le e^{Gt}\). Let
\(S(t)=\sum_{n=0}^\infty\rho_n(t)\). The majorant
\(\sum_n G(Gs)^n/n!=Ge^{Gs}\) is integrable on \([0,t]\), so
\[
S(t)
=\Phi_t(\rho(0))
+\int_0^t\Phi_{t-s}(\mathcal J(S(s)))\,ds.
\]
The sum \(S\) is continuous, so the integrand is continuous for
\(0\le s\le t\). Leibniz's rule differentiates
\(\Phi_t(\rho(0))\) into \(A\Phi_t(\rho(0))+\Phi_t(\rho(0))A\), adds the
upper-limit term \(\mathcal J(S(t))\), and adds
\[
\int_0^t
\bigl(
A\Phi_{t-s}(\mathcal J(S(s)))
+\Phi_{t-s}(\mathcal J(S(s)))A
\bigr)\,ds.
\]
Therefore
\(S'(t)=AS(t)+S(t)A+\mathcal J(S(t))=\mathcal L(S(t))\), and
\(S(0)=\rho(0)\). Uniqueness gives \(S=\rho\).

If \(X\) is positive semidefinite, then so are \(\mathcal J(X)\) and
\(\Phi_t(X)\), the latter because
\(\langle v,\Phi_t(X)v\rangle=\langle e^{tA}v,\,X e^{tA}v\rangle\).
Each \(\rho_n(t)\) is therefore positive semidefinite. The partial sums
are positive semidefinite and that cone is closed, so the sum
\(\rho(t)\) is positive semidefinite. Its eigenvalues are nonnegative
and sum to \(1\), hence \(\|\rho(t)\|_1=1\).

Consequently \(\|\rho'(t)\|_1=\|\mathcal L(\rho(t))\|_1\le 2G\).
The same estimate on the matrix \(\rho'(t)\) gives
\(\|\rho''(t)\|_1\le 2G\|\rho'(t)\|_1\le 4G^2\). Partial trace is
trace-norm contractive on Hermitian inputs, and both derivatives are
Hermitian, so \(\|\rho_j'(t)\|_1\le 2G\) and
\(\|\rho_j''(t)\|_1\le 4G^2\). Every marginal density has trace norm
one. Differentiating \(F(t)=\bigotimes_j\rho_j(t)\) and using
trace-norm multiplicativity, as in Theorem 4.3, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j 4G^2+\sum_{i\ne j}(2G)(2G)\\
&=4kG^2+4k(k-1)G^2=4k^2G^2.
\end{aligned}
\]
Hence \(\|f''(t)\|_1\le 4G^2+4k^2G^2=4(1+k^2)G^2\).

Finite dimensionality makes \(t\mapsto\rho(t)\) smooth. Since
\(\rho(0)\) is a product, \(f(0)=0\). As in Theorem 4.3,
\[
f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds,
\]
so the remainder has trace norm at most
\(4(1+k^2)G^2\cdot t^2/2=2(1+k^2)G^2t^2\). The reverse triangle
inequality is the first bound. For \(k\ge 2\),
\[
6k^2-2(1+k^2)=2(2k^2-1)\ge 14>0,
\]
so the second bound is weaker.

If \(\nu>0\), then \(G>0\). The product rule and the bounds already
proved give \(\|F'(0)\|_1\le\sum_j 2G=2kG\), hence
\(\nu=\|f'(0)\|_1\le 2G+2kG=2(1+k)G\). The stated window makes
\(2(1+k^2)G^2t^2\) at most \(\nu t/2\). The weaker window does the same
for \(6k^2G^2t^2\).

On the Lemma 4.3c data, \(G=1\) and \(k=2\), so the quadratic
coefficient is \(10\) and
\(\nu/(4(1+k^2)G^2)=4/20=1/5\). Lemma 4.3c records
\(\mathcal L(|11\rangle\langle11|)
=|00\rangle\langle00|-|11\rangle\langle11|\), whose trace norm is
\(2=2G\). The comparison with the coefficient \(6\) is substitution of
that lemma’s bound. \(\square\)

### Lemma 4.3e (Quadratic coefficient for a bounded Hamiltonian beside jumps)

Let \(k\ge 2\), and let the carrier be a finite product of \(k\) sites. Let
\(H=H^\dagger\) and
\[
\mathcal L(X)
=-i[H,X]
+\sum_{\alpha=1}^{m}
\Bigl(
K_\alpha X K_\alpha^\dagger
-\frac12\{K_\alpha^\dagger K_\alpha,\,X\}
\Bigr),
\]
with \(g\ge\|H\|_\infty\) and
\[
G\ge\sum_{\alpha=1}^{m}\|K_\alpha\|_\infty^2.
\]
Let \(\rho(0)\) be a product of its single-site marginals, and let
\(\rho(t)=\exp(t\mathcal L)\rho(0)\). Keep \(D\), \(f\), and the
single-site marginals of Theorem 4.3, and set
\(\nu=\|f'(0)\|_1\). Then, for every \(t\ge 0\),
\[
D(t)
\ge\nu t-2(1+k^2)(g+G)^2t^2
\ge\nu t-6k^2(g+G)^2t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)(g+G)^2)\), then
\(D(t)\ge\nu t/2\). The weaker coefficient yields the same conclusion
on the smaller window \(0\le t\le\nu/(12k^2(g+G)^2)\).

If \(G=0\), the quadratic coefficient equals the leading coefficient
\(2(1+k^2)g^2\) of Theorem 4.3. If \(g=0\), it equals the coefficient
\(2(1+k^2)G^2\) of Lemma 4.3d.

The bound is a uniform second-derivative estimate. The triangle
inequality produces the square \((g+G)^2=g^2+2gG+G^2\). The cross term
\(2gG\) is not removed, and \((g+G)^2\) is not replaced by \(g^2+G^2\).
Lemma 4.3f shows that the state-acceleration bound used to reach this
square cannot make that replacement. The defect coefficient of this
lemma is not improved. The scalar coefficient \(6\) and the window
\(1/3\) are not recovered.

On the witness \(k=2\), \(m=1\), \(K=|00\rangle\langle11|\),
\(H=|00\rangle\langle00|-|11\rangle\langle11|\), and
\(\rho(0)=|11\rangle\langle11|\), one has \(g=1\) and \(G=1\). The
quadratic coefficient is \(40\) and the half-speed window is
\(0\le t\le 1/20\). The Hamiltonian commutes with the trajectory of
Lemma 4.3c, so that trajectory is the mixed evolution. Lemma 4.3c
still gives the coefficient \(6\) and the window \(1/3\). At \(t=0\),
\(\|\rho'(0)\|_1=2\), while the first-derivative budget is
\(2(g+G)=4\). The budget is not achieved, and the quadratic
coefficient is not sharp.

Site budgets of \(H\) are not used. Jump supports are not used. The
global factor \(g\) is not removed, and replacement by \(\max_j g_j\)
is not claimed. This lemma does not assert that a general mixed
trajectory lacks a finite autonomous Hermitian dilation. The witness trajectory
equals that of Lemma 4.3c, so that one trajectory still has none.
The witness is exact and symbolic. It is not a Python test. The code
path for Theorem 4.3 is unchanged.

**Proof.** The carrier is finite-dimensional, so \(\mathcal L\) is a
bounded linear map on a finite-dimensional space and the power series
for \(\exp(t\mathcal L)\) converges absolutely. Write
\[
A=-\frac12\sum_{\alpha=1}^{m}K_\alpha^\dagger K_\alpha,\qquad
\mathcal J(X)=\sum_{\alpha=1}^{m}K_\alpha XK_\alpha^\dagger,
\]
and \(B=-iH+A\). Then \(A=A^\dagger\), \(B^\dagger=iH+A\), and
\[
B+B^\dagger=2A=-\sum_{\alpha=1}^{m}K_\alpha^\dagger K_\alpha.
\]
For every vector \(w\),
\(\langle w,(B+B^\dagger)w\rangle=-\sum_\alpha\|K_\alpha w\|^2\le 0\).
For \(t\ge 0\) and any vector \(v\),
\[
\frac{d}{dt}\|e^{tB}v\|^2
=\langle e^{tB}v,\,(B+B^\dagger)e^{tB}v\rangle\le 0,
\]
so \(\|e^{tB}\|_\infty\le 1\). The same identity for \(B^\dagger\) gives
\(\|e^{tB^\dagger}\|_\infty\le 1\).

Lemma 4.3d’s sandwich
\(\|CXD\|_1\le\|C\|_\infty\|X\|_1\|D\|_\infty\) therefore yields
\(\|\Phi_t(X)\|_1\le\|X\|_1\) for
\(\Phi_t(X)=e^{tB}Xe^{tB^\dagger}\), and
\(\|\mathcal J(X)\|_1\le G\|X\|_1\). The same lemma bounds the jump
summand by \(2G\|X\|_1\). The commutator estimate
\(\|[H,X]\|_1\le 2\|H\|_\infty\|X\|_1\) gives
\[
\|\mathcal L(X)\|_1
\le 2g\|X\|_1+2G\|X\|_1
=2(g+G)\|X\|_1.
\]

Trace: \(\operatorname{Tr}(-i[H,X])=0\), and
\(\operatorname{Tr}(KXK^\dagger)=\operatorname{Tr}(K^\dagger KX)\) while
\(\operatorname{Tr}(\{K^\dagger K,X\})=2\operatorname{Tr}(K^\dagger KX)\),
so each jump has trace zero. Adjoints:
\((-i[H,X])^\dagger=-i[H,X^\dagger]\) because \(H=H^\dagger\), and
\((KXK^\dagger)^\dagger=KX^\dagger K^\dagger\),
\((K^\dagger KX)^\dagger=X^\dagger K^\dagger K\). Thus \(\mathcal L\)
is trace-annihilating and Hermiticity-preserving. For \(n\ge 1\),
\(\mathcal L^n(\rho(0))\) is Hermitian and has trace zero, so
\(\rho(t)\) is Hermitian and \(\operatorname{Tr}\rho(t)=1\). The exponential semigroup \(e^{t\mathcal L}\) preserves trace and Hermiticity. Termwise
differentiation of the power series gives
\(\rho'(t)=\mathcal L(\rho(t))\).

If \(\delta'(t)=\mathcal L(\delta(t))\) and \(\delta(0)=0\), then
\(\|\delta(t)\|_1\le\int_0^t 2(g+G)\|\delta(s)\|_1\,ds\). Writing
\(M(t)=\sup_{0\le s\le t}\|\delta(s)\|_1\) and iterating gives
\(\|\delta(t)\|_1\le M(t)\,(2(g+G)t)^n/n!\) for every \(n\), hence
\(\delta(t)=0\). The linear equation has at most one solution.

Differentiate \(\Phi_t\). Since
\(\frac{d}{dt}e^{tB}=Be^{tB}\) and
\(\frac{d}{dt}e^{tB^\dagger}=e^{tB^\dagger}B^\dagger\),
\[
\frac{d}{dt}\Phi_t(X)
=B\Phi_t(X)+\Phi_t(X)B^\dagger
=-i[H,\Phi_t(X)]+A\Phi_t(X)+\Phi_t(X)A.
\]
Define \(\rho_0(t)=\Phi_t(\rho(0))\) and
\[
\rho_{n+1}(t)
=\int_0^t\Phi_{t-s}(\mathcal J(\rho_n(s)))\,ds.
\]
The norm bounds give \(\|\rho_0(t)\|_1\le 1\). If
\(\|\rho_n(s)\|_1\le (Gs)^n/n!\), then
\[
\|\rho_{n+1}(t)\|_1
\le\int_0^t G\frac{(Gs)^n}{n!}\,ds
=\frac{(Gt)^{n+1}}{(n+1)!}.
\]
Thus \(\sum_n\|\rho_n(t)\|_1\le e^{Gt}\). Let
\(S(t)=\sum_{n=0}^\infty\rho_n(t)\). The majorant
\(\sum_n G(Gs)^n/n!=Ge^{Gs}\) is integrable on \([0,t]\), so
\[
S(t)
=\Phi_t(\rho(0))
+\int_0^t\Phi_{t-s}(\mathcal J(S(s)))\,ds.
\]
The sum \(S\) is continuous, so the integrand is continuous for
\(0\le s\le t\). Leibniz’s rule differentiates
\(\Phi_t(\rho(0))\) into
\(-i[H,\Phi_t(\rho(0))]+A\Phi_t(\rho(0))+\Phi_t(\rho(0))A\), adds the
upper-limit term \(\mathcal J(S(t))\), and adds
\[
\int_0^t
\bigl(
-i[H,\Phi_{t-s}(\mathcal J(S(s)))]
+A\Phi_{t-s}(\mathcal J(S(s)))
+\Phi_{t-s}(\mathcal J(S(s)))A
\bigr)\,ds.
\]
Therefore \(S'(t)=\mathcal L(S(t))\) and \(S(0)=\rho(0)\). Uniqueness
gives \(S=\rho\).

If \(X\) is positive semidefinite, then so is \(\mathcal J(X)\), and
\(\langle v,\Phi_t(X)v\rangle
=\langle e^{tB^\dagger}v,\,X e^{tB^\dagger}v\rangle\ge 0\).
Each \(\rho_n(t)\) is therefore positive semidefinite. The partial sums
are positive semidefinite and that cone is closed, so \(\rho(t)\) is
positive semidefinite. Its eigenvalues are nonnegative and sum to \(1\),
hence \(\|\rho(t)\|_1=1\).

Consequently
\(\|\rho'(t)\|_1=\|\mathcal L(\rho(t))\|_1\le 2(g+G)\). The same
estimate on \(\rho'(t)\) gives
\(\|\rho''(t)\|_1\le 2(g+G)\|\rho'(t)\|_1\le 4(g+G)^2\). Both
derivatives are Hermitian. Partial trace is trace-norm contractive on
Hermitian inputs, so \(\|\rho_j'(t)\|_1\le 2(g+G)\) and
\(\|\rho_j''(t)\|_1\le 4(g+G)^2\). Every marginal density has trace
norm one. Differentiating \(F(t)=\bigotimes_j\rho_j(t)\) and using
trace-norm multiplicativity, as in Theorem 4.3, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j 4(g+G)^2
+\sum_{i\ne j}\bigl(2(g+G)\bigr)^2\\
&=4k(g+G)^2+4k(k-1)(g+G)^2
=4k^2(g+G)^2.
\end{aligned}
\]
Hence
\(\|f''(t)\|_1\le 4(g+G)^2+4k^2(g+G)^2=4(1+k^2)(g+G)^2\).

Since \(\rho(0)\) is a product, \(f(0)=0\). As in Theorem 4.3,
\[
f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds,
\]
so the remainder has trace norm at most
\(4(1+k^2)(g+G)^2\cdot t^2/2=2(1+k^2)(g+G)^2t^2\). The reverse
triangle inequality is the first bound. For \(k\ge 2\),
\[
6k^2-2(1+k^2)=2(2k^2-1)\ge 14>0,
\]
so the second bound is weaker.

If \(\nu>0\), then \(g+G>0\). The product rule and the bounds already
proved give \(\|F'(0)\|_1\le\sum_j 2(g+G)=2k(g+G)\), hence
\(\nu=\|f'(0)\|_1\le 2(g+G)+2k(g+G)=2(1+k)(g+G)\). The stated window
makes \(2(1+k^2)(g+G)^2t^2\) at most \(\nu t/2\). The weaker window
does the same for \(6k^2(g+G)^2t^2\).

The substitutions \(G=0\) and \(g=0\) are the two endpoint claims.

For the witness, order the basis as
\(|00\rangle,|01\rangle,|10\rangle,|11\rangle\). Then
\(H=\operatorname{diag}(1,0,0,-1)\), so \(\|H\|_\infty=1\). Also
\(\|K\|_\infty=1\), and one may take \(G=1\). Let
\[
\rho_\star(t)
=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|
\]
be the trajectory of Lemma 4.3c. Both \(H\) and \(\rho_\star(t)\) are
diagonal in this basis, so \([H,\rho_\star(t)]=0\). Lemma 4.3c records
\(\mathcal L_0(|11\rangle\langle11|)
=|00\rangle\langle00|-|11\rangle\langle11|\) and
\(\mathcal L_0(|00\rangle\langle00|)=0\) for the pure jump generator
\(\mathcal L_0\). Linearity gives
\[
\mathcal L_0(\rho_\star(t))
=e^{-t}|00\rangle\langle00|-e^{-t}|11\rangle\langle11|
=\rho_\star'(t).
\]
Thus \(\rho_\star'(t)=\mathcal L(\rho_\star(t))\) and
\(\rho_\star(0)=\rho(0)\). Uniqueness gives \(\rho=\rho_\star\).
Lemma 4.3c therefore supplies
\(D(t)=4e^{-t}(1-e^{-t})\), \(\nu=4\), the coefficient \(6\), and the
window \(1/3\).

The mixed coefficient is \(2(1+4)(1+1)^2=40\), and
\[
\nu/\bigl(4(1+k^2)(g+G)^2\bigr)=4/(4\cdot 5\cdot 4)=1/20.
\]
At \(t=0\),
\(\rho'(0)=|00\rangle\langle00|-|11\rangle\langle11|\). Its eigenvalues
are \(1,0,0,-1\), so its trace norm is \(2\). The first-derivative
budget is \(2(g+G)=4\). The population identity of Lemma 4.3c applies
to \(\rho_\star\), so this one trajectory has no finite autonomous Hermitian
dilation. \(\square\)

### Lemma 4.3f (The acceleration cross term does not drop)

Let the carrier be two qubits. Let
\(S=|0\rangle\langle0|+i|1\rangle\langle1|\),
\(Z=|0\rangle\langle0|-|1\rangle\langle1|\),
\(H=Z\otimes I\), and \(K=S\otimes I\). Let
\[
|+\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\qquad
\rho(0)=|+\rangle\langle+|\otimes|0\rangle\langle0|.
\]
Then \(g=\|H\|_\infty=1\) and \(G=\|K\|_\infty^2=1\) are admissible in
Lemma 4.3e, and
\[
\|\rho''(0)\|_1=10.
\]
In particular
\[
4(g^2+G^2)=8<\|\rho''(0)\|_1<16=4(g+G)^2.
\]
The state-acceleration estimate
\(\|\rho''(t)\|_1\le 4(g+G)^2\) of that lemma cannot be replaced by
\(\|\rho''(t)\|_1\le 4(g^2+G^2)\).

The same data give \(\|\rho'(0)\|_1=\sqrt{10}\). The first-derivative
budget \(2(g+G)=4\) is not achieved. The acceleration budget \(16\) is
not achieved either. The witness forces a gap of \(2\) above
\(4(g^2+G^2)\). It does not force the full cross contribution
\(8gG=8\) inside \(4(g+G)^2\).

The orbit is the product \(A(t)\otimes|0\rangle\langle0|\), with
\[
A(t)=\begin{pmatrix}1/2&c(t)\\\overline{c(t)}&1/2\end{pmatrix},\qquad
c(t)=\tfrac12 e^{-(1+3i)t}.
\]
Thus \(D(t)=0\) and \(\nu=0\). Both
\(\nu t-2(1+k^2)(g+G)^2t^2\) and
\(\nu t-2(1+k^2)(g^2+G^2)t^2\) are nonpositive, so the witness does not
test either defect coefficient. It does not replace
\((g+G)^2\) by \(g^2+G^2\) in the defect bound of Lemma 4.3e, and it
does not establish that this defect replacement is false. The scalar
coefficient \(6\) and the window \(1/3\) are not recovered. No site
budgets are used. The factor \(e^{-t}\) in \(c(t)\) is not a finite sum
of characters \(e^{-i\omega t}\), so this one trajectory has no finite autonomous
Hermitian dilation. That is not a statement about a general mixed
generator. The witness is exact and symbolic. It is not a Python test.
The code path for Theorem 4.3 is unchanged.

**Proof.** The eigenvalues of \(S\) are \(1\) and \(i\), so
\(\|S\|_\infty=1\). Also \(S^\dagger S=I\) and \(\|Z\|_\infty=1\). Hence
\(\|H\|_\infty=1\) and \(\|K\|_\infty=1\).

Let \(P=|0\rangle\langle0|\) on the second factor. For every one-site
matrix \(M\),
\[
[H,M\otimes P]=[Z,M]\otimes P,
\]
\[
K(M\otimes P)K^\dagger=(SMS^\dagger)\otimes P,
\]
and \(K^\dagger K=I\), so
\[
\mathcal L(M\otimes P)=\mathcal L_1(M)\otimes P,
\]
where \(\mathcal L_1(M)=-i[Z,M]+SMS^\dagger-M\).

The diagonal entries of \(Z\) are \(1\) and \(-1\), so
\([Z,M]_{00}=[Z,M]_{11}=0\). Since \(S\) is diagonal,
\((SMS^\dagger)_{00}=M_{00}\) and \((SMS^\dagger)_{11}=M_{11}\). Thus
\(\mathcal L_1\) has zero diagonal. For the coherence
\(c=M_{01}\),
\[
(-i[Z,M])_{01}=-2ic,\qquad
(SMS^\dagger)_{01}=-ic,
\]
because \((S^\dagger)_{11}=-i\). The \(-M\) term contributes \(-c\), so
\[
\mathcal L_1(M)_{01}=-(2i+i+1)c=-(1+3i)c.
\]
Starting from \(A(0)=|+\rangle\langle+|\), whose coherence is \(1/2\)
and whose diagonal is \((1/2,1/2)\), the coherence solves
\(\dot c=-(1+3i)c\). Hence
\(c(t)=\tfrac12 e^{-(1+3i)t}\) and the diagonal of \(A(t)\) stays
\((1/2,1/2)\). The matrix \(A(t)\) is positive semidefinite because its
eigenvalues are \(1/2\pm|c(t)|\) and \(|c(t)|=e^{-t}/2\le 1/2\). It has
trace one.

The product curve \(\rho(t)=A(t)\otimes P\) is Hermitian, has trace one,
and is positive semidefinite. The intertwining identity gives
\(\rho'(t)=\mathcal L(\rho(t))\), and \(\rho(0)\) matches the initial
state. Lemma 4.3e records uniqueness for this linear equation, so this
curve is the mixed evolution. It is a product for every \(t\ge 0\), and
therefore \(D(t)=0\). Differentiating the product at \(t=0\) gives
\(f'(0)=0\), so \(\nu=0\).

Differentiate the coherence twice:
\[
\ddot c(0)=(1+3i)^2\cdot\tfrac12=\tfrac{1+6i-9}{2}=-4+3i.
\]
Thus
\[
\mathcal L_1^2(A(0))
=\begin{pmatrix}0&-4+3i\\-4-3i&0\end{pmatrix}.
\]
A Hermitian matrix \(\begin{pmatrix}0&z\\\bar z&0\end{pmatrix}\) has
eigenvalues \(\pm|z|\). Here \(|-4+3i|=\sqrt{16+9}=5\), so the trace
norm is \(10\). Trace norm is multiplicative and \(\|P\|_1=1\), hence
\(\|\rho''(0)\|_1=10\).

The separated value is \(4(g^2+G^2)=8\). The Lemma 4.3e value is
\(4(g+G)^2=16\). The inequality
\(\|\rho''(0)\|_1\le 4(g^2+G^2)\) is false, and \(10\le 16\).

The first derivative has coherence \(\dot c(0)=-(1+3i)/2\), so
\(\|\rho'(0)\|_1=|1+3i|=\sqrt{10}\). The budget \(2(g+G)=4\) is larger.

Finally, \(\langle00|\rho(t)|10\rangle=c(t)=\tfrac12 e^{(-1-3i)t}\).
If \(\rho(t)\) were the reduction of a fixed finite-dimensional autonomous Hermitian
evolution with a fixed initial total state, this entry would be a finite sum of characters
\(e^{-i\omega t}\), by the same spectral expansion used in Lemma 4.3c.
The functions \(e^{\lambda t}\) for distinct complex \(\lambda\) are
linearly independent on \([0,\infty)\), again as in that lemma. The
exponent \(-1-3i\) is not purely imaginary, so \(c(t)\) is not such a
sum. This one trajectory has no finite autonomous Hermitian dilation. \(\square\)

### 4.1 What this distance detects

For two parties this diagnostic is Hall's correlation distance, with the
same trace-norm normalization [Hall, 2013](https://arxiv.org/html/1307.2697v1).
Nonzero distance alone is compatible with separability. For two qubits,
\(D>1\) is nevertheless a sufficient entanglement criterion; it is not
necessary, and no corresponding multipartite criterion is asserted here.

The chosen marginal-preserving retraction is generally not a trace-norm
nearest-product projection, as also discussed by
[Aaronson et al., 2013](https://arxiv.org/abs/1307.3953).
For example, take \(\rho=\operatorname{diag}(1/2,0,0,1/2)\).
Then \(\Pi(\rho)=I_4/4\) and \(D(\rho)=1\).
But the product state
\(\eta=\operatorname{diag}(0.7,0.3)\otimes\operatorname{diag}(0.7,0.3)\)
has \(\|\rho-\eta\|_1=0.01+0.21+0.21+0.41=0.84\).
Thus \(D\) measures the residual of this specified retraction, rather than
the infimum over all product states.


\(D=0\) means the state is the product of its own marginals.
\(D>0\) means it is not fully factorized.
A separable mixture can have \(D>0\): for
\[
S=\tfrac12|00\rangle\langle00|+\tfrac12|11\rangle\langle11|,
\]
\(\Pi(S)=I_4/4\) and \(D(S)=1\), despite separability.
Neither \(D\), \(Q\), nor \(R_k\) alone certifies genuine multipartite
entanglement.

A zero initial speed is only a first-order statement.
For \(H=X\otimes I+Z\otimes X\) and \(\rho=|00\rangle\langle00|\),
the initial velocity is tangent, hence \(\nu=0\). But \(H^2=2I\), and
\[
|\psi(t)\rangle
=\cos(\sqrt2t)|00\rangle
-\frac{i\sin(\sqrt2t)}{\sqrt2}(|10\rangle+|01\rangle).
\]
Its two-by-two amplitude determinant is
\(\sin^2(\sqrt2t)/2\), nonzero at sufficiently small \(t>0\).
Thus factorization can fail at second order.

### Theorem 4.4 (Trace-norm polar witness)

For any matrix \(n\), let its thin singular-value decomposition on nonzero
singular directions be \(n=U_r\Sigma_rV_r^\dagger\). Then
\[
W=U_rV_r^\dagger,\qquad
\|W\|_\infty\le1,\qquad
\operatorname{Re}\operatorname{Tr}(W^\dagger n)=\|n\|_1.
\]
For \(n=0\), take \(W=0\).

**Proof.** \(W\) is a partial isometry, and its pairing with \(n\) is
\(\operatorname{Tr}\Sigma_r=\sum_i s_i\). Trace/operator norm duality
bounds the pairing of any operator-norm contraction with \(n\) by
\(\|n\|_1\). Hence \(W\) is optimal. \(\square\)

This witnesses the norm of a specified residual. It does not imply that
\(W\) annihilates the product tangent space, or that the oblique residual
is the nearest-point distance to that space.

### Counterexample 4.4a (Polar optimality without tangent annihilation)

Take
\[
\rho_A=\operatorname{diag}(3/4,1/4),\quad
\rho_B=\operatorname{diag}(1/3,2/3),\quad
n=\operatorname{diag}(1,-1,-1,1).
\]
Both marginals of \(n\) vanish, so \(Pn=0\).
Its polar witness is \(W=n\), with \(\|W\|_\infty=1\) and
\(\operatorname{Tr}(W^\dagger n)=4\).
But the tangent vector
\(Y=\operatorname{diag}(1,-1)\otimes\rho_B\) satisfies
\[
\operatorname{Tr}(W^\dagger Y)=-2/3.
\]
A tangent-annihilating dual would require an additional annihilator
constraint. The polar construction does not supply it.

### 4.2 Conditional Duhamel observable calculation

For a differentiable approximation \(m(t)\) with the same initial state as
the exact trajectory, define \(r(t)=-i[H,m(t)]-m'(t)\).
If exact propagation is unitary, variation of constants gives
\[
|\operatorname{Tr}(O^\dagger(\rho(t)-m(t)))|
 \le\|O\|_\infty\int_0^t\|r(s)\|_1\,ds.
\]
The software multiplies a **supplied** residual integral by \(\|O\|_\infty\);
it does not calculate or certify that integral from an initial speed.


### 4.3 Robust product defects and observed cochains (PO034-C8)

**Proposition 4.5.** Let $\rho,\sigma$ be density operators on the same finite tensor product of $k\ge1$ factors. Write $\Pi(\rho)=\bigotimes_{j=1}^k\rho_j$ and $D(\rho)=\|\rho-\Pi(\rho)\|_1$. Then
$$
\|\Pi(\rho)-\Pi(\sigma)\|_1\le k\|\rho-\sigma\|_1,
\qquad
|D(\rho)-D(\sigma)|\le(k+1)\|\rho-\sigma\|_1.
$$
**Proof.** Telescope the product difference by replacing one marginal at a time. Every unchanged density factor has trace norm one, so the tensor-product norm identity bounds the result by $\sum_j\|\rho_j-\sigma_j\|_1$. Contractivity of partial trace on Hermitian inputs bounds each summand by $\|\rho-\sigma\|_1$. The reverse triangle inequality applied to the two residuals proves the second bound. No optimality of the factor $k+1$ is claimed. $\square$

Suppose a validated density reference $\sigma$ obeys
$\|\rho-\sigma\|_1\le\epsilon$, and a computed estimate obeys
$|\widehat D-D(\sigma)|\le\eta_D$. Then
$$
\max\{0,\widehat D-(k+1)\epsilon-\eta_D\}
\le D(\rho)\le
\widehat D+(k+1)\epsilon+\eta_D.
$$
At $k=2$, $\widehat D=1/50$, $\epsilon=1/150$ and $\eta_D=0$, the guaranteed lower margin is zero. Reducing the state radius to $1/300$ raises that margin to $1/100$. A nonphysical floating-point matrix cannot serve as the density reference without a separately bounded repair to a density operator.

For a declared bounded linear observation $A$ with
$\|AX\|\le L\|X\|_1$, the same proof gives
$$
\|A(\rho-\Pi\rho)-A(\sigma-\Pi\sigma)\|
\le L(k+1)\epsilon.
$$
The observation codomain and norm must be fixed. If it is a finite normed cochain space and $M$ is the declared linear subspace of repairable cochains, the quotient-distance function
$q(c)=\inf_{m\in M}\|c-m\|$ is 1-Lipschitz: the triangle inequality gives $q(c)\le\|c-d\|+q(d)$ and the reversed bound. Consequently the same uncertainty radius controls the observed quotient mass. This does not identify the quantum residual with a coboundary; §5's observation map remains a required input. Nor does a positive product defect alone establish entanglement.

The preceding estimate complements the correction-jump budget derived in PO-000 §5.18. A replacement of the approximate state by distance at most $j_\ell$ consumes that amount in its trace-norm error ledger; the resulting product-defect uncertainty is at most $(k+1)j_\ell$, where $k$ still denotes the number of tensor factors. Exact admission of a rational Choi matrix and a numerical unitarity diagnostic have different meanings. Neither supplies a bound on an entire numerical trajectory without additional analysis.

The analytic inequalities are written proofs, not new Lean declarations. `code/residual_error_budget.py` and its tests evaluate the resulting scalar intervals with exact fractions. The valid and near-miss records in `docs/residual_error_budget/` check supplied bounds only. The trace-norm facts used in the proof are standard; see [Watrous, Chapters 1–2](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf).

## 5. From a residual to a cochain

Let \(K\) be a declared finite simplicial complex, with every face included
and each simplex oriented by increasing vertex order. For each
\(\sigma\in K_p\), declare a coefficient space and a linear observation
\[
\mathcal O_{\sigma,\rho_\sigma}:
\ker P_{\rho_\sigma}\longrightarrow V_\sigma.
\]
For scalar cochains, a concrete choice is a fixed Hermitian operator
\(B_\sigma\) and
\(\mathcal O_\sigma(Z)=\operatorname{Re}\operatorname{Tr}(B_\sigma^\dagger Z)\).
Assign
\(\omega(\sigma)=\mathcal O_\sigma(n_\sigma)\), with a sign change under
orientation reversal. The fixed observation, orientation, carrier, and
coefficient convention are all part of the data.

The residual norm is nonlinear and cannot silently replace this linear
observation map. Independently chosen coefficient spaces also require
restriction/transport maps before a sheaf coboundary can be formed.
The current implementation uses ordinary scalar cochains with constant
coefficients, not a general cellular sheaf.

For these scalar cochains,
\[
(d_p\omega)(v_0,\ldots,v_{p+1})
 =\sum_{i=0}^{p+1}(-1)^i
 \omega(v_0,\ldots,\widehat v_i,\ldots,v_{p+1}),\qquad
d_{p+1}d_p=0.
\]

### Theorem 5.2 (Finite scalar Hodge decomposition)

Equip the oriented simplex basis with the Euclidean inner product and set
\[
\Delta_p=d_{p-1}d_{p-1}^*+d_p^*d_p.
\]
Then
\[
C^p(K)=\operatorname{im}d_{p-1}
 \mathbin{\oplus^\perp}\operatorname{im}d_p^*
 \mathbin{\oplus^\perp}\ker\Delta_p.
\]
Each cochain has unique **components** in these three spaces; potentials
\(\alpha,\beta\) in
\(\omega=d_{p-1}\alpha+d_p^*\beta+\gamma\) need not be unique.

**Proof.** The two image spaces are orthogonal because
\(d_pd_{p-1}=0\). Also,
\[
\langle\gamma,\Delta_p\gamma\rangle
 =\|d_{p-1}^*\gamma\|^2+\|d_p\gamma\|^2.
\]
Thus the kernel is their common orthogonal complement, and the finite
orthogonal direct-sum decomposition follows. Harmonic vectors represent
cohomology classes for this declared complex and coefficient system. \(\square\)

For the hollow triangle with edge order
\((01),(02),(12)\), the cycle cochain is \((1,-1,1)\) and
\(\dim\ker\Delta_1=1\). Filling the triangle gives
\(\Delta_1=3I_3\), so this harmonic space disappears.
Neither result establishes topological entanglement or immunity to product
retraction. Those interpretations need a proved observation/dynamics bridge,
which is not supplied here.

## 6. Graded squares and a separate semigroup defect

### 6.1 A consistent graded-square convention

Declare linear maps of bidegrees \((1,0)\) and \((0,1)\):
\[
d_h^{p,q}:C^{p,q}\to C^{p+1,q},\qquad
d_v^{p,q}:C^{p,q}\to C^{p,q+1}.
\]
Define the square defect by
\[
C^{p,q}=
d_h^{p,q+1}d_v^{p,q}
-d_v^{p+1,q}d_h^{p,q}.
\]
For totalization \(D|_{C^{p,q}}=d_h+(-1)^p d_v\), direct expansion gives
\[
D^2|_{C^{p,q}}
=d_h^2+d_v^2+(-1)^p C^{p,q}.
\]
If \(d_h^2=d_v^2=0\), then \(D^2=(-1)^p C\).
Commuting horizontal and vertical maps yield a double complex and \(D^2=0\).
A nonzero square defect violates that double-complex condition.

The demonstration class alternates identity and zero vertical maps, so
vertical nilpotence really holds; its square defect is zero.
A separate noncommuting square tests the sign with
\(d_h=(1,-1)\), \(d_v^{0,0}=I_2\), and \(d_v^{1,0}=2I_1\), giving
\(C=-(1,-1)\).
These finite matrix constructions have no supplied Lie algebra, non-Abelian
connection, or physical memory law.

### Proposition 6.2 (State-local semigroup defect coefficient)

Independently of a cochain complex, let \(\Pi\) be a \(C^2\) retraction on a
finite ambient vector space, let \(A\) be linear, and let \(m\) be a fixed
point of \(\Pi\). Define
\[
P=D\Pi_m,\quad a=Am,\quad v=Pa,\quad n=a-v,\quad
F_t=\Pi\circ e^{tA}|_{\operatorname{im}\Pi}.
\]
The mixed coefficient of
\(F_{s+t}(m)-F_s(F_t(m))\) at \(s=t=0\) is
\[
\mathcal K_{\Pi,A}(m)=PAn+D^2\Pi_m(a,n).
\]

**Proof.** The mixed derivative of \(F_{s+t}(m)\) is
\(PA^2m+D^2\Pi_m(a,a)\). For \(F_s(F_t(m))\), it is
\(PAv+D^2\Pi_m(v,a)\). Subtract and use symmetry and bilinearity of
the Hessian. \(\square\)

The coefficient is tangent for a genuine retraction.
Differentiating \(\Pi\circ\Pi=\Pi\) twice on \((a,n)\) gives
\[
D^2\Pi_m(Pa,Pn)+P D^2\Pi_m(a,n)=D^2\Pi_m(a,n).
\]
Since \(Pn=0\), the Hessian term is fixed by \(P\), as is \(PAn\).
For the product-of-marginals map on trace-zero directions, every marginal
of \(n\) is zero, so \(D^2\Pi_m(a,n)=0\).

The numerical helper assembles the coefficient from supplied \(P,A,n\) and
a supplied Hessian vector, checks the projector/normal conditions, and
reports whether the result is tangent. It does not verify that an arbitrary
input vector is a genuine Hessian. No equation identifies
\(\mathcal K_{\Pi,A}\) with the graded-square defect \(C\).

## 7. A local protocol scaffold with declared evidence

The names Prime -1, 000, 001, and 002 are used here as a local organizing
analogy for primitive difference, declaration, loss accounting, and a stop
policy. These helpers do not implement or formally establish an external
Prime algorithm.

### 7.1 Carrier declaration and adapter loss

A carrier records a simplex, its simplicial degree \(p=|\sigma|-1\), a
residual norm, a budget, and identifiers for boundary, observation, and
witness evidence. “Declaration valid” means that required metadata is
present; the identifiers do not replay the maps or their proofs.
\(Q\) is a complementary projector, not an automatically supplied quotient
or boundary operator.

To compare face defects with a cell defect, first declare lifts \(E_f\)
into a common operator space:
\[
L_{\rm adapter}=
\left\|Z_\sigma-\sum_f E_fZ_f\right\|_1.
\]
The code accepts the already lifted matrices and checks their shapes.
Subtracting matrices from different Hilbert spaces is undefined.
The scalar difference
\(\bigl|\|Z_\sigma\|_1-\|\sum_fE_fZ_f\|_1\bigr|\) is only a lower bound.
For a single lifted defect \(-Z_\sigma\), that difference is zero while
the actual loss is \(2\|Z_\sigma\|_1\).

### 7.2 Stop rules are policies

The helper can stop for zero initial speed, a degree cap, small declared
adapter loss, depleted budget, repeated supplied full-state fingerprint,
or absent witness evidence. A complete declaration is also required.
These decisions do not establish exact future dynamics or certify ascent.
Equal scalar residual norms cannot establish a repeated carrier state.
Passing the policy permits the next check; it grants no authority.

### 7.3 Seven-step trace schema

This paper's local sequence is
\[
[E,R,C,\Lambda,D,M,T],
\]
which contains **seven** labels. It is not claimed to be an eight-letter
DDC alphabet. The labels request state declaration, boundary declaration,
retraction, Laplacian evaluation, evolution, gluing checks, and a receipt.
The scaffold does not perform those numerical operations and always sets
\(\texttt{receipt\_verified}=\texttt{False}\).
It supplies no invented decay factors, harmonic estimates, or “glued” status.

## 8. Worked examples and evidence boundaries

### 8.1 Three-qubit GHZ-family evolution on a degree-2 simplex

Let \(\rho=|000\rangle\langle000|\),
\(H=gX_1X_2X_3\), and \(g>0\). Then
\[
L=-ig(|111\rangle\langle000|-|000\rangle\langle111|),\quad
PL=0,\quad QL=R_3L=L,\quad \nu=2g.
\]
The exact pure state is
\[
|\psi(t)\rangle=\cos(gt)|000\rangle-i\sin(gt)|111\rangle.
\]
Theorem 4.3 gives
\[
D(t)\ge2gt-54g^2t^2
\quad\text{and}\quad
D(t)\ge gt\quad(0\le t\le1/(54g)).
\]
This Hamiltonian is one full-support term, so every site budget equals
\(g\). Lemma 4.3a then reproduces the leading coefficient \(20g^2\), not
the weaker \(54g^2\) displayed above.
The notebook constructs this analytic state, computes its trace norm
numerically, and compares it with the bound at declared times.
It also computes \(Q\) and \(R_3\) on the two-site counterexample.

The companion figure plots this finite example and the lower bound.
It is not empirical convergence data.

![Three-qubit analytic-state defect and the proved lower bound for g=1.](public_export/fig1_overview.png)

### 8.2 Evidence inventory

| Result | Evidence in this package | Limit |
|---|---|---|
| Projector algebra | Theorem 4.1; abstract Lean declarations; numerical tests | Lean assumes trace/embedding identities as structure fields |
| One-site isolation | Theorem 4.2; abstract one-site Lean declarations | No formal proof of all proper-support isolation |
| Highest-order isolation | Proposition 4.2b; numerical regressions | Separate projector, not a formal density-matrix instantiation |
| Short-time bound | Theorem 4.3; analytic-state comparisons | Entire-Hamiltonian norm hypothesis; code uses the weaker coefficient; not mechanized |
| Site-budget refinement | Lemma 4.3a; exact symbolic witness | Global norm remains in the coefficient; closed system; not mechanized |
| Reduced-subsystem bound | Lemma 4.3b; exact symbolic witness | Dilation norm remains; not a general Lindblad theorem; not mechanized |
| Jump trajectory without a finite dilation | Lemma 4.3c; exact scalar witness | One generator only; scalar coefficient 6; not mechanized |
| Finite jump family | Lemma 4.3d; comparison with Lemma 4.3c | Coefficient \(2(1+k^2)G^2\); no Hamiltonian; no site budgets; 10 rather than 6 on Lemma 4.3c; not mechanized |
| Hamiltonian beside jumps | Lemma 4.3e; commuting witness | Coefficient \(2(1+k^2)(g+G)^2\); 40 rather than 6 on the witness; cross term kept; no site budgets; not mechanized |
| Acceleration cross term | Lemma 4.3f; exact product witness | \(\|\rho''(0)\|_1=10>8=4(g^2+G^2)\); defect coefficient unchanged; \(\nu=0\); not mechanized |
| Polar witness | Theorem 4.4; numerical SVD | No automatic tangent-annihilator property |
| Hodge decomposition | Theorem 5.2; scalar incidence matrices | No sheaf or quantum-entanglement bridge |
| Square / semigroup defects | Separate derivations and regression examples | No automatic identification between the two |
| Protocol scaffold | Metadata and policy checks | No executed DDC simulation or authority |

The Lean package is pinned to Lean 4.34.1. Its seven named declarations
establish consequences of the supplied abstract trace/embedding laws.
The axiom report's “no axioms” output means no global logical axioms appear
in those declarations; it does **not** remove their explicit structure
hypotheses. It is a stored report, not a fresh build receipt for this review.
The concrete density-matrix instantiation remains unmechanized.

The Python core uses NumPy floating-point linear algebra. It is not an
exact rational certifier, and there is no Rust implementation in this deposit.

The review receipt records executed tests, notebook execution method,
rendering checks, source identities, and any unavailable release gates.
A direct Python notebook-cell replay is distinct from a native Jupyter
kernel replay. Checksums establish byte identity, not theorem correctness
or publication status.

### 8.3 Study route and remaining obligations

Lemma 4.3a is the closed-system site-budget refinement. Lemma 4.3b is
its finite-dilation extension to a reduced subsystem, including the
decoupled case in which the environment Hamiltonian drops out of the
reduced trajectory. Neither lemma removes the global factor \(g\).
Lemma 4.3c is one jump trajectory with no finite autonomous Hermitian dilation.
Its coefficient \(6\) is scalar. Lemma 4.3d gives the coefficient
\(2(1+k^2)G^2\) for a finite family of jumps and no Hamiltonian, where
\(G\) bounds the sum of the squared operator norms of the jumps. On the
Lemma 4.3c data this coefficient equals \(10\) and the half-speed window
is \(1/5\), against \(6\) and \(1/3\). The first-derivative budget \(2G\)
is achieved on that example; the quadratic coefficient is not sharp there.
Neither lemma replaces \(g\) by \(\max_j g_j\). Jump supports do not enter
Lemma 4.3d. Lemma 4.3d does not assert that a general jump trajectory
lacks a finite autonomous Hermitian dilation.
Lemma 4.3e places a Hamiltonian of operator norm at most \(g\) beside
that jump family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\), from
the triangle bound \(\|\mathcal L(X)\|_1\le 2(g+G)\|X\|_1\). The cross
term inside \((g+G)^2\) is not removed. On the commuting witness with
\(g=G=1\) and \(k=2\), the coefficient is \(40\) and the half-speed
window is \(1/20\), against the scalar coefficient \(6\) and the window
\(1/3\). The first-derivative budget \(2(g+G)\) is not achieved there.
Site budgets still do not enter, and the scalar coefficient \(6\) is not
claimed for the family.
Lemma 4.3f is the acceleration witness for that cross term. With
\(g=G=1\), \(\|\rho''(0)\|_1=10\), strictly larger than
\(4(g^2+G^2)=8\) and strictly smaller than \(4(g+G)^2=16\). The orbit
is a product, so \(\nu=0\) and \(D(t)=0\). Substituting \(g^2+G^2\) into
the acceleration estimate is false. Whether the defect coefficient
\(2(1+k^2)(g+G)^2\) can be replaced by \(2(1+k^2)(g^2+G^2)\) through
some other argument is not settled.
Remaining obligations are a concrete Lean matrix model, fresh pinned Lean
replay, native notebook-kernel replay, removal of the global factor from
the quadratic coefficient, a mixed defect coefficient strictly smaller
than \(2(1+k^2)(g+G)^2\) by an argument other than the acceleration
substitution ruled out in Lemma 4.3f, a site-budget form of the jump
bound, a supplied sheaf coefficient system, and any proved observation
map linking quantum residual dynamics to cochain invariants.
These are stated as unfinished work.

## 9. References and related repository material

1. Lim, L.-H. *Hodge Laplacians on graphs*. arXiv:1507.05379 (2015; revised 2019).
   [Primary manuscript](https://arxiv.org/abs/1507.05379).
   Background for the finite Hodge viewpoint; it does not establish a
   quantum-entanglement interpretation here.
2. Haegeman, J., Lubich, C., Oseledets, I., Vandereycken, B., and Verstraete, F.
   *Unifying time evolution and optimization with matrix product states*.
   Physical Review B 94, 165116 (2016).
   [DOI](https://doi.org/10.1103/PhysRevB.94.165116);
   [author preprint](https://arxiv.org/abs/1408.5056).
   Context for variational tangent-space evolution, not a proof of this
   product-density bound.
3. Hall, M. J. W. *Correlation Distance and Bounds for Mutual Information* (2013).
   [Primary manuscript](https://arxiv.org/html/1307.2697v1).
   Defines the same two-party correlation distance and gives the two-qubit
   sufficient entanglement criterion at distance greater than one.
4. Aaronson, B., Lo Franco, R., Compagno, G., and Adesso, G.
   *Hierarchy and dynamics of trace distance correlations*.
   New Journal of Physics 15, 093022 (2013).
   [Primary manuscript](https://arxiv.org/abs/1307.3953).
   Distinguishes the closest product state from the product of marginals.
5. Carroll, J. H. *Projection Obstruction repository series*.
   [Repository collection](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/main/atlas/projection_obstruction).
   Related working papers motivate residual/cochain separation and
   projection-memory diagnostics. Their versions and deposition identities
   are not inferred from this package.


## Supplemental formalization: uncertainty and correction (23 October 2026)

The standalone supplemental build `python tools/replay_projection_bounds.py --mathlib PATH_TO_PREPARED_MATHLIB`
compiles `lean4/ProjectionBounds.lean` with Lean 4.35.0 and replays every named
theorem in `lean4/ProjectionCensus.lean`. The 20-theorem result and exact source
hashes are recorded in `lean4/projection_axiom_census.json`; the text axiom
output is `lean4/projection_axiom_report.txt`. This supplements the existing
census without replacing its historical scope. Dependencies are external and pinned in `lean4/projection_dependencies.json`.
Prepare the compiler and Mathlib cache as described in
`docs/projection_formalization.md`; the replay itself does not download dependencies. Only `propext`, `Quot.sound` and `Classical.choice` are allowed.

| Bound | Lean result | Explicit premise retained |
|---|---|---|
| Robust rate and onset | `lowerRate_le`, `uncertain_onset`, `half_slope_window` | A two-sided rate enclosure and the actual Taylor lower estimate on its horizon |
| Correction deadline | `correction_window_iff`, `zero_rate_window`, `safe_horizon`, `exhausted_budget` | Positive rate for division; a separate zero-rate branch; independently valid budgets and horizon |
| Actual corrected update | `corrected_step`, `accumulated_budget` | A nonexpansive evolution, residual enclosure and correction displacement bound |
| Finite transported jumps | `transported_jump_bound` | The variation-of-constants identity, an integral bound, and contractive transports |
| Product and observed residual uncertainty | `factor_replacement_bound`, `product_residual_uncertainty`, `product_defect_uncertainty`, `observed_residual_bound`, `observed_defect_interval` | A factor-replacement path with each step bounded by the state distance; a declared Lipschitz observation |

The scalar results are over the real numbers. The jump and residual theorems
are over arbitrary normed additive groups, so they apply to a trace-norm
carrier once its physical obligations are proved. In particular, the constant
$k+1$ is derived by telescoping $k$ factor replacements and adding the original
state discrepancy. The finite sum of jump norms is derived from the supplied
transported-jump identity. Lean does not construct the continuous propagator,
prove the density-matrix tensor/partial-trace estimates, or certify numerical
integration in this supplement. Those statements remain written analytic
premises. The new bounds do not turn a supplied error radius into an observed
or statistically justified radius.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics.tex`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics.tex`
- sha256: `9a5593c36f3eb17d6d5e2e93dfbafe4f61b9939ff23b8f25f031ccac367a0724`
- words: 9144

```tex
% Options for packages loaded elsewhere
\PassOptionsToPackage{unicode}{hyperref}
\PassOptionsToPackage{hyphens}{url}
\PassOptionsToPackage{dvipsnames,svgnames,x11names}{xcolor}
\documentclass[
  11pt,
]{article}
\usepackage{xcolor}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb}
\setcounter{secnumdepth}{-\maxdimen} % remove section numbering
\usepackage{iftex}
\ifPDFTeX
  \usepackage[T1]{fontenc}
  \usepackage[utf8]{inputenc}
  \usepackage{textcomp} % provide euro and other symbols
\else % if luatex or xetex
  \usepackage{unicode-math} % this also loads fontspec
  \defaultfontfeatures{Scale=MatchLowercase}
  \defaultfontfeatures[\rmfamily]{Ligatures=TeX,Scale=1}
\fi
\usepackage{lmodern}
\ifPDFTeX\else
  % xetex/luatex font selection
\fi
% Use upquote if available, for straight quotes in verbatim environments
\IfFileExists{upquote.sty}{\usepackage{upquote}}{}
\IfFileExists{microtype.sty}{% use microtype if available
  \usepackage[]{microtype}
  \UseMicrotypeSet[protrusion]{basicmath} % disable protrusion for tt fonts
}{}
\makeatletter
\@ifundefined{KOMAClassName}{% if non-KOMA class
  \IfFileExists{parskip.sty}{%
    \usepackage{parskip}
  }{% else
    \setlength{\parindent}{0pt}
    \setlength{\parskip}{6pt plus 2pt minus 1pt}}
}{% if KOMA class
  \KOMAoptions{parskip=half}}
\makeatother
\usepackage{longtable,booktabs,array}
\usepackage{calc} % for calculating minipage widths
% Correct order of tables after \paragraph or \subparagraph
\usepackage{etoolbox}
\makeatletter
\patchcmd\longtable{\par}{\if@noskipsec\mbox{}\fi\par}{}{}
\makeatother
% Allow footnotes in longtable head/foot
\IfFileExists{footnotehyper.sty}{\usepackage{footnotehyper}}{\usepackage{footnote}}
\makesavenoteenv{longtable}
\usepackage{graphicx}
\makeatletter
\newsavebox\pandoc@box
\newcommand*\pandocbounded[1]{% scales image to fit in text height/width
  \sbox\pandoc@box{#1}%
  \Gscale@div\@tempa{\textheight}{\dimexpr\ht\pandoc@box+\dp\pandoc@box\relax}%
  \Gscale@div\@tempb{\linewidth}{\wd\pandoc@box}%
  \ifdim\@tempb\p@<\@tempa\p@\let\@tempa\@tempb\fi% select the smaller of both
  \ifdim\@tempa\p@<\p@\scalebox{\@tempa}{\usebox\pandoc@box}%
  \else\usebox{\pandoc@box}%
  \fi%
}
% Set default figure placement to htbp
\def\fps@figure{htbp}
\makeatother
\setlength{\emergencystretch}{3em} % prevent overfull lines
\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
% House preamble for higher_cell_cochain_projection_and_retraction_dynamics
%
% Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02.
%
% xelatex, not pdflatex: the manuscript uses unicode characters that pdflatex
% cannot set without per-character declarations.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{lmroman10-regular.otf}[BoldFont=lmroman10-bold.otf,ItalicFont=lmroman10-italic.otf,BoldItalicFont=lmroman10-bolditalic.otf]
\setmonofont{lmmono10-regular.otf}[Scale=0.85]
\setmathfont{latinmodern-math.otf}
% Use the available backslash glyph for set difference on older TeX bundles.
\AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy

\usepackage{seqsplit}
\usepackage{bookmark}
\IfFileExists{xurl.sty}{\usepackage{xurl}}{} % add URL line breaks if available
\urlstyle{same}
\hypersetup{
  pdftitle={Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics},
  pdfauthor={Jeremy H. Carroll},
  colorlinks=true,
  linkcolor={RoyalBlue},
  filecolor={Maroon},
  citecolor={Blue},
  urlcolor={Blue},
  pdfcreator={LaTeX via pandoc}}

\title{Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics}
\author{Jeremy H. Carroll}
\date{Technical preprint v0.3, 2026-10-23}

\begin{document}
\maketitle

\textbf{Series:} 002\_PROJECTION\_OBSTRUCTION (PO-034)\\
\textbf{Version:} v0.3 (0.3.0), technical preprint candidate\\
\textbf{Status:} Unpublished technical preprint; first publication review candidate; deposition not verified\\
\textbf{License:} CC-BY-4.0 for the manuscript; PolyForm Noncommercial 1.0.0 for code and Lean sources\\
\textbf{Authority effect:} None

\subsection{Abstract}\label{abstract}

Product-of-marginals retraction gives a finite diagnostic for departure from a fully factorized quantum-state model. At a product reference state, its derivative is an idempotent oblique projector that preserves every single-site marginal. We distinguish its complementary residual from a different projector onto the highest-order tensor component. Single-site Hamiltonian terms are tangent, whereas a two-site interaction can generate a nonzero product-state residual inside a three-site cell. A worked counterexample corrects the stronger isolation claim in the earlier candidate.

For a finite, closed system with product initial data and a bound on the operator norm of the entire Hamiltonian, we derive a quadratic lower bound on distance to the product of marginals. Lemma 4.3a refines that coefficient by the site budgets of a declared interaction decomposition. Lemma 4.3b carries the same coefficient to the reduced state on a declared subsystem of a finite dilation. The global norm remains in the coefficient. Lemma 4.3c treats one jump generator with no finite autonomous Hermitian dilation. Lemma 4.3d gives a coarser quadratic coefficient for a finite family of jumps and no Hamiltonian; on the Lemma 4.3c data the coefficient is \(10\), not \(6\). Lemma 4.3e puts a bounded Hamiltonian beside that family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\). On a commuting witness with \(g=G=1\) and \(k=2\) it equals \(40\), not \(6\). Lemma 4.3f shows that the state-acceleration bound used for that square cannot replace \((g+G)^2\) by \(g^2+G^2\): a product witness has \(\|\rho''(0)\|_1=10>8\), while \(D(t)=0\). This distance measures total failure of factorization, including classical correlations; nonzero distance alone does not establish entanglement or genuine multipartite entanglement. For two qubits, however, distance greater than one is sufficient for entanglement (Hall, 2013). We then give the explicit observation needed to turn residuals into simplicial cochains, review finite scalar Hodge decomposition, fix a graded-square sign convention, and derive a separate state-local semigroup defect coefficient. No identity between these two defects is assumed. The package supplies numerical examples and conditional abstract Lean proofs of projector identities. Evidence scope and unfinished formal replay obligations are stated explicitly.

\subsection{1. Scope, notation, and contribution}\label{scope-notation-and-contribution}

All Hilbert spaces, matrices, simplicial complexes, and examples in this paper are finite. The contribution is a consistent account of which projection diagnostic answers which question, with proofs, counterexamples, and a reproducible computational package. The basic projector and Hodge identities are standard finite algebra; this paper does not claim a new complete theory of topology or non-Abelian geometry.

Two indices must remain separate:

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Symbol
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Meaning
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Three-site example
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
\(k\) & Number of quantum subsystems in a support \(\sigma\) & \(k=3\) \\
\(p\) & Simplicial dimension and cochain degree & \(p=k-1=2\) \\
\(q\) & An independently declared memory grade & Not a subsystem count \\
\(Q\) & Complement of the fully factorized tangent projector & Retains two-site and three-site components \\
\(R_k\) & Highest-order reference-dependent component projector & Removes proper-support components \\
\end{longtable}

An abstract \(p\)-simplex has \(p+1\) vertices. A hyperedge of cardinality \(k\) does not by itself supply a simplicial boundary: one must declare a complex containing its faces.

Here a \textbf{finite autonomous Hermitian dilation} means one fixed
finite-dimensional total carrier, one fixed time-independent Hermitian
Hamiltonian, and one fixed initial total state whose reduction reproduces
the entire specified trajectory for every \(t\ge0\). The no-go statements
in Lemmas 4.3c and 4.3f use this meaning. They do not address time-by-time
dilations or unrestricted time-dependent Hamiltonians.

The paper assigns no operational authorization or institutional standing. A mathematical witness, an integrity check, and a policy decision have different meanings.

\subsection{2. Product retraction and its derivative}\label{product-retraction-and-its-derivative}

Let \(\sigma=\{1,\ldots,k\}\), with \(k\ge2\), and let
\[
\mathcal H_\sigma=\bigotimes_{j=1}^k\mathcal H_j,\qquad
\dim\mathcal H_j=d_j<\infty.
\]
Write \(\tau_j Z=\operatorname{Tr}_{\sigma\setminus\{j\}}Z\).
Density matrices are positive semidefinite Hermitian matrices of trace one.
The ambient affine space is the trace-one Hermitian space; its translation space
\(\mathcal B_0\) consists of traceless Hermitian matrices.

For a density matrix \(S\), define
\[
\Pi(S)=\bigotimes_{j=1}^k\tau_j S.
\]
This map preserves the single-site marginals and fixes every product density.
At a reference
\(\rho=\bigotimes_j\rho_j\), with \(\operatorname{Tr}\rho_j=1\), write
\[
\iota_j z_j=
\rho_1\otimes\cdots\otimes\rho_{j-1}\otimes z_j
\otimes\rho_{j+1}\otimes\cdots\otimes\rho_k.
\]
For \(Z\in\mathcal B_0\), differentiation on the trace-one affine space gives
\[
PZ=D\Pi_\rho Z=\sum_{j=1}^k\iota_j(\tau_j Z),\qquad Q=I-P.
\]

\subsubsection{2.1 Boundary states and the full-space extension}\label{boundary-states-and-the-full-space-extension}

For full-rank factors, the product densities form a smooth manifold locally.
At pure or rank-deficient factors, positivity introduces a boundary.
At any product reference, \(\operatorname{im}P\) is the tangent space of the smooth algebraic product manifold formed from normalized Hermitian factors; \(\mathcal B_0\) is the ambient variation space. It is not the set of all feasible two-sided density-matrix velocities at a boundary point.

The software accepts arbitrary matrix perturbations through a separately
declared homogeneous extension, defined near \(\operatorname{Tr}S=1\):
\[
\widehat\Pi(S)=(\operatorname{Tr}S)^{1-k}
              \bigotimes_j\tau_j S.
\]
Its derivative is
\[
\widehat PZ=\sum_j\iota_j(\tau_j Z)
            -(k-1)\operatorname{Tr}(Z)\rho.
\]
It restricts to \(P\) on trace-zero directions. Its full-space image contains
the radial direction \(\rho\) as well as the algebraic tangent space.
The correction term is not the unrestricted derivative of the unnormalized
map \(S\mapsto\bigotimes_j\tau_j S\). The code applies it linearly, without a
trace-dependent numerical threshold.

\subsection{3. Projector identities and the locality correction}\label{projector-identities-and-the-locality-correction}

\subsubsection{Theorem 4.1 (Idempotence, marginals, and kernel)}\label{theorem-4.1-idempotence-marginals-and-kernel}

On \(\mathcal B_0\),
\[
P^2=P,\qquad \tau_j(PZ)=\tau_j Z,
\]
and
\[
\operatorname{im}P
 =\left\{\sum_j\iota_j z_j:\ z_j=z_j^\dagger,\
                 \operatorname{Tr}z_j=0\right\},
\qquad
\ker P=\{Z:\tau_j Z=0\ \text{for every }j\}.
\]
The image is the algebraic product tangent space described in Section 2.1.

\textbf{Proof.} For trace-zero \(z_j\), normalization of the other factors gives
\[
\tau_l(\iota_j z_j)=
\begin{cases}
z_j,&l=j,\\
0,&l\ne j.
\end{cases}
\]
Since \(\operatorname{Tr}\tau_j Z=\operatorname{Tr}Z=0\), this identity
immediately gives marginal preservation. Applying it twice gives \(P^2Z=PZ\).
Each \(PZ\) lies in the displayed sum, and \(P\) fixes every vector in that sum.
Finally, \(PZ=0\) implies \(\tau_j Z=\tau_j(PZ)=0\); the converse follows
from the definition. \(\square\)

Consequently, \(Q^2=Q\), \(PQ=QP=0\), and every single-site marginal of \(QZ\)
vanishes. The term ``normal'' refers to the chosen complementary subspace;
an oblique \(P\) need not define an orthogonal projection.

\subsubsection{Theorem 4.2 (One-site tangent isolation)}\label{theorem-4.2-one-site-tangent-isolation}

For a Hermitian operator \(h_j\) acting only on site \(j\),
\[
Q\bigl(-i[h_j\otimes I_{\sigma\setminus\{j\}},\rho]\bigr)=0.
\]

\textbf{Proof.} The commutator is
\(\iota_j(-i[h_j,\rho_j])\), whose local factor has trace zero.
Theorem 4.1 fixes this elementary tangent vector. Linearity also annihilates
any sum of one-site commutators. \(\square\)

This theorem does not extend to every interaction with support smaller
than \(k\). For \(X\subsetneq\sigma\),
\[
-i[h_X\otimes I,\rho]
 =-i[h_X,\rho_X]\otimes\rho_{\sigma\setminus X},
\]
but \(-i[h_X,\rho_X]\) need not be a sum of one-site variations.

\subsubsection{Counterexample 4.2a (Two-site residual inside a triangle)}\label{counterexample-4.2a-two-site-residual-inside-a-triangle}

Let \(k=3\), \(\rho=|000\rangle\langle000|\), and
\(H=X_1X_2\otimes I_3\), where \(X\) is Pauli \(X\).
Then
\[
L=-i[H,\rho]
 =-i\bigl(|110\rangle\langle000|-|000\rangle\langle110|\bigr).
\]
Every single-site marginal of \(L\) is zero. Thus
\[
PL=0,\qquad QL=L,\qquad \|QL\|_1=2.
\]
The support has size two, strictly smaller than three. The spectator-site
marginal is zero, but that fact does not establish \(QL=0\).
At later times the state is a correlated two-qubit state tensored with
\(|0\rangle\langle0|\); it has no genuine three-party entanglement.

Full support is also insufficient for a nonzero residual: any Hamiltonian
commuting with the reference state has \(L=0\).

\subsubsection{Proposition 4.2b (A distinct highest-order projector)}\label{proposition-4.2b-a-distinct-highest-order-projector}

Let \(E_j Z\) replace subsystem \(j\) by \(\rho_j\), retaining the reduced
operator on all other subsystems, with tensor factors restored to their
declared order:
\[
E_j Z=\rho_j\otimes_j\operatorname{Tr}_j Z,\qquad
R_k=\prod_{j=1}^k(I-E_j).
\]
Here \(\otimes_j\) means insertion at site \(j\).
The \(E_j\) are commuting idempotents: \(E_j^2=E_j\) and
\(E_iE_j=E_jE_i\). Therefore \(R_k^2=R_k\).
If \(Z=Z_X\otimes\rho_{\sigma\setminus X}\) for a proper subset \(X\),
choose \(j\notin X\). Then \(E_jZ=Z\), so \(R_kZ=0\).
This establishes proper-support annihilation for \textbf{\(R_k\)}.

The highest-order projector selects the tensor component with a traceless
local factor at every site. It is reference-dependent and is not a connected
information measure; its nonzero value alone is not an entanglement witness. For \(k=2\), it agrees with
\(Q\) on trace-zero perturbations. For \(k>2\), \(Q\) also retains intermediate
orders. In Counterexample 4.2a, \(R_3L=0\) while \(QL=L\).

\subsection{4. Short-time distance and dual witnesses}\label{short-time-distance-and-dual-witnesses}

\subsubsection{Theorem 4.3 (A finite-Hamiltonian lower bound)}\label{theorem-4.3-a-finite-hamiltonian-lower-bound}

Let \(H=H^\dagger\) act on the closed finite system \(\mathcal H_\sigma\).
Assume \(\|H\|_\infty\le g\), \(g>0\), and product initial data \(\rho(0)=\rho\).
Set
\[
\rho(t)=e^{-itH}\rho e^{itH},\quad
D(t)=\|\rho(t)-\Pi(\rho(t))\|_1,\quad
\nu=\|Q(-i[H,\rho])\|_1.
\]
For every \(t\ge0\),
\[
D(t)\ge\nu t-2(1+k^2)g^2t^2
       \ge\nu t-6k^2g^2t^2.
\]
If \(\nu>0\) and \(0\le t\le t_*=\nu/(12k^2g^2)\), then
\(D(t)\ge\nu t/2\), strictly positive for \(t>0\).

\textbf{Proof.} Unitary invariance of the trace norm and the commutator estimate
\(\|[H,Z]\|_1\le2\|H\|_\infty\|Z\|_1\) imply uniformly in time
\[
\|\rho'(t)\|_1\le2g,\qquad
\|\rho''(t)\|_1\le4g^2.
\]
Partial trace is trace-norm contractive on Hermitian inputs, so each
single-site marginal obeys the same two bounds. Every marginal density has
trace norm one. Differentiating
\(F(t)=\bigotimes_j\rho_j(t)\), and using trace-norm multiplicativity on
tensor products, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le \sum_j\|\rho_j''(t)\|_1
 +\sum_{i\ne j}\|\rho_i'(t)\|_1\|\rho_j'(t)\|_1\\
&\le4kg^2+4k(k-1)g^2=4k^2g^2.
\end{aligned}
\]
For \(f(t)=\rho(t)-F(t)\), we have \(f(0)=0\), \(f'(0)=n=QL\), and
\(\|f''(t)\|_1\le4(1+k^2)g^2\). The integral remainder gives
\[
f(t)=tn+\int_0^t(t-s)f''(s)\,ds,\qquad
\|f(t)-tn\|_1\le2(1+k^2)g^2t^2.
\]
The reverse triangle inequality establishes the first bound; the second is
weaker for \(k\ge2\). The stated window makes the weaker quadratic term
at most \(\nu t/2\). \(\square\)

Here \(g\) bounds the \textbf{whole Hamiltonian}, not
\(\max_j\sum_{X\ni j}\|h_X\|_\infty\).
An interaction decomposition supplies a valid, possibly loose choice
\(g=\sum_X\|h_X\|_\infty\). Lemma 4.3a is the closed-system refinement
that uses the site budgets of a declared decomposition. The global norm
remains in the coefficient. Lemma 4.3b extends that coefficient to the
reduced state of a declared subsystem inside a finite dilation. Lemma 4.3c
is one jump trajectory with no finite autonomous Hermitian dilation. Lemma 4.3d
gives a quadratic coefficient for a finite family of jumps and no
Hamiltonian. On the Lemma 4.3c data that coefficient is \(10\), not the
scalar coefficient \(6\). Lemma 4.3e puts a bounded Hamiltonian beside
that family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\). It is
not the scalar coefficient \(6\). Lemma 4.3f shows that the
acceleration estimate producing the square cannot replace
\((g+G)^2\) by \(g^2+G^2\). The defect coefficient is unchanged.

\subsubsection{Lemma 4.3a (Site-budget refinement on a closed system)}\label{lemma-4.3a-site-budget-refinement-on-a-closed-system}

Let
\[
H=\sum_{\alpha=1}^{N}h_\alpha
\]
on the closed finite system \(\mathcal H_\sigma\), where each
\(h_\alpha=h_\alpha^\dagger\) is supported on a declared subset
\(X_\alpha\subseteq\sigma\) and is extended by the identity on the
complement. Let \(g\ge\|H\|_\infty\) and
\[
g_j=\sum_{\alpha:\,j\in X_\alpha}\|h_\alpha\|_\infty.
\]
Keep the product initial state, \(D\), \(\nu\), and
\(f(t)=\rho(t)-\bigotimes_j\rho_j(t)\) of Theorem 4.3. Set
\[
\Gamma
=g^2+g\sum_{j=1}^k g_j+\sum_{i\ne j}g_ig_j.
\]
Then, for every \(t\ge0\),
\[
D(t)\ge\nu t-2\Gamma t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4\Gamma)\), then \(D(t)\ge\nu t/2\).

On the one-term decomposition \(h_1=H\), with declared support \(X_1=\sigma\) and \(g=\|H\|_\infty\), one has
\(g_j=g\) and \(\Gamma=(1+k^2)g^2\), so the quadratic coefficient equals
the leading coefficient of Theorem 4.3. A decomposition with some
\(g_j<g\) can make \(\Gamma\) strictly smaller. A redundant decomposition
can make \(\Gamma\) larger. Theorem 4.3 remains available unchanged.

\textbf{Proof.} If \(K=I_j\otimes A\) on \(\mathcal H_j\otimes\mathcal H_R\),
with \(R=\sigma\setminus\{j\}\), then \(\tau_j([K,Z])=0\) for every
matrix \(Z\). In a product basis the kept matrix element is
\[
\sum_b[K,Z]_{(ab),(a'b)}
=\sum_{b,b''}A_{bb''}Z_{(ab''),(a'b)}
-\sum_{b,b''}Z_{(ab),(a'b'')}A_{b''b}.
\]
Renaming \(b''\leftrightarrow b\) in the second sum produces the first,
because the scalar matrix elements of \(A\) commute with those of \(Z\).
Terms of \(H\) supported off site \(j\) therefore drop out:
\[
\tau_j([H,Z])
=\tau_j\Bigl(\Bigl[\sum_{j\in X_\alpha}h_\alpha,\,Z\Bigr]\Bigr).
\]
The commutator estimate
\(\|[B,Z]\|_1\le2\|B\|_\infty\|Z\|_1\) and trace-norm contractivity of
the partial trace on Hermitian inputs give
\(\|\rho'(t)\|_1\le2g\) and \(\|\rho''(t)\|_1\le4g^2\), as in Theorem 4.3.
The same two facts, applied only to the terms that meet site \(j\) and
using \(\|\rho(t)\|_1=1\), give \(\|\rho_j'(t)\|_1\le2g_j\). Since
\(\rho_j''=\tau_j(-i[H,\rho'])\) and \(\|\rho'(t)\|_1\le2g\),
\[
\|\rho_j''(t)\|_1
\le\sum_{j\in X_\alpha}2\|h_\alpha\|_\infty\|\rho'(t)\|_1
\le4gg_j.
\]
Every marginal density has trace norm one.
The product rule and trace-norm multiplicativity give
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j4gg_j+\sum_{i\ne j}(2g_i)(2g_j)\\
&=4g\sum_jg_j+4\sum_{i\ne j}g_ig_j.
\end{aligned}
\]
Hence \(\|f''(t)\|_1\le4\Gamma\). As in Theorem 4.3,
\(f(t)=tn+\int_0^t(t-s)f''(s)\,ds\), so the remainder has trace norm at
most \(4\Gamma\cdot t^2/2=2\Gamma t^2\). The reverse triangle inequality
gives the bound.
If \(\nu>0\), then \(\|H\|_\infty>0\), so \(g>0\) and \(\Gamma\ge g^2>0\).
The stated window makes the quadratic term at most \(\nu t/2\).
The one-term identities are substitutions. \(\square\)

The factor \(g\) in \(\Gamma\) is the global operator-norm budget. The
lemma does not replace it by \(\max_j g_j\). If the state on \(\sigma\)
is only the reduction of a larger closed system, this closed-system
argument does not apply by itself. Lemma 4.3b treats that reduction
when a finite autonomous Hermitian dilation is declared. Neither lemma removes
\(g\).

\subsubsection{Example 4.3a (A strictly sharper coefficient)}\label{example-4.3a-a-strictly-sharper-coefficient}

Take \(k=3\), \(\rho=|000\rangle\langle000|\), and
\(H=X\otimes X\otimes I\), so \(\|H\|_\infty=1\). Use the one-term
decomposition supported on \(\{1,2\}\), with \(g=1\), \(g_1=g_2=1\),
and \(g_3=0\). Then
\[
\sum_j g_j=2,\qquad
\sum_{i\ne j}g_ig_j=2,\qquad
\Gamma=5.
\]
The quadratic coefficient is \(2\Gamma=10\). Theorem 4.3 with the same
\(g\) has leading coefficient \(2(1+k^2)g^2=20\). The exact state is
\[
|\psi(t)\rangle=\cos t\,|000\rangle-i\sin t\,|110\rangle.
\]
The site-3 marginal is \(|0\rangle\langle0|\) for every \(t\), so its
velocity has trace norm \(0=2g_3\). The site-1 marginal is
\(\operatorname{diag}(\cos^2 t,\sin^2 t)\), with
\[
\|\rho_1'(t)\|_1=2|\sin(2t)|,
\]
equal to \(2g_1\) at \(t=\pi/4\). Counterexample 4.2a gives \(\nu=2\).
Thus \(D(t)\ge2t-10t^2\), and \(D(t)\ge t\) for \(0\le t\le1/10\).
The published Theorem 4.3 window on these data, using the weaker
coefficient \(54g^2\), is only \(0\le t\le1/54\).

This example is an exact symbolic witness. It is not a Python test, and
it does not evaluate \(D(t)\) itself. The code path for Theorem 4.3 is
unchanged and still uses the weaker coefficient.

\subsubsection{Lemma 4.3b (Reduced site-budget bound on a finite dilation)}\label{lemma-4.3b-reduced-site-budget-bound-on-a-finite-dilation}

Let the closed finite carrier be the disjoint union
\(\sigma\sqcup\varepsilon\), with \(k=|\sigma|\ge 2\) and \(\varepsilon\)
nonempty. Let
\[
H=\sum_{\alpha=1}^{N}h_\alpha
\]
be Hermitian on \(\mathcal H_\sigma\otimes\mathcal H_\varepsilon\), where
each \(h_\alpha=h_\alpha^\dagger\) is supported on a declared subset
\(X_\alpha\) of the full site set and is extended by the identity off
that subset. Let \(g\ge\|H\|_\infty\) and, for each system site
\(j\in\sigma\),
\[
g_j=\sum_{\alpha:\,j\in X_\alpha}\|h_\alpha\|_\infty.
\]
A term supported only on \(\varepsilon\) contributes to no system budget
\(g_j\). Let
\[
\rho_{\mathrm{tot}}(t)=e^{-itH}\rho_{\mathrm{tot}}(0)e^{itH},\qquad
\rho_\sigma(t)=\tau_\varepsilon(\rho_{\mathrm{tot}}(t)),
\]
and write \(\rho_j(t)\) for the single-site marginal of
\(\rho_\sigma(t)\). Assume
\(\rho_\sigma(0)=\bigotimes_{j\in\sigma}\rho_j(0)\). Set
\(f(t)=\rho_\sigma(t)-\bigotimes_{j\in\sigma}\rho_j(t)\),
\[
D_\sigma(t)=\|f(t)\|_1,\qquad
\nu_\sigma=\|f'(0)\|_1,
\]
and
\[
\Gamma
=g^2+g\sum_{j\in\sigma}g_j+\sum_{\substack{i,j\in\sigma\\ i\ne j}}g_ig_j.
\]
Then, for every \(t\ge 0\),
\[
D_\sigma(t)\ge\nu_\sigma t-2\Gamma t^2.
\]
If \(\nu_\sigma>0\) and \(0\le t\le\nu_\sigma/(4\Gamma)\), then
\(D_\sigma(t)\ge\nu_\sigma t/2\).

If instead \(H=H_\sigma\otimes I_\varepsilon+I_\sigma\otimes H_\varepsilon\),
then for every initial total state
\[
\rho_\sigma(t)=e^{-itH_\sigma}\rho_\sigma(0)e^{itH_\sigma}.
\]
The norm of \(H_\varepsilon\) does not appear in this trajectory. When
\(\rho_\sigma(0)\) is a site product and \(g\ge\|H_\sigma\|_\infty\),
Lemma 4.3a applies on \(\sigma\) with the site budgets of \(H_\sigma\)
alone.

The factor \(g\) remains in \(\Gamma\). The lemma does not replace it
by \(\max_j g_j\). A reduced generator supplied only as a Lindblad map,
without a finite autonomous Hermitian dilation and a declared norm bound, is not
covered. An environment-only summand can make the admitted \(g\) larger
than the norm of a particular reduced generator.

\textbf{Proof.} Lemma 4.3a's single-site identity, applied on the dilated
carrier, gives
\(\tau_j([H,Z])=\tau_j([\sum_{j\in X_\alpha}h_\alpha,Z])\)
for every matrix \(Z\). Partial trace is trace-norm contractive on
Hermitian inputs, and
\(\|[B,Z]\|_1\le 2\|B\|_\infty\|Z\|_1\). Hence
\(\|\rho_{\mathrm{tot}}'(t)\|_1\le 2g\) and
\(\|\rho_{\mathrm{tot}}''(t)\|_1\le 4g^2\), and the contracted system
derivatives obey the same two bounds. Keeping only the terms that meet
system site \(j\), and using
\(\|\rho_{\mathrm{tot}}'(t)\|_1\le 2g\), gives
\(\|\rho_j'(t)\|_1\le 2g_j\) and \(\|\rho_j''(t)\|_1\le 4gg_j\).

Every system marginal is a density matrix. Differentiating
\(F(t)=\bigotimes_{j\in\sigma}\rho_j(t)\) and using trace-norm
multiplicativity, as in Theorem 4.3, yields
\[
\|F''(t)\|_1
\le\sum_{j\in\sigma}4gg_j+\sum_{\substack{i,j\in\sigma\\ i\ne j}}4g_ig_j.
\]
Thus \(\|f''(t)\|_1\le 4\Gamma\). The integral remainder gives
\(f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds\), so the remainder has trace
norm at most \(2\Gamma t^2\). The reverse triangle inequality is the
bound. If \(\nu_\sigma>0\), then \(\|H\|_\infty>0\), so \(g>0\) and
\(\Gamma\ge g^2>0\). The stated window makes the quadratic term at most
\(\nu_\sigma t/2\).

For the decoupled identity, \(H_\sigma\otimes I\) commutes with
\(I\otimes H_\varepsilon\), so
\(e^{-itH}=e^{-itH_\sigma}\otimes e^{-itH_\varepsilon}\).
In a product basis, conjugation by \(I\otimes V\) does not change the
partial trace over \(\varepsilon\). The summed matrix element is
\[
\sum_b\sum_{c,c'}V_{bc}Z_{(ac),(a'c')}V^*_{bc'}
=\sum_c Z_{(ac),(a'c)},
\]
because \(\sum_b V^*_{bc'}V_{bc}=\delta_{c'c}\). Therefore
\(\tau_\varepsilon((U\otimes V)Z(U^\dagger\otimes V^\dagger))
=U\,\tau_\varepsilon(Z)\,U^\dagger\).
Applied to \(\rho_{\mathrm{tot}}(0)\), this is the reduced unitary
orbit. Lemma 4.3a applies on that orbit, and \(\|H_\varepsilon\|_\infty\)
is not an input. \(\square\)

\subsubsection{Example 4.3b (A non-unitary reduced witness)}\label{example-4.3b-a-non-unitary-reduced-witness}

Take \(\sigma=\{1,2,3\}\), \(\varepsilon=\{4\}\), and
\[
H=(X\otimes X\otimes I)\otimes|0\rangle\langle0|,
\]
so \(\|H\|_\infty=1\). Use the one-term decomposition supported on
\(\{1,2,4\}\), with \(g=1\), \(g_1=g_2=1\), and \(g_3=0\). Then
\[
\sum_{j\in\sigma}g_j=2,\qquad
\sum_{\substack{i,j\in\sigma\\ i\ne j}}g_ig_j=2,\qquad
\Gamma=5.
\]
The quadratic coefficient is \(2\Gamma=10\). Theorem 4.3 on a closed
three-site system with the same \(g\) has leading coefficient
\(2(1+k^2)g^2=20\).

Let \(|\Psi(0)\rangle=(|0000\rangle+|0001\rangle)/\sqrt{2}\). The system
reduction is \(|000\rangle\langle000|\). Here \(H|0001\rangle=0\), while
on the environment-\(|0\rangle\) sector \(H\) acts as
\(X\otimes X\otimes I\). Thus
\[
|\Psi(t)\rangle
=\frac1{\sqrt2}
\Big(\big(\cos t\,|000\rangle-i\sin t\,|110\rangle\big)|0\rangle
+|000\rangle|1\rangle\Big).
\]
The environment branches are orthogonal, so
\[
\rho_\sigma(t)
=\frac12|\varphi(t)\rangle\langle\varphi(t)|
+\frac12|000\rangle\langle000|,
\]
where \(|\varphi(t)\rangle=\cos t\,|000\rangle-i\sin t\,|110\rangle\).

Let \(c=\cos t\), \(s=\sin t\), \(a=(1+c^2)/2\), \(b=s^2/2\), and
\(w=ics/2\). Then \(a+b=1\), and the only nonzero computational matrix
elements of \(\rho_\sigma\) are
\[
\langle000|\rho_\sigma|000\rangle=a,\quad
\langle110|\rho_\sigma|110\rangle=b,\quad
\langle000|\rho_\sigma|110\rangle=w.
\]
The site-3 marginal is \(|0\rangle\langle0|\). The site-1 and site-2
marginals are \(\operatorname{diag}(a,b)\). Set
\(F=\operatorname{diag}(a,b)\otimes\operatorname{diag}(a,b)\otimes|0\rangle\langle0|\).
The difference \(f=\rho_\sigma-F\) is zero off
\(\operatorname{span}\{|000\rangle,|100\rangle,|010\rangle,|110\rangle\}\).
On that span its diagonal entries are \(ab,-ab,-ab,ab\), and its only
off-diagonal entry is \(w\) between \(|000\rangle\) and \(|110\rangle\).
The eigenvalues are \(-ab,-ab,ab+|w|,ab-|w|\).
The singular values are \(ab,ab,ab+|w|,|ab-|w||\), so
\[
D_\sigma(t)=2ab+2\max(ab,|w|),
\]
with \(ab=s^2(1+c^2)/4\) and \(|w|=|cs|/2\).

On a right neighborhood of \(0\), \(ab\le|w|\) and
\[
D_\sigma(t)
=|\sin t\cos t|+\frac12\sin^2 t\,(1+\cos^2 t).
\]
The right derivative at \(0\) is \(1\). Since \(f(0)=0\),
\(\nu_\sigma=\|f'(0)\|_1=1\). Therefore
\(D_\sigma(t)\ge t-10t^2\), and \(D_\sigma(t)\ge t/2\) for
\(0\le t\le 1/20\).

For \(t\in[0,\pi/2]\) the nonzero eigenvalues of \(\rho_\sigma(t)\) are
\((1\pm\cos t)/2\). They are not constant, so the reduced trajectory is
not a unitary orbit on \(\mathcal H_\sigma\). At \(t=\pi/2\) the state
is \(\tfrac12|000\rangle\langle000|+\tfrac12|110\rangle\langle110|\),
with purity \(1/2\) and \(D_\sigma=1\).

This example is an exact symbolic witness. It is not a Python test.
The code path for Theorem 4.3 is unchanged and still uses the weaker
coefficient.

\subsubsection{Lemma 4.3c (A jump trajectory with no finite autonomous Hermitian dilation)}\label{lemma-4.3c-a-jump-trajectory-with-no-finite-autonomous-hermitian-dilation}

Let \(k=2\) and
\[
\mathcal L(\rho)
=K\rho K^\dagger-\frac12\{K^\dagger K,\rho\},\qquad
K=|00\rangle\langle11|.
\]
Set \(\rho(0)=|11\rangle\langle11|\). Then, for every \(t\ge 0\),
\[
\rho(t)
=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|.
\]
Both single-site marginals equal
\((1-e^{-t})|0\rangle\langle0|+e^{-t}|1\rangle\langle1|\), and
\[
D(t)=4e^{-t}(1-e^{-t}),\qquad
\nu=\|f'(0)\|_1=4.
\]
Hence \(D(t)\ge 4t-6t^2\). If \(0\le t\le 1/3\), then \(D(t)\ge 2t\).

No fixed finite-dimensional time-independent Hermitian Hamiltonian,
with a fixed initial total state, has this reduced trajectory for all \(t\ge 0\). The obstruction is that the
population \(\langle11|\rho(t)|11\rangle=e^{-t}\) is not a finite sum of
characters \(e^{-i\omega t}\). Lemma 4.3b therefore supplies neither a
norm \(g\) nor site budgets \(g_j\). The quadratic lower bound still
holds for this one generator, with coefficient \(6\), by the scalar
inequality in the proof. Replacing \(g\) by \(\max_j g_j\) is not
settled. Lemma 4.3d gives a coarser coefficient for a finite family of
jumps and no Hamiltonian. It does not recover the coefficient \(6\).
Lemma 4.3e puts a bounded Hamiltonian beside that family. The resulting
coefficient is \(2(1+k^2)(g+G)^2\), not \(6\).

\textbf{Proof.} Let \(p(t)=\langle11|\rho(t)|11\rangle\). On diagonal states
the generator acts by
\(\mathcal L(|11\rangle\langle11|)=|00\rangle\langle00|-|11\rangle\langle11|\)
and \(\mathcal L(|00\rangle\langle00|)=0\). Thus \(\dot p=-p\) with
\(p(0)=1\), so \(p(t)=e^{-t}\) and
\(\rho(t)=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|\).
The partial traces are the stated marginals. Their product is diagonal,
with entries
\((1-e^{-t})^2\), \((1-e^{-t})e^{-t}\), \((1-e^{-t})e^{-t}\), and
\(e^{-2t}\). Subtracting from \(\rho(t)\) leaves the diagonal
\[
e^{-t}(1-e^{-t})\cdot(1,-1,-1,1).
\]
The trace norm is \(D(t)=4e^{-t}(1-e^{-t})\). At \(t=0\) the derivative
of this diagonal matrix is \(\operatorname{diag}(1,-1,-1,1)\), whose
trace norm is \(4\). Since \(f(0)=0\), one has \(\nu=4\).

Set \(u(t)=e^{-t}-e^{-2t}\), so \(D=4u\), \(u(0)=0\), and \(u'(0)=1\).
Then
\[
u''(t)+3=e^{-t}-4e^{-2t}+3.
\]
With \(s=e^{-t}\in(0,1]\),
\[
s-4s^2+3=-4(s-1)\bigl(s+\tfrac34\bigr).
\]
The right-hand side is nonnegative on \((0,1]\). Thus \(u''\ge-3\).
The function \(u'(t)-(1-3t)\) vanishes at \(0\) and has nonnegative
derivative, so \(u'(t)\ge 1-3t\). Integrating from \(0\) gives
\(u(t)\ge t-\tfrac32 t^2\). Therefore \(D(t)\ge 4t-6t^2\). On
\(0\le t\le 1/3\) the quadratic term is at most \(2t\), and
\(D(t)\ge 2t\).

Suppose a fixed finite-dimensional time-independent Hermitian \(H\) and a density
\(\rho_{\mathrm{tot}}\) satisfy
\(\tau(e^{-itH}\rho_{\mathrm{tot}}e^{itH})=\rho(t)\) for every \(t\ge 0\).
In an eigenbasis of \(H\), the population
\(\langle11|\rho(t)|11\rangle\) would be a finite sum
\(\sum_k c_k e^{-i\omega_k t}\) with real frequencies \(\omega_k\).
The functions \(e^{\lambda t}\) for distinct complex \(\lambda\) are
linearly independent on \([0,\infty)\): a shortest nontrivial relation
\(\sum_j c_j e^{\lambda_j t}=0\), differentiated and subtracted against
\(\lambda_n\) times itself, produces a shorter relation. The exponent
\(-1\) is not equal to any \(-i\omega_k\). Independence forces the
coefficient of \(e^{-t}\) to vanish, contradicting
\(\langle11|\rho(t)|11\rangle=e^{-t}\). Hence no such finite autonomous Hermitian
dilation exists. \(\square\)

\subsubsection{Lemma 4.3d (Quadratic coefficient for a finite family of jumps)}\label{lemma-4.3d-quadratic-coefficient-for-a-finite-family-of-jumps}

Let \(k\ge 2\), and let the carrier be a finite product of \(k\) sites. Let
\[
\mathcal L(X)
=\sum_{\alpha=1}^{m}
\Bigl(
K_\alpha X K_\alpha^\dagger
-\frac12\{K_\alpha^\dagger K_\alpha,\,X\}
\Bigr),
\]
with no Hamiltonian term. Let
\[
G\ge\sum_{\alpha=1}^{m}\|K_\alpha\|_\infty^2.
\]
Let \(\rho(0)\) be a product of its single-site marginals, and let
\(\rho(t)=\exp(t\mathcal L)\rho(0)\). Keep \(D\), \(f\), and the
single-site marginals of Theorem 4.3, and set
\(\nu=\|f'(0)\|_1\). Then, for every \(t\ge 0\),
\[
D(t)
\ge\nu t-2(1+k^2)G^2t^2
\ge\nu t-6k^2G^2t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)G^2)\), then
\(D(t)\ge\nu t/2\). The weaker coefficient yields the same conclusion
on the smaller window \(0\le t\le\nu/(12k^2G^2)\).

The bound is a uniform second-derivative estimate, not an exact defect
formula. On the data of Lemma 4.3c one may take \(m=1\),
\(K_1=|00\rangle\langle11|\), and \(G=1\). Then
\(2(1+k^2)G^2=10\) and the half-speed window is \(0\le t\le 1/5\).
Lemma 4.3c's coefficient is \(6\) and its window is \(0\le t\le 1/3\).
Those sharper scalar values are not recovered. At \(t=0\),
\(\|\rho'(0)\|_1=2=2G\), so the first-derivative budget is achieved on
that example. The quadratic coefficient is not.

No Hamiltonian summand is included in this lemma. Lemma 4.3e puts a
bounded Hamiltonian beside the same jump family and replaces the
quadratic coefficient by \(2(1+k^2)(g+G)^2\). That extension does not
recover the coefficient \(6\). The supports of the jumps are not
used, and \(G\) is not replaced by a maximum over sites. The global
factor \(g\) of Lemmas 4.3a and 4.3b is not removed, and replacement of
\(g\) by \(\max_j g_j\) is not claimed. The population argument of
Lemma 4.3c is not extended: this lemma does not assert that a general
jump trajectory lacks a finite autonomous Hermitian dilation.

\textbf{Proof.} For every matrix \(K\),
\(\|K\|_\infty^2=\|K^\dagger K\|_\infty\), because
\(\|K\|_\infty^2=\sup_{\|v\|=1}\langle v,K^\dagger K v\rangle\) and
\(K^\dagger K\) is positive. For every matrix \(X\) and all bounded \(B,C\),
\[
\|BXC\|_1\le\|B\|_\infty\|X\|_1\|C\|_\infty.
\]
Indeed \(\|X\|_1=\sup_{\|W\|_\infty\le 1}|\operatorname{Tr}(W^\dagger X)|\),
and
\[
\begin{aligned}
|\operatorname{Tr}(W^\dagger BXC)|
&=|\operatorname{Tr}((CW^\dagger B)X)|\\
&\le\|CW^\dagger B\|_\infty\|X\|_1\\
&\le\|C\|_\infty\|W\|_\infty\|B\|_\infty\|X\|_1.
\end{aligned}
\]
If \(\|W\|_\infty\le 1\), the right-hand side is at most
\(\|B\|_\infty\|C\|_\infty\|X\|_1\). Taking the supremum gives the
sandwich. Thus \(\|KXK^\dagger\|_1\le\|K\|_\infty^2\|X\|_1\) and
\(\|K^\dagger KX\|_1\le\|K\|_\infty^2\|X\|_1\), and the same bound holds
for \(XK^\dagger K\). Each jump contributes at most
\(2\|K_\alpha\|_\infty^2\|X\|_1\), so
\[
\|\mathcal L(X)\|_1\le 2G\|X\|_1
\]
for every matrix \(X\).

The generator \(\mathcal L\) is trace-annihilating and Hermiticity-preserving. For the trace,
\(\operatorname{Tr}(KXK^\dagger)=\operatorname{Tr}(K^\dagger KX)\) and
\(\operatorname{Tr}(\{K^\dagger K,X\})=2\operatorname{Tr}(K^\dagger KX)\).
For the adjoint,
\((KXK^\dagger)^\dagger=KX^\dagger K^\dagger\) and
\((K^\dagger KX)^\dagger=X^\dagger K^\dagger K\), so the formula for
\(\mathcal L(X^\dagger)\) is \(\mathcal L(X)^\dagger\). The bound
\(\|\mathcal L(X)\|_1\le 2G\|X\|_1\) makes
\(\sum_n t^n/n!\,\mathcal L^n(\rho(0))\) absolutely convergent. Call the
sum \(\rho(t)\). Termwise differentiation, dominated by the same
scalar majorant, gives \(\rho'(t)=\mathcal L(\rho(t))\). For \(n\ge 1\),
\(\mathcal L^n(\rho(0))\) is Hermitian and has trace zero, so
\(\rho(t)\) is Hermitian and \(\operatorname{Tr}\rho(t)=1\). The exponential semigroup \(e^{t\mathcal L}\) preserves trace and Hermiticity.

Let \(A=-\tfrac12\sum_\alpha K_\alpha^\dagger K_\alpha\), and write
\(\mathcal J(X)=\sum_\alpha K_\alpha XK_\alpha^\dagger\), so
\(\mathcal L(X)=\mathcal J(X)+AX+XA\). The matrix \(A\) is Hermitian.
Set \(\Phi_t(X)=e^{tA}Xe^{tA}\). Then
\(\frac{d}{dt}\Phi_t(X)=A\Phi_t(X)+\Phi_t(X)A\).
The same sandwich gives
\(\|\mathcal J(X)\|_1\le G\|X\|_1\). Also
\(\langle v,Av\rangle=-\tfrac12\sum_\alpha\|K_\alpha v\|^2\le 0\).
For \(t\ge 0\) and any vector \(v\),
\[
\frac{d}{dt}\|e^{tA}v\|^2
=2\langle e^{tA}v,\,A e^{tA}v\rangle\le 0,
\]
so \(\|e^{tA}\|_\infty\le 1\) and \(\|\Phi_t(X)\|_1\le\|X\|_1\).

If \(\delta'(t)=\mathcal L(\delta(t))\) and \(\delta(0)=0\), the bound on
\(\mathcal L\) gives
\(\|\delta(t)\|_1\le\int_0^t 2G\|\delta(s)\|_1\,ds\). Iterating and
writing \(M(t)=\sup_{0\le s\le t}\|\delta(s)\|_1\) produces
\(\|\delta(t)\|_1\le M(t)(2Gt)^n/n!\) for every \(n\), hence
\(\delta(t)=0\). The linear equation therefore has at most one
solution.

Define \(\rho_0(t)=\Phi_t(\rho(0))\) and
\[
\rho_{n+1}(t)
=\int_0^t\Phi_{t-s}(\mathcal J(\rho_n(s)))\,ds.
\]
The norm bounds give \(\|\rho_0(t)\|_1\le 1\). If
\(\|\rho_n(s)\|_1\le (Gs)^n/n!\), then
\[
\|\rho_{n+1}(t)\|_1
\le\int_0^t G\frac{(Gs)^n}{n!}\,ds
=\frac{(Gt)^{n+1}}{(n+1)!}.
\]
Thus \(\sum_n\|\rho_n(t)\|_1\le e^{Gt}\). Let
\(S(t)=\sum_{n=0}^\infty\rho_n(t)\). The majorant
\(\sum_n G(Gs)^n/n!=Ge^{Gs}\) is integrable on \([0,t]\), so
\[
S(t)
=\Phi_t(\rho(0))
+\int_0^t\Phi_{t-s}(\mathcal J(S(s)))\,ds.
\]
The sum \(S\) is continuous, so the integrand is continuous for
\(0\le s\le t\). Leibniz's rule differentiates
\(\Phi_t(\rho(0))\) into \(A\Phi_t(\rho(0))+\Phi_t(\rho(0))A\), adds the
upper-limit term \(\mathcal J(S(t))\), and adds
\[
\int_0^t
\bigl(
A\Phi_{t-s}(\mathcal J(S(s)))
+\Phi_{t-s}(\mathcal J(S(s)))A
\bigr)\,ds.
\]
Therefore
\(S'(t)=AS(t)+S(t)A+\mathcal J(S(t))=\mathcal L(S(t))\), and
\(S(0)=\rho(0)\). Uniqueness gives \(S=\rho\).

If \(X\) is positive semidefinite, then so are \(\mathcal J(X)\) and
\(\Phi_t(X)\), the latter because
\(\langle v,\Phi_t(X)v\rangle=\langle e^{tA}v,\,X e^{tA}v\rangle\).
Each \(\rho_n(t)\) is therefore positive semidefinite. The partial sums
are positive semidefinite and that cone is closed, so the sum
\(\rho(t)\) is positive semidefinite. Its eigenvalues are nonnegative
and sum to \(1\), hence \(\|\rho(t)\|_1=1\).

Consequently \(\|\rho'(t)\|_1=\|\mathcal L(\rho(t))\|_1\le 2G\).
The same estimate on the matrix \(\rho'(t)\) gives
\(\|\rho''(t)\|_1\le 2G\|\rho'(t)\|_1\le 4G^2\). Partial trace is
trace-norm contractive on Hermitian inputs, and both derivatives are
Hermitian, so \(\|\rho_j'(t)\|_1\le 2G\) and
\(\|\rho_j''(t)\|_1\le 4G^2\). Every marginal density has trace norm
one. Differentiating \(F(t)=\bigotimes_j\rho_j(t)\) and using
trace-norm multiplicativity, as in Theorem 4.3, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j 4G^2+\sum_{i\ne j}(2G)(2G)\\
&=4kG^2+4k(k-1)G^2=4k^2G^2.
\end{aligned}
\]
Hence \(\|f''(t)\|_1\le 4G^2+4k^2G^2=4(1+k^2)G^2\).

Finite dimensionality makes \(t\mapsto\rho(t)\) smooth. Since
\(\rho(0)\) is a product, \(f(0)=0\). As in Theorem 4.3,
\[
f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds,
\]
so the remainder has trace norm at most
\(4(1+k^2)G^2\cdot t^2/2=2(1+k^2)G^2t^2\). The reverse triangle
inequality is the first bound. For \(k\ge 2\),
\[
6k^2-2(1+k^2)=2(2k^2-1)\ge 14>0,
\]
so the second bound is weaker.

If \(\nu>0\), then \(G>0\). The product rule and the bounds already
proved give \(\|F'(0)\|_1\le\sum_j 2G=2kG\), hence
\(\nu=\|f'(0)\|_1\le 2G+2kG=2(1+k)G\). The stated window makes
\(2(1+k^2)G^2t^2\) at most \(\nu t/2\). The weaker window does the same
for \(6k^2G^2t^2\).

On the Lemma 4.3c data, \(G=1\) and \(k=2\), so the quadratic
coefficient is \(10\) and
\(\nu/(4(1+k^2)G^2)=4/20=1/5\). Lemma 4.3c records
\(\mathcal L(|11\rangle\langle11|)
=|00\rangle\langle00|-|11\rangle\langle11|\), whose trace norm is
\(2=2G\). The comparison with the coefficient \(6\) is substitution of
that lemma's bound. \(\square\)

\subsubsection{Lemma 4.3e (Quadratic coefficient for a bounded Hamiltonian beside jumps)}\label{lemma-4.3e-quadratic-coefficient-for-a-bounded-hamiltonian-beside-jumps}

Let \(k\ge 2\), and let the carrier be a finite product of \(k\) sites. Let
\(H=H^\dagger\) and
\[
\mathcal L(X)
=-i[H,X]
+\sum_{\alpha=1}^{m}
\Bigl(
K_\alpha X K_\alpha^\dagger
-\frac12\{K_\alpha^\dagger K_\alpha,\,X\}
\Bigr),
\]
with \(g\ge\|H\|_\infty\) and
\[
G\ge\sum_{\alpha=1}^{m}\|K_\alpha\|_\infty^2.
\]
Let \(\rho(0)\) be a product of its single-site marginals, and let
\(\rho(t)=\exp(t\mathcal L)\rho(0)\). Keep \(D\), \(f\), and the
single-site marginals of Theorem 4.3, and set
\(\nu=\|f'(0)\|_1\). Then, for every \(t\ge 0\),
\[
D(t)
\ge\nu t-2(1+k^2)(g+G)^2t^2
\ge\nu t-6k^2(g+G)^2t^2.
\]
If \(\nu>0\) and \(0\le t\le\nu/(4(1+k^2)(g+G)^2)\), then
\(D(t)\ge\nu t/2\). The weaker coefficient yields the same conclusion
on the smaller window \(0\le t\le\nu/(12k^2(g+G)^2)\).

If \(G=0\), the quadratic coefficient equals the leading coefficient
\(2(1+k^2)g^2\) of Theorem 4.3. If \(g=0\), it equals the coefficient
\(2(1+k^2)G^2\) of Lemma 4.3d.

The bound is a uniform second-derivative estimate. The triangle
inequality produces the square \((g+G)^2=g^2+2gG+G^2\). The cross term
\(2gG\) is not removed, and \((g+G)^2\) is not replaced by \(g^2+G^2\).
Lemma 4.3f shows that the state-acceleration bound used to reach this
square cannot make that replacement. The defect coefficient of this
lemma is not improved. The scalar coefficient \(6\) and the window
\(1/3\) are not recovered.

On the witness \(k=2\), \(m=1\), \(K=|00\rangle\langle11|\),
\(H=|00\rangle\langle00|-|11\rangle\langle11|\), and
\(\rho(0)=|11\rangle\langle11|\), one has \(g=1\) and \(G=1\). The
quadratic coefficient is \(40\) and the half-speed window is
\(0\le t\le 1/20\). The Hamiltonian commutes with the trajectory of
Lemma 4.3c, so that trajectory is the mixed evolution. Lemma 4.3c
still gives the coefficient \(6\) and the window \(1/3\). At \(t=0\),
\(\|\rho'(0)\|_1=2\), while the first-derivative budget is
\(2(g+G)=4\). The budget is not achieved, and the quadratic
coefficient is not sharp.

Site budgets of \(H\) are not used. Jump supports are not used. The
global factor \(g\) is not removed, and replacement by \(\max_j g_j\)
is not claimed. This lemma does not assert that a general mixed
trajectory lacks a finite autonomous Hermitian dilation. The witness trajectory
equals that of Lemma 4.3c, so that one trajectory still has none.
The witness is exact and symbolic. It is not a Python test. The code
path for Theorem 4.3 is unchanged.

\textbf{Proof.} The carrier is finite-dimensional, so \(\mathcal L\) is a
bounded linear map on a finite-dimensional space and the power series
for \(\exp(t\mathcal L)\) converges absolutely. Write
\[
A=-\frac12\sum_{\alpha=1}^{m}K_\alpha^\dagger K_\alpha,\qquad
\mathcal J(X)=\sum_{\alpha=1}^{m}K_\alpha XK_\alpha^\dagger,
\]
and \(B=-iH+A\). Then \(A=A^\dagger\), \(B^\dagger=iH+A\), and
\[
B+B^\dagger=2A=-\sum_{\alpha=1}^{m}K_\alpha^\dagger K_\alpha.
\]
For every vector \(w\),
\(\langle w,(B+B^\dagger)w\rangle=-\sum_\alpha\|K_\alpha w\|^2\le 0\).
For \(t\ge 0\) and any vector \(v\),
\[
\frac{d}{dt}\|e^{tB}v\|^2
=\langle e^{tB}v,\,(B+B^\dagger)e^{tB}v\rangle\le 0,
\]
so \(\|e^{tB}\|_\infty\le 1\). The same identity for \(B^\dagger\) gives
\(\|e^{tB^\dagger}\|_\infty\le 1\).

Lemma 4.3d's sandwich
\(\|CXD\|_1\le\|C\|_\infty\|X\|_1\|D\|_\infty\) therefore yields
\(\|\Phi_t(X)\|_1\le\|X\|_1\) for
\(\Phi_t(X)=e^{tB}Xe^{tB^\dagger}\), and
\(\|\mathcal J(X)\|_1\le G\|X\|_1\). The same lemma bounds the jump
summand by \(2G\|X\|_1\). The commutator estimate
\(\|[H,X]\|_1\le 2\|H\|_\infty\|X\|_1\) gives
\[
\|\mathcal L(X)\|_1
\le 2g\|X\|_1+2G\|X\|_1
=2(g+G)\|X\|_1.
\]

Trace: \(\operatorname{Tr}(-i[H,X])=0\), and
\(\operatorname{Tr}(KXK^\dagger)=\operatorname{Tr}(K^\dagger KX)\) while
\(\operatorname{Tr}(\{K^\dagger K,X\})=2\operatorname{Tr}(K^\dagger KX)\),
so each jump has trace zero. Adjoints:
\((-i[H,X])^\dagger=-i[H,X^\dagger]\) because \(H=H^\dagger\), and
\((KXK^\dagger)^\dagger=KX^\dagger K^\dagger\),
\((K^\dagger KX)^\dagger=X^\dagger K^\dagger K\). Thus \(\mathcal L\)
is trace-annihilating and Hermiticity-preserving. For \(n\ge 1\),
\(\mathcal L^n(\rho(0))\) is Hermitian and has trace zero, so
\(\rho(t)\) is Hermitian and \(\operatorname{Tr}\rho(t)=1\). The exponential semigroup \(e^{t\mathcal L}\) preserves trace and Hermiticity. Termwise
differentiation of the power series gives
\(\rho'(t)=\mathcal L(\rho(t))\).

If \(\delta'(t)=\mathcal L(\delta(t))\) and \(\delta(0)=0\), then
\(\|\delta(t)\|_1\le\int_0^t 2(g+G)\|\delta(s)\|_1\,ds\). Writing
\(M(t)=\sup_{0\le s\le t}\|\delta(s)\|_1\) and iterating gives
\(\|\delta(t)\|_1\le M(t)\,(2(g+G)t)^n/n!\) for every \(n\), hence
\(\delta(t)=0\). The linear equation has at most one solution.

Differentiate \(\Phi_t\). Since
\(\frac{d}{dt}e^{tB}=Be^{tB}\) and
\(\frac{d}{dt}e^{tB^\dagger}=e^{tB^\dagger}B^\dagger\),
\[
\frac{d}{dt}\Phi_t(X)
=B\Phi_t(X)+\Phi_t(X)B^\dagger
=-i[H,\Phi_t(X)]+A\Phi_t(X)+\Phi_t(X)A.
\]
Define \(\rho_0(t)=\Phi_t(\rho(0))\) and
\[
\rho_{n+1}(t)
=\int_0^t\Phi_{t-s}(\mathcal J(\rho_n(s)))\,ds.
\]
The norm bounds give \(\|\rho_0(t)\|_1\le 1\). If
\(\|\rho_n(s)\|_1\le (Gs)^n/n!\), then
\[
\|\rho_{n+1}(t)\|_1
\le\int_0^t G\frac{(Gs)^n}{n!}\,ds
=\frac{(Gt)^{n+1}}{(n+1)!}.
\]
Thus \(\sum_n\|\rho_n(t)\|_1\le e^{Gt}\). Let
\(S(t)=\sum_{n=0}^\infty\rho_n(t)\). The majorant
\(\sum_n G(Gs)^n/n!=Ge^{Gs}\) is integrable on \([0,t]\), so
\[
S(t)
=\Phi_t(\rho(0))
+\int_0^t\Phi_{t-s}(\mathcal J(S(s)))\,ds.
\]
The sum \(S\) is continuous, so the integrand is continuous for
\(0\le s\le t\). Leibniz's rule differentiates
\(\Phi_t(\rho(0))\) into
\(-i[H,\Phi_t(\rho(0))]+A\Phi_t(\rho(0))+\Phi_t(\rho(0))A\), adds the
upper-limit term \(\mathcal J(S(t))\), and adds
\[
\int_0^t
\bigl(
-i[H,\Phi_{t-s}(\mathcal J(S(s)))]
+A\Phi_{t-s}(\mathcal J(S(s)))
+\Phi_{t-s}(\mathcal J(S(s)))A
\bigr)\,ds.
\]
Therefore \(S'(t)=\mathcal L(S(t))\) and \(S(0)=\rho(0)\). Uniqueness
gives \(S=\rho\).

If \(X\) is positive semidefinite, then so is \(\mathcal J(X)\), and
\(\langle v,\Phi_t(X)v\rangle
=\langle e^{tB^\dagger}v,\,X e^{tB^\dagger}v\rangle\ge 0\).
Each \(\rho_n(t)\) is therefore positive semidefinite. The partial sums
are positive semidefinite and that cone is closed, so \(\rho(t)\) is
positive semidefinite. Its eigenvalues are nonnegative and sum to \(1\),
hence \(\|\rho(t)\|_1=1\).

Consequently
\(\|\rho'(t)\|_1=\|\mathcal L(\rho(t))\|_1\le 2(g+G)\). The same
estimate on \(\rho'(t)\) gives
\(\|\rho''(t)\|_1\le 2(g+G)\|\rho'(t)\|_1\le 4(g+G)^2\). Both
derivatives are Hermitian. Partial trace is trace-norm contractive on
Hermitian inputs, so \(\|\rho_j'(t)\|_1\le 2(g+G)\) and
\(\|\rho_j''(t)\|_1\le 4(g+G)^2\). Every marginal density has trace
norm one. Differentiating \(F(t)=\bigotimes_j\rho_j(t)\) and using
trace-norm multiplicativity, as in Theorem 4.3, yields
\[
\begin{aligned}
\|F''(t)\|_1
&\le\sum_j 4(g+G)^2
+\sum_{i\ne j}\bigl(2(g+G)\bigr)^2\\
&=4k(g+G)^2+4k(k-1)(g+G)^2
=4k^2(g+G)^2.
\end{aligned}
\]
Hence
\(\|f''(t)\|_1\le 4(g+G)^2+4k^2(g+G)^2=4(1+k^2)(g+G)^2\).

Since \(\rho(0)\) is a product, \(f(0)=0\). As in Theorem 4.3,
\[
f(t)=tf'(0)+\int_0^t(t-s)f''(s)\,ds,
\]
so the remainder has trace norm at most
\(4(1+k^2)(g+G)^2\cdot t^2/2=2(1+k^2)(g+G)^2t^2\). The reverse
triangle inequality is the first bound. For \(k\ge 2\),
\[
6k^2-2(1+k^2)=2(2k^2-1)\ge 14>0,
\]
so the second bound is weaker.

If \(\nu>0\), then \(g+G>0\). The product rule and the bounds already
proved give \(\|F'(0)\|_1\le\sum_j 2(g+G)=2k(g+G)\), hence
\(\nu=\|f'(0)\|_1\le 2(g+G)+2k(g+G)=2(1+k)(g+G)\). The stated window
makes \(2(1+k^2)(g+G)^2t^2\) at most \(\nu t/2\). The weaker window
does the same for \(6k^2(g+G)^2t^2\).

The substitutions \(G=0\) and \(g=0\) are the two endpoint claims.

For the witness, order the basis as
\(|00\rangle,|01\rangle,|10\rangle,|11\rangle\). Then
\(H=\operatorname{diag}(1,0,0,-1)\), so \(\|H\|_\infty=1\). Also
\(\|K\|_\infty=1\), and one may take \(G=1\). Let
\[
\rho_\star(t)
=(1-e^{-t})|00\rangle\langle00|+e^{-t}|11\rangle\langle11|
\]
be the trajectory of Lemma 4.3c. Both \(H\) and \(\rho_\star(t)\) are
diagonal in this basis, so \([H,\rho_\star(t)]=0\). Lemma 4.3c records
\(\mathcal L_0(|11\rangle\langle11|)
=|00\rangle\langle00|-|11\rangle\langle11|\) and
\(\mathcal L_0(|00\rangle\langle00|)=0\) for the pure jump generator
\(\mathcal L_0\). Linearity gives
\[
\mathcal L_0(\rho_\star(t))
=e^{-t}|00\rangle\langle00|-e^{-t}|11\rangle\langle11|
=\rho_\star'(t).
\]
Thus \(\rho_\star'(t)=\mathcal L(\rho_\star(t))\) and
\(\rho_\star(0)=\rho(0)\). Uniqueness gives \(\rho=\rho_\star\).
Lemma 4.3c therefore supplies
\(D(t)=4e^{-t}(1-e^{-t})\), \(\nu=4\), the coefficient \(6\), and the
window \(1/3\).

The mixed coefficient is \(2(1+4)(1+1)^2=40\), and
\[
\nu/\bigl(4(1+k^2)(g+G)^2\bigr)=4/(4\cdot 5\cdot 4)=1/20.
\]
At \(t=0\),
\(\rho'(0)=|00\rangle\langle00|-|11\rangle\langle11|\). Its eigenvalues
are \(1,0,0,-1\), so its trace norm is \(2\). The first-derivative
budget is \(2(g+G)=4\). The population identity of Lemma 4.3c applies
to \(\rho_\star\), so this one trajectory has no finite autonomous Hermitian
dilation. \(\square\)

\subsubsection{Lemma 4.3f (The acceleration cross term does not drop)}\label{lemma-4.3f-the-acceleration-cross-term-does-not-drop}

Let the carrier be two qubits. Let
\(S=|0\rangle\langle0|+i|1\rangle\langle1|\),
\(Z=|0\rangle\langle0|-|1\rangle\langle1|\),
\(H=Z\otimes I\), and \(K=S\otimes I\). Let
\[
|+\rangle=\frac{|0\rangle+|1\rangle}{\sqrt2},\qquad
\rho(0)=|+\rangle\langle+|\otimes|0\rangle\langle0|.
\]
Then \(g=\|H\|_\infty=1\) and \(G=\|K\|_\infty^2=1\) are admissible in
Lemma 4.3e, and
\[
\|\rho''(0)\|_1=10.
\]
In particular
\[
4(g^2+G^2)=8<\|\rho''(0)\|_1<16=4(g+G)^2.
\]
The state-acceleration estimate
\(\|\rho''(t)\|_1\le 4(g+G)^2\) of that lemma cannot be replaced by
\(\|\rho''(t)\|_1\le 4(g^2+G^2)\).

The same data give \(\|\rho'(0)\|_1=\sqrt{10}\). The first-derivative
budget \(2(g+G)=4\) is not achieved. The acceleration budget \(16\) is
not achieved either. The witness forces a gap of \(2\) above
\(4(g^2+G^2)\). It does not force the full cross contribution
\(8gG=8\) inside \(4(g+G)^2\).

The orbit is the product \(A(t)\otimes|0\rangle\langle0|\), with
\[
A(t)=\begin{pmatrix}1/2&c(t)\\\overline{c(t)}&1/2\end{pmatrix},\qquad
c(t)=\tfrac12 e^{-(1+3i)t}.
\]
Thus \(D(t)=0\) and \(\nu=0\). Both
\(\nu t-2(1+k^2)(g+G)^2t^2\) and
\(\nu t-2(1+k^2)(g^2+G^2)t^2\) are nonpositive, so the witness does not
test either defect coefficient. It does not replace
\((g+G)^2\) by \(g^2+G^2\) in the defect bound of Lemma 4.3e, and it
does not establish that this defect replacement is false. The scalar
coefficient \(6\) and the window \(1/3\) are not recovered. No site
budgets are used. The factor \(e^{-t}\) in \(c(t)\) is not a finite sum
of characters \(e^{-i\omega t}\), so this one trajectory has no finite autonomous
Hermitian dilation. That is not a statement about a general mixed
generator. The witness is exact and symbolic. It is not a Python test.
The code path for Theorem 4.3 is unchanged.

\textbf{Proof.} The eigenvalues of \(S\) are \(1\) and \(i\), so
\(\|S\|_\infty=1\). Also \(S^\dagger S=I\) and \(\|Z\|_\infty=1\). Hence
\(\|H\|_\infty=1\) and \(\|K\|_\infty=1\).

Let \(P=|0\rangle\langle0|\) on the second factor. For every one-site
matrix \(M\),
\[
[H,M\otimes P]=[Z,M]\otimes P,
\]
\[
K(M\otimes P)K^\dagger=(SMS^\dagger)\otimes P,
\]
and \(K^\dagger K=I\), so
\[
\mathcal L(M\otimes P)=\mathcal L_1(M)\otimes P,
\]
where \(\mathcal L_1(M)=-i[Z,M]+SMS^\dagger-M\).

The diagonal entries of \(Z\) are \(1\) and \(-1\), so
\([Z,M]_{00}=[Z,M]_{11}=0\). Since \(S\) is diagonal,
\((SMS^\dagger)_{00}=M_{00}\) and \((SMS^\dagger)_{11}=M_{11}\). Thus
\(\mathcal L_1\) has zero diagonal. For the coherence
\(c=M_{01}\),
\[
(-i[Z,M])_{01}=-2ic,\qquad
(SMS^\dagger)_{01}=-ic,
\]
because \((S^\dagger)_{11}=-i\). The \(-M\) term contributes \(-c\), so
\[
\mathcal L_1(M)_{01}=-(2i+i+1)c=-(1+3i)c.
\]
Starting from \(A(0)=|+\rangle\langle+|\), whose coherence is \(1/2\)
and whose diagonal is \((1/2,1/2)\), the coherence solves
\(\dot c=-(1+3i)c\). Hence
\(c(t)=\tfrac12 e^{-(1+3i)t}\) and the diagonal of \(A(t)\) stays
\((1/2,1/2)\). The matrix \(A(t)\) is positive semidefinite because its
eigenvalues are \(1/2\pm|c(t)|\) and \(|c(t)|=e^{-t}/2\le 1/2\). It has
trace one.

The product curve \(\rho(t)=A(t)\otimes P\) is Hermitian, has trace one,
and is positive semidefinite. The intertwining identity gives
\(\rho'(t)=\mathcal L(\rho(t))\), and \(\rho(0)\) matches the initial
state. Lemma 4.3e records uniqueness for this linear equation, so this
curve is the mixed evolution. It is a product for every \(t\ge 0\), and
therefore \(D(t)=0\). Differentiating the product at \(t=0\) gives
\(f'(0)=0\), so \(\nu=0\).

Differentiate the coherence twice:
\[
\ddot c(0)=(1+3i)^2\cdot\tfrac12=\tfrac{1+6i-9}{2}=-4+3i.
\]
Thus
\[
\mathcal L_1^2(A(0))
=\begin{pmatrix}0&-4+3i\\-4-3i&0\end{pmatrix}.
\]
A Hermitian matrix \(\begin{pmatrix}0&z\\\bar z&0\end{pmatrix}\) has
eigenvalues \(\pm|z|\). Here \(|-4+3i|=\sqrt{16+9}=5\), so the trace
norm is \(10\). Trace norm is multiplicative and \(\|P\|_1=1\), hence
\(\|\rho''(0)\|_1=10\).

The separated value is \(4(g^2+G^2)=8\). The Lemma 4.3e value is
\(4(g+G)^2=16\). The inequality
\(\|\rho''(0)\|_1\le 4(g^2+G^2)\) is false, and \(10\le 16\).

The first derivative has coherence \(\dot c(0)=-(1+3i)/2\), so
\(\|\rho'(0)\|_1=|1+3i|=\sqrt{10}\). The budget \(2(g+G)=4\) is larger.

Finally, \(\langle00|\rho(t)|10\rangle=c(t)=\tfrac12 e^{(-1-3i)t}\).
If \(\rho(t)\) were the reduction of a fixed finite-dimensional autonomous Hermitian
evolution with a fixed initial total state, this entry would be a finite sum of characters
\(e^{-i\omega t}\), by the same spectral expansion used in Lemma 4.3c.
The functions \(e^{\lambda t}\) for distinct complex \(\lambda\) are
linearly independent on \([0,\infty)\), again as in that lemma. The
exponent \(-1-3i\) is not purely imaginary, so \(c(t)\) is not such a
sum. This one trajectory has no finite autonomous Hermitian dilation. \(\square\)

\subsubsection{4.1 What this distance detects}\label{what-this-distance-detects}

For two parties this diagnostic is Hall's correlation distance, with the
same trace-norm normalization \href{https://arxiv.org/html/1307.2697v1}{Hall, 2013}.
Nonzero distance alone is compatible with separability. For two qubits,
\(D>1\) is nevertheless a sufficient entanglement criterion; it is not
necessary, and no corresponding multipartite criterion is asserted here.

The chosen marginal-preserving retraction is generally not a trace-norm
nearest-product projection, as also discussed by
\href{https://arxiv.org/abs/1307.3953}{Aaronson et al., 2013}.
For example, take \(\rho=\operatorname{diag}(1/2,0,0,1/2)\).
Then \(\Pi(\rho)=I_4/4\) and \(D(\rho)=1\).
But the product state
\(\eta=\operatorname{diag}(0.7,0.3)\otimes\operatorname{diag}(0.7,0.3)\)
has \(\|\rho-\eta\|_1=0.01+0.21+0.21+0.41=0.84\).
Thus \(D\) measures the residual of this specified retraction, rather than
the infimum over all product states.

\(D=0\) means the state is the product of its own marginals.
\(D>0\) means it is not fully factorized.
A separable mixture can have \(D>0\): for
\[
S=\tfrac12|00\rangle\langle00|+\tfrac12|11\rangle\langle11|,
\]
\(\Pi(S)=I_4/4\) and \(D(S)=1\), despite separability.
Neither \(D\), \(Q\), nor \(R_k\) alone certifies genuine multipartite
entanglement.

A zero initial speed is only a first-order statement.
For \(H=X\otimes I+Z\otimes X\) and \(\rho=|00\rangle\langle00|\),
the initial velocity is tangent, hence \(\nu=0\). But \(H^2=2I\), and
\[
|\psi(t)\rangle
=\cos(\sqrt2t)|00\rangle
-\frac{i\sin(\sqrt2t)}{\sqrt2}(|10\rangle+|01\rangle).
\]
Its two-by-two amplitude determinant is
\(\sin^2(\sqrt2t)/2\), nonzero at sufficiently small \(t>0\).
Thus factorization can fail at second order.

\subsubsection{Theorem 4.4 (Trace-norm polar witness)}\label{theorem-4.4-trace-norm-polar-witness}

For any matrix \(n\), let its thin singular-value decomposition on nonzero
singular directions be \(n=U_r\Sigma_rV_r^\dagger\). Then
\[
W=U_rV_r^\dagger,\qquad
\|W\|_\infty\le1,\qquad
\operatorname{Re}\operatorname{Tr}(W^\dagger n)=\|n\|_1.
\]
For \(n=0\), take \(W=0\).

\textbf{Proof.} \(W\) is a partial isometry, and its pairing with \(n\) is
\(\operatorname{Tr}\Sigma_r=\sum_i s_i\). Trace/operator norm duality
bounds the pairing of any operator-norm contraction with \(n\) by
\(\|n\|_1\). Hence \(W\) is optimal. \(\square\)

This witnesses the norm of a specified residual. It does not imply that
\(W\) annihilates the product tangent space, or that the oblique residual
is the nearest-point distance to that space.

\subsubsection{Counterexample 4.4a (Polar optimality without tangent annihilation)}\label{counterexample-4.4a-polar-optimality-without-tangent-annihilation}

Take
\[
\rho_A=\operatorname{diag}(3/4,1/4),\quad
\rho_B=\operatorname{diag}(1/3,2/3),\quad
n=\operatorname{diag}(1,-1,-1,1).
\]
Both marginals of \(n\) vanish, so \(Pn=0\).
Its polar witness is \(W=n\), with \(\|W\|_\infty=1\) and
\(\operatorname{Tr}(W^\dagger n)=4\).
But the tangent vector
\(Y=\operatorname{diag}(1,-1)\otimes\rho_B\) satisfies
\[
\operatorname{Tr}(W^\dagger Y)=-2/3.
\]
A tangent-annihilating dual would require an additional annihilator
constraint. The polar construction does not supply it.

\subsubsection{4.2 Conditional Duhamel observable calculation}\label{conditional-duhamel-observable-calculation}

For a differentiable approximation \(m(t)\) with the same initial state as
the exact trajectory, define \(r(t)=-i[H,m(t)]-m'(t)\).
If exact propagation is unitary, variation of constants gives
\[
|\operatorname{Tr}(O^\dagger(\rho(t)-m(t)))|
 \le\|O\|_\infty\int_0^t\|r(s)\|_1\,ds.
\]
The software multiplies a \textbf{supplied} residual integral by \(\|O\|_\infty\);
it does not calculate or certify that integral from an initial speed.

\subsubsection{4.3 Robust product defects and observed cochains (PO034-C8)}\label{robust-product-defects-and-observed-cochains-po034-c8}

\textbf{Proposition 4.5.} Let \(\rho,\sigma\) be density operators on the same finite tensor product of \(k\ge1\) factors. Write \(\Pi(\rho)=\bigotimes_{j=1}^k\rho_j\) and \(D(\rho)=\|\rho-\Pi(\rho)\|_1\). Then
\[
\|\Pi(\rho)-\Pi(\sigma)\|_1\le k\|\rho-\sigma\|_1,
\qquad
|D(\rho)-D(\sigma)|\le(k+1)\|\rho-\sigma\|_1.
\]
\textbf{Proof.} Telescope the product difference by replacing one marginal at a time. Every unchanged density factor has trace norm one, so the tensor-product norm identity bounds the result by \(\sum_j\|\rho_j-\sigma_j\|_1\). Contractivity of partial trace on Hermitian inputs bounds each summand by \(\|\rho-\sigma\|_1\). The reverse triangle inequality applied to the two residuals proves the second bound. No optimality of the factor \(k+1\) is claimed. \(\square\)

Suppose a validated density reference \(\sigma\) obeys
\(\|\rho-\sigma\|_1\le\epsilon\), and a computed estimate obeys
\(|\widehat D-D(\sigma)|\le\eta_D\). Then
\[
\max\{0,\widehat D-(k+1)\epsilon-\eta_D\}
\le D(\rho)\le
\widehat D+(k+1)\epsilon+\eta_D.
\]
At \(k=2\), \(\widehat D=1/50\), \(\epsilon=1/150\) and \(\eta_D=0\), the guaranteed lower margin is zero. Reducing the state radius to \(1/300\) raises that margin to \(1/100\). A nonphysical floating-point matrix cannot serve as the density reference without a separately bounded repair to a density operator.

For a declared bounded linear observation \(A\) with
\(\|AX\|\le L\|X\|_1\), the same proof gives
\[
\|A(\rho-\Pi\rho)-A(\sigma-\Pi\sigma)\|
\le L(k+1)\epsilon.
\]
The observation codomain and norm must be fixed. If it is a finite normed cochain space and \(M\) is the declared linear subspace of repairable cochains, the quotient-distance function
\(q(c)=\inf_{m\in M}\|c-m\|\) is 1-Lipschitz: the triangle inequality gives \(q(c)\le\|c-d\|+q(d)\) and the reversed bound. Consequently the same uncertainty radius controls the observed quotient mass. This does not identify the quantum residual with a coboundary; §5's observation map remains a required input. Nor does a positive product defect alone establish entanglement.

The preceding estimate complements the correction-jump budget derived in PO-000 §5.18. A replacement of the approximate state by distance at most \(j_\ell\) consumes that amount in its trace-norm error ledger; the resulting product-defect uncertainty is at most \((k+1)j_\ell\), where \(k\) still denotes the number of tensor factors. Exact admission of a rational Choi matrix and a numerical unitarity diagnostic have different meanings. Neither supplies a bound on an entire numerical trajectory without additional analysis.

The analytic inequalities are written proofs, not new Lean declarations. \texttt{code/\allowbreak{}residual\_\allowbreak{}error\_\allowbreak{}budget.py} and its tests evaluate the resulting scalar intervals with exact fractions. The valid and near-miss records in \texttt{docs/\allowbreak{}residual\_\allowbreak{}error\_\allowbreak{}budget/\allowbreak{}} check supplied bounds only. The trace-norm facts used in the proof are standard; see \href{https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf}{Watrous, Chapters 1--2}.

\subsection{5. From a residual to a cochain}\label{from-a-residual-to-a-cochain}

Let \(K\) be a declared finite simplicial complex, with every face included
and each simplex oriented by increasing vertex order. For each
\(\sigma\in K_p\), declare a coefficient space and a linear observation
\[
\mathcal O_{\sigma,\rho_\sigma}:
\ker P_{\rho_\sigma}\longrightarrow V_\sigma.
\]
For scalar cochains, a concrete choice is a fixed Hermitian operator
\(B_\sigma\) and
\(\mathcal O_\sigma(Z)=\operatorname{Re}\operatorname{Tr}(B_\sigma^\dagger Z)\).
Assign
\(\omega(\sigma)=\mathcal O_\sigma(n_\sigma)\), with a sign change under
orientation reversal. The fixed observation, orientation, carrier, and
coefficient convention are all part of the data.

The residual norm is nonlinear and cannot silently replace this linear
observation map. Independently chosen coefficient spaces also require
restriction/transport maps before a sheaf coboundary can be formed.
The current implementation uses ordinary scalar cochains with constant
coefficients, not a general cellular sheaf.

For these scalar cochains,
\[
(d_p\omega)(v_0,\ldots,v_{p+1})
 =\sum_{i=0}^{p+1}(-1)^i
 \omega(v_0,\ldots,\widehat v_i,\ldots,v_{p+1}),\qquad
d_{p+1}d_p=0.
\]

\subsubsection{Theorem 5.2 (Finite scalar Hodge decomposition)}\label{theorem-5.2-finite-scalar-hodge-decomposition}

Equip the oriented simplex basis with the Euclidean inner product and set
\[
\Delta_p=d_{p-1}d_{p-1}^*+d_p^*d_p.
\]
Then
\[
C^p(K)=\operatorname{im}d_{p-1}
 \mathbin{\oplus^\perp}\operatorname{im}d_p^*
 \mathbin{\oplus^\perp}\ker\Delta_p.
\]
Each cochain has unique \textbf{components} in these three spaces; potentials
\(\alpha,\beta\) in
\(\omega=d_{p-1}\alpha+d_p^*\beta+\gamma\) need not be unique.

\textbf{Proof.} The two image spaces are orthogonal because
\(d_pd_{p-1}=0\). Also,
\[
\langle\gamma,\Delta_p\gamma\rangle
 =\|d_{p-1}^*\gamma\|^2+\|d_p\gamma\|^2.
\]
Thus the kernel is their common orthogonal complement, and the finite
orthogonal direct-sum decomposition follows. Harmonic vectors represent
cohomology classes for this declared complex and coefficient system. \(\square\)

For the hollow triangle with edge order
\((01),(02),(12)\), the cycle cochain is \((1,-1,1)\) and
\(\dim\ker\Delta_1=1\). Filling the triangle gives
\(\Delta_1=3I_3\), so this harmonic space disappears.
Neither result establishes topological entanglement or immunity to product
retraction. Those interpretations need a proved observation/dynamics bridge,
which is not supplied here.

\subsection{6. Graded squares and a separate semigroup defect}\label{graded-squares-and-a-separate-semigroup-defect}

\subsubsection{6.1 A consistent graded-square convention}\label{a-consistent-graded-square-convention}

Declare linear maps of bidegrees \((1,0)\) and \((0,1)\):
\[
d_h^{p,q}:C^{p,q}\to C^{p+1,q},\qquad
d_v^{p,q}:C^{p,q}\to C^{p,q+1}.
\]
Define the square defect by
\[
C^{p,q}=
d_h^{p,q+1}d_v^{p,q}
-d_v^{p+1,q}d_h^{p,q}.
\]
For totalization \(D|_{C^{p,q}}=d_h+(-1)^p d_v\), direct expansion gives
\[
D^2|_{C^{p,q}}
=d_h^2+d_v^2+(-1)^p C^{p,q}.
\]
If \(d_h^2=d_v^2=0\), then \(D^2=(-1)^p C\).
Commuting horizontal and vertical maps yield a double complex and \(D^2=0\).
A nonzero square defect violates that double-complex condition.

The demonstration class alternates identity and zero vertical maps, so
vertical nilpotence really holds; its square defect is zero.
A separate noncommuting square tests the sign with
\(d_h=(1,-1)\), \(d_v^{0,0}=I_2\), and \(d_v^{1,0}=2I_1\), giving
\(C=-(1,-1)\).
These finite matrix constructions have no supplied Lie algebra, non-Abelian
connection, or physical memory law.

\subsubsection{Proposition 6.2 (State-local semigroup defect coefficient)}\label{proposition-6.2-state-local-semigroup-defect-coefficient}

Independently of a cochain complex, let \(\Pi\) be a \(C^2\) retraction on a
finite ambient vector space, let \(A\) be linear, and let \(m\) be a fixed
point of \(\Pi\). Define
\[
P=D\Pi_m,\quad a=Am,\quad v=Pa,\quad n=a-v,\quad
F_t=\Pi\circ e^{tA}|_{\operatorname{im}\Pi}.
\]
The mixed coefficient of
\(F_{s+t}(m)-F_s(F_t(m))\) at \(s=t=0\) is
\[
\mathcal K_{\Pi,A}(m)=PAn+D^2\Pi_m(a,n).
\]

\textbf{Proof.} The mixed derivative of \(F_{s+t}(m)\) is
\(PA^2m+D^2\Pi_m(a,a)\). For \(F_s(F_t(m))\), it is
\(PAv+D^2\Pi_m(v,a)\). Subtract and use symmetry and bilinearity of
the Hessian. \(\square\)

The coefficient is tangent for a genuine retraction.
Differentiating \(\Pi\circ\Pi=\Pi\) twice on \((a,n)\) gives
\[
D^2\Pi_m(Pa,Pn)+P D^2\Pi_m(a,n)=D^2\Pi_m(a,n).
\]
Since \(Pn=0\), the Hessian term is fixed by \(P\), as is \(PAn\).
For the product-of-marginals map on trace-zero directions, every marginal
of \(n\) is zero, so \(D^2\Pi_m(a,n)=0\).

The numerical helper assembles the coefficient from supplied \(P,A,n\) and
a supplied Hessian vector, checks the projector/normal conditions, and
reports whether the result is tangent. It does not verify that an arbitrary
input vector is a genuine Hessian. No equation identifies
\(\mathcal K_{\Pi,A}\) with the graded-square defect \(C\).

\subsection{7. A local protocol scaffold with declared evidence}\label{a-local-protocol-scaffold-with-declared-evidence}

The names Prime -1, 000, 001, and 002 are used here as a local organizing
analogy for primitive difference, declaration, loss accounting, and a stop
policy. These helpers do not implement or formally establish an external
Prime algorithm.

\subsubsection{7.1 Carrier declaration and adapter loss}\label{carrier-declaration-and-adapter-loss}

A carrier records a simplex, its simplicial degree \(p=|\sigma|-1\), a
residual norm, a budget, and identifiers for boundary, observation, and
witness evidence. ``Declaration valid'' means that required metadata is
present; the identifiers do not replay the maps or their proofs.
\(Q\) is a complementary projector, not an automatically supplied quotient
or boundary operator.

To compare face defects with a cell defect, first declare lifts \(E_f\)
into a common operator space:
\[
L_{\rm adapter}=
\left\|Z_\sigma-\sum_f E_fZ_f\right\|_1.
\]
The code accepts the already lifted matrices and checks their shapes.
Subtracting matrices from different Hilbert spaces is undefined.
The scalar difference
\(\bigl|\|Z_\sigma\|_1-\|\sum_fE_fZ_f\|_1\bigr|\) is only a lower bound.
For a single lifted defect \(-Z_\sigma\), that difference is zero while
the actual loss is \(2\|Z_\sigma\|_1\).

\subsubsection{7.2 Stop rules are policies}\label{stop-rules-are-policies}

The helper can stop for zero initial speed, a degree cap, small declared
adapter loss, depleted budget, repeated supplied full-state fingerprint,
or absent witness evidence. A complete declaration is also required.
These decisions do not establish exact future dynamics or certify ascent.
Equal scalar residual norms cannot establish a repeated carrier state.
Passing the policy permits the next check; it grants no authority.

\subsubsection{7.3 Seven-step trace schema}\label{seven-step-trace-schema}

This paper's local sequence is
\[
[E,R,C,\Lambda,D,M,T],
\]
which contains \textbf{seven} labels. It is not claimed to be an eight-letter
DDC alphabet. The labels request state declaration, boundary declaration,
retraction, Laplacian evaluation, evolution, gluing checks, and a receipt.
The scaffold does not perform those numerical operations and always sets
\(\texttt{receipt\_verified}=\texttt{False}\).
It supplies no invented decay factors, harmonic estimates, or ``glued'' status.

\subsection{8. Worked examples and evidence boundaries}\label{worked-examples-and-evidence-boundaries}

\subsubsection{8.1 Three-qubit GHZ-family evolution on a degree-2 simplex}\label{three-qubit-ghz-family-evolution-on-a-degree-2-simplex}

Let \(\rho=|000\rangle\langle000|\),
\(H=gX_1X_2X_3\), and \(g>0\). Then
\[
L=-ig(|111\rangle\langle000|-|000\rangle\langle111|),\quad
PL=0,\quad QL=R_3L=L,\quad \nu=2g.
\]
The exact pure state is
\[
|\psi(t)\rangle=\cos(gt)|000\rangle-i\sin(gt)|111\rangle.
\]
Theorem 4.3 gives
\[
D(t)\ge2gt-54g^2t^2
\quad\text{and}\quad
D(t)\ge gt\quad(0\le t\le1/(54g)).
\]
This Hamiltonian is one full-support term, so every site budget equals
\(g\). Lemma 4.3a then reproduces the leading coefficient \(20g^2\), not
the weaker \(54g^2\) displayed above.
The notebook constructs this analytic state, computes its trace norm
numerically, and compares it with the bound at declared times.
It also computes \(Q\) and \(R_3\) on the two-site counterexample.

The companion figure plots this finite example and the lower bound.
It is not empirical convergence data.

\begin{figure}
\centering
\pandocbounded{\includegraphics[keepaspectratio,alt={Three-qubit analytic-state defect and the proved lower bound for g=1.}]{public_export/fig1_overview.png}}
\caption{Three-qubit analytic-state defect and the proved lower bound for g=1.}
\end{figure}

\subsubsection{8.2 Evidence inventory}\label{evidence-inventory}

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Result
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Evidence in this package
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Limit
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Projector algebra & Theorem 4.1; abstract Lean declarations; numerical tests & Lean assumes trace/embedding identities as structure fields \\
One-site isolation & Theorem 4.2; abstract one-site Lean declarations & No formal proof of all proper-support isolation \\
Highest-order isolation & Proposition 4.2b; numerical regressions & Separate projector, not a formal density-matrix instantiation \\
Short-time bound & Theorem 4.3; analytic-state comparisons & Entire-Hamiltonian norm hypothesis; code uses the weaker coefficient; not mechanized \\
Site-budget refinement & Lemma 4.3a; exact symbolic witness & Global norm remains in the coefficient; closed system; not mechanized \\
Reduced-subsystem bound & Lemma 4.3b; exact symbolic witness & Dilation norm remains; not a general Lindblad theorem; not mechanized \\
Jump trajectory without a finite dilation & Lemma 4.3c; exact scalar witness & One generator only; scalar coefficient 6; not mechanized \\
Finite jump family & Lemma 4.3d; comparison with Lemma 4.3c & Coefficient \(2(1+k^2)G^2\); no Hamiltonian; no site budgets; 10 rather than 6 on Lemma 4.3c; not mechanized \\
Hamiltonian beside jumps & Lemma 4.3e; commuting witness & Coefficient \(2(1+k^2)(g+G)^2\); 40 rather than 6 on the witness; cross term kept; no site budgets; not mechanized \\
Acceleration cross term & Lemma 4.3f; exact product witness & \(\|\rho''(0)\|_1=10>8=4(g^2+G^2)\); defect coefficient unchanged; \(\nu=0\); not mechanized \\
Polar witness & Theorem 4.4; numerical SVD & No automatic tangent-annihilator property \\
Hodge decomposition & Theorem 5.2; scalar incidence matrices & No sheaf or quantum-entanglement bridge \\
Square / semigroup defects & Separate derivations and regression examples & No automatic identification between the two \\
Protocol scaffold & Metadata and policy checks & No executed DDC simulation or authority \\
\end{longtable}

The Lean package is pinned to Lean 4.34.1. Its seven named declarations
establish consequences of the supplied abstract trace/embedding laws.
The axiom report's ``no axioms'' output means no global logical axioms appear
in those declarations; it does \textbf{not} remove their explicit structure
hypotheses. It is a stored report, not a fresh build receipt for this review.
The concrete density-matrix instantiation remains unmechanized.

The Python core uses NumPy floating-point linear algebra. It is not an
exact rational certifier, and there is no Rust implementation in this deposit.

The review receipt records executed tests, notebook execution method,
rendering checks, source identities, and any unavailable release gates.
A direct Python notebook-cell replay is distinct from a native Jupyter
kernel replay. Checksums establish byte identity, not theorem correctness
or publication status.

\subsubsection{8.3 Study route and remaining obligations}\label{study-route-and-remaining-obligations}

Lemma 4.3a is the closed-system site-budget refinement. Lemma 4.3b is
its finite-dilation extension to a reduced subsystem, including the
decoupled case in which the environment Hamiltonian drops out of the
reduced trajectory. Neither lemma removes the global factor \(g\).
Lemma 4.3c is one jump trajectory with no finite autonomous Hermitian dilation.
Its coefficient \(6\) is scalar. Lemma 4.3d gives the coefficient
\(2(1+k^2)G^2\) for a finite family of jumps and no Hamiltonian, where
\(G\) bounds the sum of the squared operator norms of the jumps. On the
Lemma 4.3c data this coefficient equals \(10\) and the half-speed window
is \(1/5\), against \(6\) and \(1/3\). The first-derivative budget \(2G\)
is achieved on that example; the quadratic coefficient is not sharp there.
Neither lemma replaces \(g\) by \(\max_j g_j\). Jump supports do not enter
Lemma 4.3d. Lemma 4.3d does not assert that a general jump trajectory
lacks a finite autonomous Hermitian dilation.
Lemma 4.3e places a Hamiltonian of operator norm at most \(g\) beside
that jump family. The quadratic coefficient is \(2(1+k^2)(g+G)^2\), from
the triangle bound \(\|\mathcal L(X)\|_1\le 2(g+G)\|X\|_1\). The cross
term inside \((g+G)^2\) is not removed. On the commuting witness with
\(g=G=1\) and \(k=2\), the coefficient is \(40\) and the half-speed
window is \(1/20\), against the scalar coefficient \(6\) and the window
\(1/3\). The first-derivative budget \(2(g+G)\) is not achieved there.
Site budgets still do not enter, and the scalar coefficient \(6\) is not
claimed for the family.
Lemma 4.3f is the acceleration witness for that cross term. With
\(g=G=1\), \(\|\rho''(0)\|_1=10\), strictly larger than
\(4(g^2+G^2)=8\) and strictly smaller than \(4(g+G)^2=16\). The orbit
is a product, so \(\nu=0\) and \(D(t)=0\). Substituting \(g^2+G^2\) into
the acceleration estimate is false. Whether the defect coefficient
\(2(1+k^2)(g+G)^2\) can be replaced by \(2(1+k^2)(g^2+G^2)\) through
some other argument is not settled.
Remaining obligations are a concrete Lean matrix model, fresh pinned Lean
replay, native notebook-kernel replay, removal of the global factor from
the quadratic coefficient, a mixed defect coefficient strictly smaller
than \(2(1+k^2)(g+G)^2\) by an argument other than the acceleration
substitution ruled out in Lemma 4.3f, a site-budget form of the jump
bound, a supplied sheaf coefficient system, and any proved observation
map linking quantum residual dynamics to cochain invariants.
These are stated as unfinished work.

\subsection{9. References and related repository material}\label{references-and-related-repository-material}

\begin{enumerate}
\def\labelenumi{\arabic{enumi}.}
\tightlist
\item
  Lim, L.-H. \emph{Hodge Laplacians on graphs}. arXiv:1507.05379 (2015; revised 2019).
  \href{https://arxiv.org/abs/1507.05379}{Primary manuscript}.
  Background for the finite Hodge viewpoint; it does not establish a
  quantum-entanglement interpretation here.
\item
  Haegeman, J., Lubich, C., Oseledets, I., Vandereycken, B., and Verstraete, F.
  \emph{Unifying time evolution and optimization with matrix product states}.
  Physical Review B 94, 165116 (2016).
  \href{https://doi.org/10.1103/PhysRevB.94.165116}{DOI};
  \href{https://arxiv.org/abs/1408.5056}{author preprint}.
  Context for variational tangent-space evolution, not a proof of this
  product-density bound.
\item
  Hall, M. J. W. \emph{Correlation Distance and Bounds for Mutual Information} (2013).
  \href{https://arxiv.org/html/1307.2697v1}{Primary manuscript}.
  Defines the same two-party correlation distance and gives the two-qubit
  sufficient entanglement criterion at distance greater than one.
\item
  Aaronson, B., Lo Franco, R., Compagno, G., and Adesso, G.
  \emph{Hierarchy and dynamics of trace distance correlations}.
  New Journal of Physics 15, 093022 (2013).
  \href{https://arxiv.org/abs/1307.3953}{Primary manuscript}.
  Distinguishes the closest product state from the product of marginals.
\item
  Carroll, J. H. \emph{Projection Obstruction repository series}.
  \href{https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/main/atlas/projection_obstruction}{Repository collection}.
  Related working papers motivate residual/cochain separation and
  projection-memory diagnostics. Their versions and deposition identities
  are not inferred from this package.
\end{enumerate}

\subsection{Supplemental formalization: uncertainty and correction (23 October 2026)}\label{supplemental-formalization-uncertainty-and-correction-23-october-2026}

The standalone supplemental build \texttt{python tools/\allowbreak{}replay\_\allowbreak{}projection\_\allowbreak{}bounds.py -\allowbreak{}-\allowbreak{}mathlib PATH\_\allowbreak{}TO\_\allowbreak{}PREPARED\_\allowbreak{}MATHLIB}
compiles \texttt{lean4/\allowbreak{}ProjectionBounds.lean} with Lean 4.35.0 and replays every named
theorem in \texttt{lean4/\allowbreak{}ProjectionCensus.lean}. The 20-theorem result and exact source
hashes are recorded in \texttt{lean4/\allowbreak{}projection\_\allowbreak{}axiom\_\allowbreak{}census.json}; the text axiom
output is \texttt{lean4/\allowbreak{}projection\_\allowbreak{}axiom\_\allowbreak{}report.txt}. This supplements the existing
census without replacing its historical scope. Dependencies are external and pinned in \texttt{lean4/\allowbreak{}projection\_\allowbreak{}dependencies.json}.
Prepare the compiler and Mathlib cache as described in
\texttt{docs/\allowbreak{}projection\_\allowbreak{}formalization.md}; the replay itself does not download dependencies. Only \texttt{propext}, \texttt{Quot.sound} and \texttt{Classical.choice} are allowed.

\begin{longtable}[]{@{}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}
  >{\raggedright\arraybackslash}p{(\linewidth - 4\tabcolsep) * \real{0.3333}}@{}}
\toprule\noalign{}
\begin{minipage}[b]{\linewidth}\raggedright
Bound
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Lean result
\end{minipage} & \begin{minipage}[b]{\linewidth}\raggedright
Explicit premise retained
\end{minipage} \\
\midrule\noalign{}
\endhead
\bottomrule\noalign{}
\endlastfoot
Robust rate and onset & \texttt{lowerRate\_\allowbreak{}le}, \texttt{uncertain\_\allowbreak{}onset}, \texttt{half\_\allowbreak{}slope\_\allowbreak{}window} & A two-sided rate enclosure and the actual Taylor lower estimate on its horizon \\
Correction deadline & \texttt{correction\_\allowbreak{}window\_\allowbreak{}iff}, \texttt{zero\_\allowbreak{}rate\_\allowbreak{}window}, \texttt{safe\_\allowbreak{}horizon}, \texttt{exhausted\_\allowbreak{}budget} & Positive rate for division; a separate zero-rate branch; independently valid budgets and horizon \\
Actual corrected update & \texttt{corrected\_\allowbreak{}step}, \texttt{accumulated\_\allowbreak{}budget} & A nonexpansive evolution, residual enclosure and correction displacement bound \\
Finite transported jumps & \texttt{transported\_\allowbreak{}jump\_\allowbreak{}bound} & The variation-of-constants identity, an integral bound, and contractive transports \\
Product and observed residual uncertainty & \texttt{factor\_\allowbreak{}replacement\_\allowbreak{}bound}, \texttt{product\_\allowbreak{}residual\_\allowbreak{}uncertainty}, \texttt{product\_\allowbreak{}defect\_\allowbreak{}uncertainty}, \texttt{observed\_\allowbreak{}residual\_\allowbreak{}bound}, \texttt{observed\_\allowbreak{}defect\_\allowbreak{}interval} & A factor-replacement path with each step bounded by the state distance; a declared Lipschitz observation \\
\end{longtable}

The scalar results are over the real numbers. The jump and residual theorems
are over arbitrary normed additive groups, so they apply to a trace-norm
carrier once its physical obligations are proved. In particular, the constant
\(k+1\) is derived by telescoping \(k\) factor replacements and adding the original
state discrepancy. The finite sum of jump norms is derived from the supplied
transported-jump identity. Lean does not construct the continuous propagator,
prove the density-matrix tensor/partial-trace estimates, or certify numerical
integration in this supplement. Those statements remain written analytic
premises. The new bounds do not turn a supplied error radius into an observed
or statistically justified radius.

\end{document}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics_change_log.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics_change_log.md`
- sha256: `0dcf8cd0a6ae69a24d3ced0e96c0fbbb95ba85a88278eec7ada2b009fce2f53c`
- words: 633

```markdown
# PO-034 change log

## 2026-10-11: release-receipt consolidation

The adjacent release-validation JSON now lives in `docs/release_receipt_2026-10-10.json`,
with its bytes preserved. README and provenance links distinguish its historical
archive hashes from the rebuilt package containing it. No manuscript theorem,
Lean source, publication identity or historical execution result changed.

Canonical manuscript package version: 0.1.0 (v0.1). Python example version: 0.1.0.
Authority effect: None.

## 2026-10-10: publication snapshot repair

- Included the six 4.3a--4.3f lemmas added on 2026-10-09 in the rendered
  manuscript, metadata description, and current release envelope.
- Corrected residual singular values, trace-annihilating generator language,
  full declared support in the one-term site-budget specialization, and the
  fixed finite autonomous model in dilation no-go statements.
- Attributed correlation distance and its two-qubit entanglement threshold;
  added a product-state counterexample to nearest-product interpretation.
- Repaired YAML syntax and separated thirteen claims, six written-only lemmas,
  numerical example mappings, and seven retained abstract Lean declarations.
- Rebuilt TeX/PDF and both manifests together with the dated canonical ZIP.
  Validation scope is recorded separately; no fresh Lean, native Jupyter,
  full repository test run, or Zenodo deposit is claimed.

## 2026-10-08: technical preprint v0.1 (0.1.0) remediation

- Corrected Section 2.1 tangent space sentence to specify im(P) as the tangent
  space of the algebraic product manifold and B_0 as ambient variation space.
- Reconciled evidence inventory by removing unbundled small algebra exercise,
  runner, and quiz references across manuscript, ledger, notebook, and review receipt.
- Corrected PDF page count to 10 in review and build receipts.
- Aligned version identity to technical preprint v0.1 (0.1.0) and date to 2026-10-08
  across all metadata, manuscript, README, ledgers, and change log.
- Rebuilt TeX, PDF, and release controls with consistent line endings and hash receipts.

## 2026-10-02: corrected review candidate

- Replaced the unsupported all-proper-support tangent-isolation claim with
  the one-site theorem and an explicit two-body counterexample.
- Added the distinct highest-order projector R_k and its proper-support proof.
- Separated subsystem count k from simplicial degree p=k-1.
- Corrected the full-space derivative via a homogeneous extension and stated
  the positivity boundary for pure-state tangent language.
- Proved the finite Taylor bound using the whole Hamiltonian operator norm,
  with uniform derivative estimates and a sharper intermediate coefficient.
- Removed false implications from nonfactorization to entanglement, from
  zero initial speed to future exactness, and from polar optimality to tangent
  annihilation.
- Limited Hodge theory to scalar constant coefficients; fixed the graded
  square convention and separated its defect from the semigroup coefficient.
- Replaced no-op boundary projection, wrong subset ordering, unchecked
  density inputs, fake nilpotence, scalar-norm loss accounting, numerical
  cycle inference, and automatically verified trace receipts.
- Removed unrequested Landau quiz materials.
- Rewrote the numerical notebook and disclosed direct execution separately
  from native kernel replay.
- Preserved Lean proof terms and the stored report; corrected misleading
  comments and documented conditional abstract scope.
- Reconciled metadata, descriptions, references, and existing licenses.
  Removed unsupported exact Python/Rust certifier claims and placeholder
  or mismatched bibliographic identifiers.
- Rebuilt the manuscript TeX/PDF, figure, manifests, and deterministic archive.
  Publication readiness still requires the unavailable fresh replay gates.

## Earlier 1.0.0 candidate (2026-10-01)

The repository previously labeled this package released and claimed broad
formal/numerical certification. Several of those claims were invalid or
unsupported, as described above. The stored axiom report and original
version identity are retained as historical artifacts. This change log
does not attest to a Zenodo deposit or mint a new publication.

## 0.2.0 — 2026-10-23

Added residual uncertainty, explicit correction allowances and exact scalar budget witnesses. The new analytic statements retain their stated physical and enclosure assumptions. See `docs/residual_error_budget/claim.md` for the claim-to-evidence boundary.

## 23 October 2026 — formal uncertainty and correction bounds

Added 20 real/normed Lean theorems, a clean supplemental census replay, offline pinned Mathlib dependencies, and explicit physical-premise mappings. Updated manuscript, claim ledger and standalone verification. Existing proof roots and historical censuses remain separately identified.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/MANIFEST.sha256`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/MANIFEST.sha256`
- sha256: `89be29401cfefdb918fd2a742d66322ecb6e3a32714dc5171d3498436953234a`
- words: 196

```text
04f326dad06cd1f0676fd4a90ba907754d8b877590d0979b0ebe84b9438edad9  .zenodo.json
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
8935d51148dc104f7d3f08bdc5ec9c6b4095f36a72fbe59caa3a94a7b87a26e3  README.md
a94769443ebb7a1e28cb677658a1569dd2448fc522e4c15bbaca446a71eb4011  claim_ledger.md
7303024f9f367cce9687bba72652e9751d9d43f849244618877ec9b21da601ef  claim_ledger.yaml
374baa62e55e7519d20a45ab5acd54a28b174c3eade2e1f658ef155636c42d34  code/coda_higher_cell/__init__.py
161a300c187f6dd39a052f4c992e33a91ea1a27c57437cb3962da85b323fbca5  code/coda_higher_cell/_validation.py
f3d7fe71757eeee858c621dfc5952ab18366ebed63ae06f402721eca918c2b3e  code/coda_higher_cell/bicomplex_ddc.py
c3c02e0ace2f209d804fd455e040b1f1aef5e1507940994e2215aa21479397ac  code/coda_higher_cell/cochain_holonomy_bridge.py
a0b8fe63001b42b2c69de74168a97e3a5798caa09f34794a34d447cdb901298c  code/coda_higher_cell/defect_bounds.py
3870ba4f816316295814062c9ca328a27a0e4b5259fbe89018f210754d792ad2  code/coda_higher_cell/k_cell_retraction.py
9919677b38b7c23ffdff6f6ea7a9637cfc540868319cb644bbb4fd02b70ff5e2  code/coda_higher_cell/prime_triad_bridge.py
161dc0d0a69e627be7344aab9f518435c7396c8a52fad55c01ae39bb325fc556  code/coda_higher_cell/simplicial_complex.py
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
215b89a1d0e3c03e07f913c8391ddd983913fa48fe6189cdc64e6f0a54023d02  code/generate_figures.py
5157ef8fdd8e083e51745a1391a516bfd92d7939658c5013132aeeff0e8e68d0  code/pyproject.toml
e94b725e4c21eef45b52c1b77df24575ae62caa3e00efd6f413faa67f312db84  code/residual_error_budget.contract.score.yaml
7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0  code/residual_error_budget.py
2ba9a9193b54bb91d365e38bc2a7cd90187f8ce20b92941f814bf89d3a2a61fd  code/tests/test_bicomplex_and_prime_triad.py
1457858d84070ed939a1d69ce789a68ff1c7b37fbd2ed489dba36f0bb70e3d45  code/tests/test_claim_evidence.contract.score.yaml
dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879  code/tests/test_claim_evidence.py
11ca21e6adfa34cc89a8b5214b70ceb7fb598bd2de5fae4b9920212ef829b1e2  code/tests/test_defect_bounds.py
5890d72339917f2610f51d7f0cd9babf7db766032904bc55890173e273cd4b3c  code/tests/test_holonomy_defect_bridge.py
5b433c7fbc58ca2337d0369d22eda43418657160fddbeb64ca475d2a9ed29ed9  code/tests/test_k_cell_retraction.py
c3abae346a68ad3df3172b52e7d370d42f21ba71ab77637c37c36d29072f10e2  code/tests/test_projection_replay.contract.score.yaml
317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8  code/tests/test_projection_replay.py
4d6e0f18b0b868945a6482c875d5b4ad30331621230ffeddc64abc3d5061d67b  code/tests/test_release_contract.contract.score.yaml
8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4  code/tests/test_release_contract.py
6a2c9241d63f1cb7a192a585625be8af11386c6998270029571ad4a10b79cc6e  code/tests/test_residual_error_budget.contract.score.yaml
4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e  code/tests/test_residual_error_budget.py
3b506bf31f949e36765535a0de684e7fa2fbfc9953c47f8152c5aadac8d904e9  code/tests/test_simplicial_laplacian.py
a6a8abf338375d9000dff6938df46f7862ccc7ed028f11911f5e280c2e322fd2  code/uv.contract.score.yaml
fd96f963b43abc04cd93b9c99ca637dc80c7def8919fbbddcd639e0b67ec8898  code/uv.lock
21b2640115eadbf4b6ddcded6d115657e0ae054b90717f42f4fb282c61c23166  docs/descriptions.md
273b5271d2f1bd24d5273d6e5f34e071cc8ada025c805c0b2974df37350cfec7  docs/pdf_build_receipt.md
d8433ceb935ad29ab8799accb7cb3e4f14e80063d3e4b111c5474f860441b780  docs/pdf_build_receipt_2026-10-10.md
2ebf67307f7f27fd61642503bfe6ff3e0f6aa24ce13cbe4371572367831072e9  docs/projection_formalization.md
225bb88d968479d12b708ff24b71bfcb9b123a9e6ef45ddbeb46157e7e4feaf9  docs/projection_formalization_ledger.json
9afb5aa6934739652aa908136ad103fd1ab9988ab3f3631f4bb77a1ec63b5e9f  docs/publication_revision_receipt.md
877bed67ddfcca6caa8a07dd66c6825b241a198ed359ff659ddf4328c529a3b0  docs/references.md
fbfd747dd0cd7c6d680103f1f6b60e94baf58c13f85e83ce3ce42d00d3b6350d  docs/release_receipt_2026-10-10.json
849f9e3ccac742a0c748ed657848eb26db2be474b493cd4e33036234cf6ebd99  docs/residual_error_budget/checker.contract.score.yaml
6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89  docs/residual_error_budget/checker.py
95dbb789aeeaca0e42ce67434bcef719704889bae6a13393e8ced2dae43ffbbb  docs/residual_error_budget/checker_output.json
6e8d38581ea1ebc96b2d81123ae9f357082b1ba1cb171958d5ffbf579d7c7db6  docs/residual_error_budget/claim.md
dcdf9f622c24f815023b4017fc1d51fa22fc76d4927e1919833568979b42f6f6  docs/residual_error_budget/claim_ledger.json
e634a070208e05c73596836583041dfbdaa157972dd375d6d7c995d8736ae644  docs/residual_error_budget/input.yaml
337a45008b0014eb2bdadb554c6edb2c40f72080cd98c77d08c2edacbf282b7a  docs/residual_error_budget/verification.json
4d6d627e08277e08bc0c0750601fca3e8fbb8e163196cbeb6a609e77dd2d779a  docs/residual_error_budget/verification.txt
5f03ddd23e98e1b26140e2f6b4bd7d01078031dca17e9c35559a7429f716d222  docs/residual_error_budget/witness_near_miss.json
f48e687ca21f1693345e9eb5f9635cb71db91e6398dbf38d2cc7adc0676ef9b6  docs/residual_error_budget/witness_valid.json
408db5adba8c78f25a6cdb0f96737eae4cdcca8c234cedc14535cf91aa3eeb48  docs/review_2026_11_05.md
e6573780491351d0ca99a7bfa8fdd74d50e047c9c2511327ee8bfbf7c0af9835  docs/review_receipt.md
bd152a54bc44887280527130e240caa05090457d00996ca122b67bca3cd6d4af  higher_cell_cochain_projection_and_retraction_dynamics.md
79b5aa413fb08d744350c3e306cff0e4df86d5aef959276097e34535019bfc6f  higher_cell_cochain_projection_and_retraction_dynamics.pdf
9a5593c36f3eb17d6d5e2e93dfbafe4f61b9939ff23b8f25f031ccac367a0724  higher_cell_cochain_projection_and_retraction_dynamics.tex
0dcf8cd0a6ae69a24d3ced0e96c0fbbb95ba85a88278eec7ada2b009fce2f53c  higher_cell_cochain_projection_and_retraction_dynamics_change_log.md
a94769443ebb7a1e28cb677658a1569dd2448fc522e4c15bbaca446a71eb4011  higher_cell_cochain_projection_and_retraction_dynamics_claim_ledger.md
a91be02c3bcef924f26ee02479d1031859046648d0972e8c3003934189129cc9  jupyter_notebooks/034_higher_cell_projection_demo.ipynb
8235056adab2654177c6e7af6219adcd375ced9cfa373c6842c7ced70ac419d7  lean4/AXIOM_CENSUS_INDEX.md
d98fcfb9560c744d11db675bf417b891d932a37018ff4d74a58d859d1442e61d  lean4/Census.lean
0729a50443d03446faa1969e956df84d2e2df0da7680fd6567fd949588cc6070  lean4/HigherCell.lean
eb0244865fef6931efc446224082aacdc48fb5d30e7664dbdc79e03c6543afe6  lean4/HigherCell/AxiomAudit.lean
9b94f5c269c5104a87fead1700c9d492615b73a1e71d0e92217becf9ef9d1777  lean4/HigherCell/Core.lean
e227bd726f269a3aa9dd3348e62ac01ece8ae9b267456d7b23e2b5b828780759  lean4/HigherCell/Theorem41_Idempotence.lean
8a450e9903a80ea1123e72264cfe2a7f84dca75b8ab6e18d8812077c8fc7e575  lean4/HigherCell/Theorem42_Isolation.lean
aabc0ed20bb37f9c319a3f4ce37af28b6cb86447cdae7b009119d8469ae8ce13  lean4/ProjectionBounds.contract.score.yaml
ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102  lean4/ProjectionBounds.lean
9bfbce9db7167b866adc4ba7e2203ea860bc05e5862525b59165690d88572a42  lean4/ProjectionCensus.contract.score.yaml
fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081  lean4/ProjectionCensus.lean
925b7ff6f586829f2f9e46d309ed8877dafbfed739a41d9edcd076fbaeb38b7e  lean4/README.md
d15f5b16cd005523e746a0630699d8a2df1b8017cdf1629e420cf251df9a2b14  lean4/axiom_report.txt
8eaf499cfe5631ca624de8278e2f61d39eb4c745dca36c89bb632991299fbb3f  lean4/evidence_scope.json
3e88d83a0258ed479b26b15d2d66265d6893070eb6cbf9eb973999ada95d841a  lean4/lake-manifest.json
e3e423219855f2dd4b22d75b3029506e2b8d7edbb226442d72701e22cbea360d  lean4/lakefile.contract.score.yaml
5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
abd5bc4c118517efade0a06f216c579a672f4610058d2ae328f53e1392d0f477  lean4/projection_axiom_census.json
f5ebbf80109d048ed17eb03a646adc7966ec42f5bbd3ecfd5cb0478d2003e7c8  lean4/projection_axiom_report.txt
db07a49f4dd32d12b05fb798578812c8013404c2a7c222e68aead17bd8c2711a  lean4/projection_dependencies.json
a7acfc14966f9e6c1b6405180d55be424c086e6e5a67e1f537ed85e9f820f083  public_export/fig1_overview.png
c4f3f9cac6af13e9d3a426f9945b5c39e0c357a878815ed430b097d081184bbb  scripts/build_deposit_zip.py
d6fefb489c012ed7b6fc3ad33036dcc0017a0b0b6bc8394b1b1a1d999c910de0  scripts/build_paper_artifacts.contract.score.yaml
bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094  scripts/build_paper_artifacts.py
ae77eaa9f3223d04146d1950c510251806e973205196e07f1873aede5a3c048b  scripts/latex_inline_code.lua
0aa7eccee7c625b6ac82dcb2798f0275f6309d758a8a80faf4976268ea03c810  scripts/obstruction-preamble.tex
c4f3f9cac6af13e9d3a426f9945b5c39e0c357a878815ed430b097d081184bbb  scripts/regen_sha256sums.py
33d1853779fbe542a1782212ba100bb23d0b8d6c0bcbef048031d2532be995fc  scripts/replay_notebook.py
cfb5bb4be56983acbaf1db66c5e6f044e4bac36b2b6f7df415590b5e143bfe7a  tools/rebuild_release.contract.score.yaml
1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498  tools/rebuild_release.py
19b206c5daffb8e3f0abe44056d595684c2d85ebbbad167382575f78e415655b  tools/replay_lean_axiom_census.contract.score.yaml
a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e  tools/replay_lean_axiom_census.py
b7ba9d86cfa870d5bb560efe4b73a722512f942239387cce34af71d6f7c68dcc  tools/replay_projection_bounds.contract.score.yaml
49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597  tools/replay_projection_bounds.py
ac69e25ba46bf05b40a2bfd0b946a65ab18e5828674fc4d3ea5957d27a622800  verify_deposit.contract.score.yaml
0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b  verify_deposit.py
04f326dad06cd1f0676fd4a90ba907754d8b877590d0979b0ebe84b9438edad9  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/README.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/README.md`
- sha256: `8935d51148dc104f7d3f08bdc5ec9c6b4095f36a72fbe59caa3a94a7b87a26e3`
- words: 574

```markdown
# PO-034: Higher-Cell Product Retractions, Simplicial Cochains, and Finite Retraction Dynamics

Technical preprint **v0.3 (0.3.0)**, dated 2026-10-23. First publication
candidate; deposition not verified.
The Python example package is version 0.3.0.

The principal correction distinguishes the product-state complement Q from
the highest-order component projector R_k. A two-site interaction inside a
three-site cell can have QL=L while R_3 L=0.

- [Manuscript](higher_cell_cochain_projection_and_retraction_dynamics.md)
- [PDF](higher_cell_cochain_projection_and_retraction_dynamics.pdf)
- [Claim ledger](claim_ledger.md) and machine-readable [ledger](claim_ledger.yaml)
- [Notebook](jupyter_notebooks/034_higher_cell_projection_demo.ipynb)
- [Formal evidence scope](lean4/README.md)
- [Review receipt](docs/review_receipt.md)
- [Historical release validation, 2026-10-10](docs/release_receipt_2026-10-10.json)

The formerly adjacent JSON release receipt is now kept with this paper. Its
bytes and recorded hashes are unchanged: it describes the 2026-10-10 archive,
not the rebuilt archive containing this receipt. Its 74 focused tests, static
Lean census and direct notebook replay are historical results; fresh pinned
Lean and native Jupyter execution were explicitly excluded. Git history
preserves the earlier archive identified by that receipt.

The ledger contains fourteen claims, including seven written-only results.
Its seven stored Lean targets cover conditional abstract projector identities.

The finite Taylor bound uses the operator norm of the **whole Hamiltonian**.
The polar witness certifies a residual norm, without an automatic tangent
annihilator property. Hodge calculations use scalar constant coefficients.
The seven-step protocol helper is an unevaluated schema.

## Reproduce the numerical review

From this package directory, using Python 3.12 and uv:

~~~bash
uv sync --project code --frozen --extra dev --extra notebooks
uv run --project code python -m pytest code/tests -q
uv run --project code python scripts/replay_notebook.py --direct
uv run --project code python verify_deposit.py --review
~~~

For integrity and evidence mappings without executing tests, use
`python verify_deposit.py --integrity-only --archive /absolute/path/to/release.zip`.
The selected ZIP is checked byte for byte against the current payload.

The review mode checks integrity, claim mappings, numerical tests,
direct notebook replay, and the static Lean census. It does not
claim fresh Lean compilation or native Jupyter execution.

For the complete replay gate, omit --review. This attempts a pinned Lean
build and native notebook replay and fails if either is unavailable.
The notebook driver creates a temporary kernel specification for the active
Python interpreter.

## Rebuild the artifacts and archive

~~~bash
uv run --project code python code/generate_figures.py
python scripts/build_paper_artifacts.py
python tools/rebuild_release.py
python tools/rebuild_release.py --check
~~~

Pandoc and XeLaTeX are required for the paper. All PDF pages must be rendered
and inspected after substantive edits. The build rejects overfull boxes and
missing characters. All release scripts use one manifest/archive contract.

Checksums and ZIP validation establish byte identity. They do not demonstrate
mathematical claims, confirm Zenodo publication, or grant authority.

Manuscript, figures, and prose: CC-BY-4.0 (LICENSE).
Code, Lean sources, notebooks, and tooling: PolyForm Noncommercial 1.0.0
(LICENSE-CODE). License files are unchanged.

## 0.3.0 — 2026-10-23

Added residual uncertainty, explicit correction allowances and exact scalar budget witnesses. The new analytic statements retain their stated physical and enclosure assumptions. See `docs/residual_error_budget/claim.md` for the claim-to-evidence boundary.

The October 23 test receipt in `docs/residual_error_budget/verification.json` describes that historical source state. Current review evidence is recorded in `docs/review_2026_11_05.md`. New continuous analysis is proved in the manuscript; exact scalar tests check the supplied budget assumptions.

## New formal bounds

Run `python tools/replay_projection_bounds.py --mathlib PATH_TO_PREPARED_MATHLIB` for the fresh 20-theorem supplemental census. See `docs/projection_formalization.md` for premises and `lean4/AXIOM_CENSUS_INDEX.md` for the complete census index. The normal verification command includes this replay.

For an extracted ZIP without the outer archive beside it, run `python verify_deposit.py --extracted`. This verifies all payload hashes and full replays, and explicitly makes no outer-ZIP check. Use `--archive PATH` to bind the outer archive as well.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/SHA256SUMS`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/SHA256SUMS`
- sha256: `5fe50ae1246bcb862a5bc8994d2d1df61f86db4737b28daf52ba6e4ffbd0854d`
- words: 198

```text
04f326dad06cd1f0676fd4a90ba907754d8b877590d0979b0ebe84b9438edad9  .zenodo.json
9e5f1b3c610b9c2da5c313bf81d577a7d1acec686bdb0384edefa6df0f90cd94  LICENSE
fdc1b580085fb2812b93559cd3d5568149dc027d2616b6c636eaee6126a82bb4  LICENSE-CODE
89be29401cfefdb918fd2a742d66322ecb6e3a32714dc5171d3498436953234a  MANIFEST.sha256
8935d51148dc104f7d3f08bdc5ec9c6b4095f36a72fbe59caa3a94a7b87a26e3  README.md
a94769443ebb7a1e28cb677658a1569dd2448fc522e4c15bbaca446a71eb4011  claim_ledger.md
7303024f9f367cce9687bba72652e9751d9d43f849244618877ec9b21da601ef  claim_ledger.yaml
374baa62e55e7519d20a45ab5acd54a28b174c3eade2e1f658ef155636c42d34  code/coda_higher_cell/__init__.py
161a300c187f6dd39a052f4c992e33a91ea1a27c57437cb3962da85b323fbca5  code/coda_higher_cell/_validation.py
f3d7fe71757eeee858c621dfc5952ab18366ebed63ae06f402721eca918c2b3e  code/coda_higher_cell/bicomplex_ddc.py
c3c02e0ace2f209d804fd455e040b1f1aef5e1507940994e2215aa21479397ac  code/coda_higher_cell/cochain_holonomy_bridge.py
a0b8fe63001b42b2c69de74168a97e3a5798caa09f34794a34d447cdb901298c  code/coda_higher_cell/defect_bounds.py
3870ba4f816316295814062c9ca328a27a0e4b5259fbe89018f210754d792ad2  code/coda_higher_cell/k_cell_retraction.py
9919677b38b7c23ffdff6f6ea7a9637cfc540868319cb644bbb4fd02b70ff5e2  code/coda_higher_cell/prime_triad_bridge.py
161dc0d0a69e627be7344aab9f518435c7396c8a52fad55c01ae39bb325fc556  code/coda_higher_cell/simplicial_complex.py
c109aca88bc747b8578442a644adbdb6378a2bf8f42a95c14840535494898892  code/deposit_paths.py
215b89a1d0e3c03e07f913c8391ddd983913fa48fe6189cdc64e6f0a54023d02  code/generate_figures.py
5157ef8fdd8e083e51745a1391a516bfd92d7939658c5013132aeeff0e8e68d0  code/pyproject.toml
e94b725e4c21eef45b52c1b77df24575ae62caa3e00efd6f413faa67f312db84  code/residual_error_budget.contract.score.yaml
7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0  code/residual_error_budget.py
2ba9a9193b54bb91d365e38bc2a7cd90187f8ce20b92941f814bf89d3a2a61fd  code/tests/test_bicomplex_and_prime_triad.py
1457858d84070ed939a1d69ce789a68ff1c7b37fbd2ed489dba36f0bb70e3d45  code/tests/test_claim_evidence.contract.score.yaml
dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879  code/tests/test_claim_evidence.py
11ca21e6adfa34cc89a8b5214b70ceb7fb598bd2de5fae4b9920212ef829b1e2  code/tests/test_defect_bounds.py
5890d72339917f2610f51d7f0cd9babf7db766032904bc55890173e273cd4b3c  code/tests/test_holonomy_defect_bridge.py
5b433c7fbc58ca2337d0369d22eda43418657160fddbeb64ca475d2a9ed29ed9  code/tests/test_k_cell_retraction.py
c3abae346a68ad3df3172b52e7d370d42f21ba71ab77637c37c36d29072f10e2  code/tests/test_projection_replay.contract.score.yaml
317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8  code/tests/test_projection_replay.py
4d6e0f18b0b868945a6482c875d5b4ad30331621230ffeddc64abc3d5061d67b  code/tests/test_release_contract.contract.score.yaml
8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4  code/tests/test_release_contract.py
6a2c9241d63f1cb7a192a585625be8af11386c6998270029571ad4a10b79cc6e  code/tests/test_residual_error_budget.contract.score.yaml
4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e  code/tests/test_residual_error_budget.py
3b506bf31f949e36765535a0de684e7fa2fbfc9953c47f8152c5aadac8d904e9  code/tests/test_simplicial_laplacian.py
a6a8abf338375d9000dff6938df46f7862ccc7ed028f11911f5e280c2e322fd2  code/uv.contract.score.yaml
fd96f963b43abc04cd93b9c99ca637dc80c7def8919fbbddcd639e0b67ec8898  code/uv.lock
21b2640115eadbf4b6ddcded6d115657e0ae054b90717f42f4fb282c61c23166  docs/descriptions.md
273b5271d2f1bd24d5273d6e5f34e071cc8ada025c805c0b2974df37350cfec7  docs/pdf_build_receipt.md
d8433ceb935ad29ab8799accb7cb3e4f14e80063d3e4b111c5474f860441b780  docs/pdf_build_receipt_2026-10-10.md
2ebf67307f7f27fd61642503bfe6ff3e0f6aa24ce13cbe4371572367831072e9  docs/projection_formalization.md
225bb88d968479d12b708ff24b71bfcb9b123a9e6ef45ddbeb46157e7e4feaf9  docs/projection_formalization_ledger.json
9afb5aa6934739652aa908136ad103fd1ab9988ab3f3631f4bb77a1ec63b5e9f  docs/publication_revision_receipt.md
877bed67ddfcca6caa8a07dd66c6825b241a198ed359ff659ddf4328c529a3b0  docs/references.md
fbfd747dd0cd7c6d680103f1f6b60e94baf58c13f85e83ce3ce42d00d3b6350d  docs/release_receipt_2026-10-10.json
849f9e3ccac742a0c748ed657848eb26db2be474b493cd4e33036234cf6ebd99  docs/residual_error_budget/checker.contract.score.yaml
6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89  docs/residual_error_budget/checker.py
95dbb789aeeaca0e42ce67434bcef719704889bae6a13393e8ced2dae43ffbbb  docs/residual_error_budget/checker_output.json
6e8d38581ea1ebc96b2d81123ae9f357082b1ba1cb171958d5ffbf579d7c7db6  docs/residual_error_budget/claim.md
dcdf9f622c24f815023b4017fc1d51fa22fc76d4927e1919833568979b42f6f6  docs/residual_error_budget/claim_ledger.json
e634a070208e05c73596836583041dfbdaa157972dd375d6d7c995d8736ae644  docs/residual_error_budget/input.yaml
337a45008b0014eb2bdadb554c6edb2c40f72080cd98c77d08c2edacbf282b7a  docs/residual_error_budget/verification.json
4d6d627e08277e08bc0c0750601fca3e8fbb8e163196cbeb6a609e77dd2d779a  docs/residual_error_budget/verification.txt
5f03ddd23e98e1b26140e2f6b4bd7d01078031dca17e9c35559a7429f716d222  docs/residual_error_budget/witness_near_miss.json
f48e687ca21f1693345e9eb5f9635cb71db91e6398dbf38d2cc7adc0676ef9b6  docs/residual_error_budget/witness_valid.json
408db5adba8c78f25a6cdb0f96737eae4cdcca8c234cedc14535cf91aa3eeb48  docs/review_2026_11_05.md
e6573780491351d0ca99a7bfa8fdd74d50e047c9c2511327ee8bfbf7c0af9835  docs/review_receipt.md
bd152a54bc44887280527130e240caa05090457d00996ca122b67bca3cd6d4af  higher_cell_cochain_projection_and_retraction_dynamics.md
79b5aa413fb08d744350c3e306cff0e4df86d5aef959276097e34535019bfc6f  higher_cell_cochain_projection_and_retraction_dynamics.pdf
9a5593c36f3eb17d6d5e2e93dfbafe4f61b9939ff23b8f25f031ccac367a0724  higher_cell_cochain_projection_and_retraction_dynamics.tex
0dcf8cd0a6ae69a24d3ced0e96c0fbbb95ba85a88278eec7ada2b009fce2f53c  higher_cell_cochain_projection_and_retraction_dynamics_change_log.md
a94769443ebb7a1e28cb677658a1569dd2448fc522e4c15bbaca446a71eb4011  higher_cell_cochain_projection_and_retraction_dynamics_claim_ledger.md
a91be02c3bcef924f26ee02479d1031859046648d0972e8c3003934189129cc9  jupyter_notebooks/034_higher_cell_projection_demo.ipynb
8235056adab2654177c6e7af6219adcd375ced9cfa373c6842c7ced70ac419d7  lean4/AXIOM_CENSUS_INDEX.md
d98fcfb9560c744d11db675bf417b891d932a37018ff4d74a58d859d1442e61d  lean4/Census.lean
0729a50443d03446faa1969e956df84d2e2df0da7680fd6567fd949588cc6070  lean4/HigherCell.lean
eb0244865fef6931efc446224082aacdc48fb5d30e7664dbdc79e03c6543afe6  lean4/HigherCell/AxiomAudit.lean
9b94f5c269c5104a87fead1700c9d492615b73a1e71d0e92217becf9ef9d1777  lean4/HigherCell/Core.lean
e227bd726f269a3aa9dd3348e62ac01ece8ae9b267456d7b23e2b5b828780759  lean4/HigherCell/Theorem41_Idempotence.lean
8a450e9903a80ea1123e72264cfe2a7f84dca75b8ab6e18d8812077c8fc7e575  lean4/HigherCell/Theorem42_Isolation.lean
aabc0ed20bb37f9c319a3f4ce37af28b6cb86447cdae7b009119d8469ae8ce13  lean4/ProjectionBounds.contract.score.yaml
ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102  lean4/ProjectionBounds.lean
9bfbce9db7167b866adc4ba7e2203ea860bc05e5862525b59165690d88572a42  lean4/ProjectionCensus.contract.score.yaml
fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081  lean4/ProjectionCensus.lean
925b7ff6f586829f2f9e46d309ed8877dafbfed739a41d9edcd076fbaeb38b7e  lean4/README.md
d15f5b16cd005523e746a0630699d8a2df1b8017cdf1629e420cf251df9a2b14  lean4/axiom_report.txt
8eaf499cfe5631ca624de8278e2f61d39eb4c745dca36c89bb632991299fbb3f  lean4/evidence_scope.json
3e88d83a0258ed479b26b15d2d66265d6893070eb6cbf9eb973999ada95d841a  lean4/lake-manifest.json
e3e423219855f2dd4b22d75b3029506e2b8d7edbb226442d72701e22cbea360d  lean4/lakefile.contract.score.yaml
5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083  lean4/lakefile.lean
ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c  lean4/lean-toolchain
abd5bc4c118517efade0a06f216c579a672f4610058d2ae328f53e1392d0f477  lean4/projection_axiom_census.json
f5ebbf80109d048ed17eb03a646adc7966ec42f5bbd3ecfd5cb0478d2003e7c8  lean4/projection_axiom_report.txt
db07a49f4dd32d12b05fb798578812c8013404c2a7c222e68aead17bd8c2711a  lean4/projection_dependencies.json
a7acfc14966f9e6c1b6405180d55be424c086e6e5a67e1f537ed85e9f820f083  public_export/fig1_overview.png
c4f3f9cac6af13e9d3a426f9945b5c39e0c357a878815ed430b097d081184bbb  scripts/build_deposit_zip.py
d6fefb489c012ed7b6fc3ad33036dcc0017a0b0b6bc8394b1b1a1d999c910de0  scripts/build_paper_artifacts.contract.score.yaml
bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094  scripts/build_paper_artifacts.py
ae77eaa9f3223d04146d1950c510251806e973205196e07f1873aede5a3c048b  scripts/latex_inline_code.lua
0aa7eccee7c625b6ac82dcb2798f0275f6309d758a8a80faf4976268ea03c810  scripts/obstruction-preamble.tex
c4f3f9cac6af13e9d3a426f9945b5c39e0c357a878815ed430b097d081184bbb  scripts/regen_sha256sums.py
33d1853779fbe542a1782212ba100bb23d0b8d6c0bcbef048031d2532be995fc  scripts/replay_notebook.py
cfb5bb4be56983acbaf1db66c5e6f044e4bac36b2b6f7df415590b5e143bfe7a  tools/rebuild_release.contract.score.yaml
1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498  tools/rebuild_release.py
19b206c5daffb8e3f0abe44056d595684c2d85ebbbad167382575f78e415655b  tools/replay_lean_axiom_census.contract.score.yaml
a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e  tools/replay_lean_axiom_census.py
b7ba9d86cfa870d5bb560efe4b73a722512f942239387cce34af71d6f7c68dcc  tools/replay_projection_bounds.contract.score.yaml
49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597  tools/replay_projection_bounds.py
ac69e25ba46bf05b40a2bfd0b946a65ab18e5828674fc4d3ea5957d27a622800  verify_deposit.contract.score.yaml
0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b  verify_deposit.py
04f326dad06cd1f0676fd4a90ba907754d8b877590d0979b0ebe84b9438edad9  zenodo_metadata.json

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.contract.score.yaml`
- sha256: `ac69e25ba46bf05b40a2bfd0b946a65ab18e5828674fc4d3ea5957d27a622800`
- words: 584

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py",
      "language": "Python",
      "sha256": "0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Verify PO-034 integrity and evidence mappings, with explicit replay modes.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "f212c67e8c432e87c66a9d08ccf5a482932f93312921659af4fe2dfa7fe73084",
  "current_scoring": "7c635f9ecc072a2c0a8aa1232a31f0b808a3d95f1e9e236ab2961e2a079fc465",
  "contract_history": [
    {
      "sha256": "f212c67e8c432e87c66a9d08ccf5a482932f93312921659af4fe2dfa7fe73084",
      "bytes": 1023,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py",
          "language": "Python",
          "sha256": "0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Verify PO-034 integrity and evidence mappings, with explicit replay modes.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Verify PO-034 integrity and evidence mappings, with explicit replay modes.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "7c635f9ecc072a2c0a8aa1232a31f0b808a3d95f1e9e236ab2961e2a079fc465",
      "bytes": 1170,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py",
          "language": "Python",
          "sha256": "0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b"
        },
        "profile": "Non-Numeric",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:14:56.006224+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"0260d316d5626a76f2a38030235d13fa6495e9e2cfaad405dc2292ed36244e9b\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:56.006224+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.contract.yaml": "f212c67e8c432e87c66a9d08ccf5a482932f93312921659af4fe2dfa7fe73084",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/verify_deposit.scoring.yaml": "7c635f9ecc072a2c0a8aa1232a31f0b808a3d95f1e9e236ab2961e2a079fc465"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/pyproject.toml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/pyproject.toml`
- sha256: `5157ef8fdd8e083e51745a1391a516bfd92d7939658c5013132aeeff0e8e68d0`
- words: 101

```text
[build-system]
requires = ["setuptools>=77"]
build-backend = "setuptools.build_meta"

[project]
name = "coda_higher_cell"
version = "0.3.0"
description = "Finite product-state residuals, simplicial cochains, and retraction examples"
readme = {text = "PO-034 numerical examples; manuscript package version 0.3.0", content-type = "text/plain"}
license = "PolyForm-Noncommercial-1.0.0"
authors = [{name = "Jeremy H. Carroll"}]
requires-python = ">=3.12"
dependencies = ["numpy>=1.24", "pyyaml>=6"]

[project.optional-dependencies]
dev = ["pytest>=7", "pytest-cov>=4", "ruff>=0.14", "mypy==1.19.1", "types-PyYAML>=6"]
notebooks = ["nbclient>=0.10", "nbformat>=5", "ipykernel>=6", "matplotlib>=3.8"]

[tool.setuptools.packages.find]
where = ["."]
include = ["coda_higher_cell*"]

[tool.pytest.ini_options]
testpaths = ["tests"]
pythonpath = ["."]
addopts = "-ra"

[tool.ruff]
line-length = 100
target-version = "py312"

[tool.ruff.lint]
select = ["E4", "E7", "E9", "F", "I"]

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.contract.score.yaml`
- sha256: `e94b725e4c21eef45b52c1b77df24575ae62caa3e00efd6f413faa67f312db84`
- words: 587

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py",
      "language": "Python",
      "sha256": "7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Exact arithmetic on supplied error enclosures; does not establish those enclosures.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "76d580ea1e41801601dc7c0114821acf3308f173f584ad6e09fe94326f087ea3",
  "current_scoring": "47650c525eb167de10b30708a0c8d38b674f9a9f553b059f0581c25b4b6907df",
  "contract_history": [
    {
      "sha256": "76d580ea1e41801601dc7c0114821acf3308f173f584ad6e09fe94326f087ea3",
      "bytes": 1044,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py",
          "language": "Python",
          "sha256": "7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Exact arithmetic on supplied error enclosures; does not establish those enclosures.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Exact arithmetic on supplied error enclosures; does not establish those enclosures.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "47650c525eb167de10b30708a0c8d38b674f9a9f553b059f0581c25b4b6907df",
      "bytes": 1176,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py",
          "language": "Python",
          "sha256": "7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0"
        },
        "profile": "Exact",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.959386+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"7ec53ffda9622ec8329c894caae923a77e9c1ca1083de9d10cbdb4ad9e2444b0\"\n  },\n  \"profile\": \"Exact\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.959386+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.contract.yaml": "76d580ea1e41801601dc7c0114821acf3308f173f584ad6e09fe94326f087ea3",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/residual_error_budget.scoring.yaml": "47650c525eb167de10b30708a0c8d38b674f9a9f553b059f0581c25b4b6907df"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.contract.score.yaml`
- sha256: `a6a8abf338375d9000dff6938df46f7862ccc7ed028f11911f5e280c2e322fd2`
- words: 734

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
  "contract": {
    "schema_id": "tfqm.source-contract.v1",
    "contract_id": "pr231-independent-review",
    "subject": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
    "source_sha256": "30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc",
    "artifact": {
      "path": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
      "sha256": "30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc",
      "language": "TOML lockfile"
    },
    "authority_effect": "None",
    "role": "source module",
    "purpose": "Pin the reviewed Pillow dependency and immutable distribution hashes for this package environment.",
    "owned_invariants": [
      "Only Pillow package metadata changes.",
      "Python >=3.12 stays compatible.",
      "Locked sync does not rewrite dependency bytes."
    ],
    "boundaries": [
      "No new Lean proof compilation or mathematical promotion.",
      "Historical release receipt remains byte-identical and describes its historical archive.",
      "Local release-integrity result is recorded separately; no publication/upload."
    ],
    "evidence": [
      {
        "path": "dag/research/pr231_pillow_review_validation.json",
        "sha256": "417846f44e4ec50d967835c90b7ca8f584df0710d75e897daae9c029d85d7c6e"
      },
      {
        "path": "docs/overclaim/reviews/2026-10-23_pr-231-batch-review.md",
        "sha256": "16c2c569625d52b05712cd664e5a28ea3e4d8fda63d90f90aca94b31707590b5"
      },
      {
        "path": "SCORING.md",
        "sha256": "4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297"
      }
    ]
  },
  "current_contract": "3ee7b11662591f66d7c7dac1feb82903fa820079c1f4a56d3dadd4f0f474a7e6",
  "current_scoring": "6de4eb88b946ae5da11cb9a0a63112f04e509e925a89fae1a6c34435683b4265",
  "contract_history": [
    {
      "sha256": "3ee7b11662591f66d7c7dac1feb82903fa820079c1f4a56d3dadd4f0f474a7e6",
      "bytes": 1657,
      "record": {
        "schema_id": "tfqm.source-contract.v1",
        "contract_id": "pr231-independent-review",
        "subject": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
        "source_sha256": "30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc",
        "artifact": {
          "path": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
          "sha256": "30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc",
          "language": "TOML lockfile"
        },
        "authority_effect": "None",
        "role": "source module",
        "purpose": "Pin the reviewed Pillow dependency and immutable distribution hashes for this package environment.",
        "owned_invariants": [
          "Only Pillow package metadata changes.",
          "Python >=3.12 stays compatible.",
          "Locked sync does not rewrite dependency bytes."
        ],
        "boundaries": [
          "No new Lean proof compilation or mathematical promotion.",
          "Historical release receipt remains byte-identical and describes its historical archive.",
          "Local release-integrity result is recorded separately; no publication/upload."
        ],
        "evidence": [
          {
            "path": "dag/research/pr231_pillow_review_validation.json",
            "sha256": "417846f44e4ec50d967835c90b7ca8f584df0710d75e897daae9c029d85d7c6e"
          },
          {
            "path": "docs/overclaim/reviews/2026-10-23_pr-231-batch-review.md",
            "sha256": "16c2c569625d52b05712cd664e5a28ea3e4d8fda63d90f90aca94b31707590b5"
          },
          {
            "path": "SCORING.md",
            "sha256": "4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297"
          }
        ]
      },
      "raw_utf8": "{\n  \"artifact\": {\n    \"language\": \"TOML lockfile\",\n    \"path\": \"atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock\",\n    \"sha256\": \"30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc\"\n  },\n  \"authority_effect\": \"None\",\n  \"boundaries\": [\n    \"No new Lean proof compilation or mathematical promotion.\",\n    \"Historical release receipt remains byte-identical and describes its historical archive.\",\n    \"Local release-integrity result is recorded separately; no publication/upload.\"\n  ],\n  \"contract_id\": \"pr231-independent-review\",\n  \"evidence\": [\n    {\n      \"path\": \"dag/research/pr231_pillow_review_validation.json\",\n      \"sha256\": \"417846f44e4ec50d967835c90b7ca8f584df0710d75e897daae9c029d85d7c6e\"\n    },\n    {\n      \"path\": \"docs/overclaim/reviews/2026-10-23_pr-231-batch-review.md\",\n      \"sha256\": \"16c2c569625d52b05712cd664e5a28ea3e4d8fda63d90f90aca94b31707590b5\"\n    },\n    {\n      \"path\": \"SCORING.md\",\n      \"sha256\": \"4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297\"\n    }\n  ],\n  \"owned_invariants\": [\n    \"Only Pillow package metadata changes.\",\n    \"Python >=3.12 stays compatible.\",\n    \"Locked sync does not rewrite dependency bytes.\"\n  ],\n  \"purpose\": \"Pin the reviewed Pillow dependency and immutable distribution hashes for this package environment.\",\n  \"role\": \"source module\",\n  \"schema_id\": \"tfqm.source-contract.v1\",\n  \"source_sha256\": \"30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc\",\n  \"subject\": \"atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock\"\n}\n",
      "original_paths": [
        "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.contract.score.yaml#independent-review"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "6de4eb88b946ae5da11cb9a0a63112f04e509e925a89fae1a6c34435683b4265",
      "bytes": 2260,
      "record": {
        "schema_version": "2.0.0",
        "assessment_id": "pr231-independent-review",
        "assessment_status": "complete_scoped_independent_review",
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock",
          "sha256": "30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc",
          "language": "TOML lockfile"
        },
        "profile": "Non-Numeric",
        "profile_status": "Reviewed declared profile",
        "level": "L1",
        "level_assessment": "Declarative dependency lock configuration; authorized support-file exception.",
        "gates": {
          "G1": "D",
          "G2": "D",
          "G3": "D",
          "G4": "D",
          "G5": "D"
        },
        "composite_grade": "D",
        "score_token": "L1D",
        "is_complete": true,
        "grade_ceiling": "D",
        "limiting_reason": "No new Lean proof compilation or mathematical promotion.; Historical release receipt remains byte-identical and describes its historical archive.; Local release-integrity result is recorded separately; no publication/upload.",
        "required_for_completion": [],
        "rubric": {
          "path": "SCORING.md",
          "sha256": "4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297"
        },
        "evaluation_timestamp": "2026-10-23T09:49:31.212936+00:00",
        "evidence": [
          {
            "path": "dag/research/pr231_pillow_review_validation.json",
            "sha256": "417846f44e4ec50d967835c90b7ca8f584df0710d75e897daae9c029d85d7c6e"
          },
          {
            "path": "docs/overclaim/reviews/2026-10-23_pr-231-batch-review.md",
            "sha256": "16c2c569625d52b05712cd664e5a28ea3e4d8fda63d90f90aca94b31707590b5"
          },
          {
            "path": "SCORING.md",
            "sha256": "4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297"
          }
        ],
        "gate_evidence": {
          "G1": "Parsed semantic lock comparison, manifest defect and baseline provenance check.",
          "G2": "Non-numeric configuration; locked dependency versions and hashes preserved.",
          "G3": "Successful isolated locked install with official distribution hashes.",
          "G4": "145 package tests, direct/native notebook and real figure rendering.",
          "G5": "Declarative lock data; no runtime implementation or unbounded resource claim."
        },
        "support_exception": true
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"language\": \"TOML lockfile\",\n    \"path\": \"atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock\",\n    \"sha256\": \"30f2e67b038f7bf55b0f7fdef600586a75396870759354b646c1a0202e971fbc\"\n  },\n  \"assessment_id\": \"pr231-independent-review\",\n  \"assessment_status\": \"complete_scoped_independent_review\",\n  \"composite_grade\": \"D\",\n  \"evaluation_timestamp\": \"2026-10-23T09:49:31.212936+00:00\",\n  \"evidence\": [\n    {\n      \"path\": \"dag/research/pr231_pillow_review_validation.json\",\n      \"sha256\": \"417846f44e4ec50d967835c90b7ca8f584df0710d75e897daae9c029d85d7c6e\"\n    },\n    {\n      \"path\": \"docs/overclaim/reviews/2026-10-23_pr-231-batch-review.md\",\n      \"sha256\": \"16c2c569625d52b05712cd664e5a28ea3e4d8fda63d90f90aca94b31707590b5\"\n    },\n    {\n      \"path\": \"SCORING.md\",\n      \"sha256\": \"4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297\"\n    }\n  ],\n  \"gate_evidence\": {\n    \"G1\": \"Parsed semantic lock comparison, manifest defect and baseline provenance check.\",\n    \"G2\": \"Non-numeric configuration; locked dependency versions and hashes preserved.\",\n    \"G3\": \"Successful isolated locked install with official distribution hashes.\",\n    \"G4\": \"145 package tests, direct/native notebook and real figure rendering.\",\n    \"G5\": \"Declarative lock data; no runtime implementation or unbounded resource claim.\"\n  },\n  \"gates\": {\n    \"G1\": \"D\",\n    \"G2\": \"D\",\n    \"G3\": \"D\",\n    \"G4\": \"D\",\n    \"G5\": \"D\"\n  },\n  \"grade_ceiling\": \"D\",\n  \"is_complete\": true,\n  \"level\": \"L1\",\n  \"level_assessment\": \"Declarative dependency lock configuration; authorized support-file exception.\",\n  \"limiting_reason\": \"No new Lean proof compilation or mathematical promotion.; Historical release receipt remains byte-identical and describes its historical archive.; Local release-integrity result is recorded separately; no publication/upload.\",\n  \"profile\": \"Non-Numeric\",\n  \"profile_status\": \"Reviewed declared profile\",\n  \"required_for_completion\": [],\n  \"rubric\": {\n    \"path\": \"SCORING.md\",\n    \"sha256\": \"4dddbe35dcf5bcaae1f14fe166f4b3f154bf61149cffbb36907f63c30ca68297\"\n  },\n  \"schema_version\": \"2.0.0\",\n  \"score_token\": \"L1D\",\n  \"support_exception\": true\n}\n",
      "original_paths": [
        "atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.contract.score.yaml#independent-review"
      ]
    }
  ],
  "legacy_paths": {},
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Current assessment is limited to cited source-bound independent review; historical assessments are preserved without promotion."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/uv.lock`
- sha256: `fd96f963b43abc04cd93b9c99ca637dc80c7def8919fbbddcd639e0b67ec8898`
- words: 16768

```text
version = 1
revision = 5
requires-python = ">=3.12"
resolution-markers = [
    "python_full_version >= '3.15'",
    "python_full_version < '3.15'",
]

[[package]]
name = "appnope"
version = "1.0.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/11/f7/a82489c2b6ebe32d3e2831895ae19c77861f0eadf3bb16034484d965dbb2/appnope-1.0.0.tar.gz", hash = "sha256:685db59cb6043c3c2e528adc0b3bce3a5f8d09bcf7492c6ea650d1b7421f3c49", size = 5454, upload-time = "2026-08-20T21:36:13.748Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/46/c7/6b687cb0f83d2a51017d47953f2ee430ffad6fec2a8ebc964e0718a33eb1/appnope-1.0.0-py3-none-any.whl", hash = "sha256:6fe0c04218aab65c54c4ff81638cdbf848d89f5653b74d68638a137f200dd16e", size = 4158, upload-time = "2026-08-20T21:36:12.444Z" },
]

[[package]]
name = "asttokens"
version = "3.0.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/25/1e/faf0f247f6f881b98fc4d6d07e14085cb89d13665084e6d6ac1dc2c03d0b/asttokens-3.0.2.tar.gz", hash = "sha256:3ecdbd8f2cc195f53ccada3a613538bb5f9ef6f6869129f13e03c30a677b8fe2", size = 63136, upload-time = "2026-07-12T03:31:49.084Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d4/2b/04b8a15f3a1c77bc79ddf5c73875327f34b4fa75982df2b76e45e402d364/asttokens-3.0.2-py3-none-any.whl", hash = "sha256:9da13157f5b28becde0bd374fc677dcd3c290614264eff096f167c469cd9f933", size = 28702, upload-time = "2026-07-12T03:31:47.542Z" },
]

[[package]]
name = "attrs"
version = "26.1.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/9a/8e/82a0fe20a541c03148528be8cac2408564a6c9a0cc7e9171802bc1d26985/attrs-26.1.0.tar.gz", hash = "sha256:d03ceb89cb322a8fd706d4fb91940737b6642aa36998fe130a9bc96c985eff32", size = 952055, upload-time = "2026-03-19T14:22:25.026Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/64/b4/17d4b0b2a2dc85a6df63d1157e028ed19f90d4cd97c36717afef2bc2f395/attrs-26.1.0-py3-none-any.whl", hash = "sha256:c647aa4a12dfbad9333ca4e71fe62ddc36f4e63b2d260a37a8b83d2f043ac309", size = 67548, upload-time = "2026-03-19T14:22:23.645Z" },
]

[[package]]
name = "cffi"
version = "2.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "pycparser" },
]
sdist = { url = "https://files.pythonhosted.org/packages/9e/ef/008a1939e372c06329a3fce4279c02f328488f3526744906eeec3da7ad5f/cffi-2.1.1.tar.gz", hash = "sha256:dd31f52ea1086513bb9df30f8fcee9b8918323ae067a3d5b78bc826a000712be", size = 530807, upload-time = "2026-08-03T21:21:18.939Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/10/69/43965eccfdead3b9220015fd1320e117be8c6ed01a62ffab76eeb752f5d5/cffi-2.1.1-cp312-cp312-macosx_10_15_x86_64.whl", hash = "sha256:c8c69575568085ba0b1b10c0249d779a214aea6f6522e949a0fc9fb0fcb449d0", size = 184821, upload-time = "2026-08-03T21:19:44.887Z" },
    { url = "https://files.pythonhosted.org/packages/54/7d/16e5a096677b5e313ca80cd5e5170efa3ea44624a82bb111925522da64b1/cffi-2.1.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:f81b3b8f3d4e343550fa4baa0e479bba9f2d29ce9c2e9b51d1ce1718d7442fcf", size = 184719, upload-time = "2026-08-03T21:19:46.129Z" },
    { url = "https://files.pythonhosted.org/packages/56/e6/8941622732edec876dd17d0453dce07317ae96db34f2ec1436c9d3785986/cffi-2.1.1-cp312-cp312-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:811bd1e21d32de12efca32393a0ab3f5133b54fce9bd44b8bd77ab07da14bf6a", size = 214799, upload-time = "2026-08-03T21:19:47.218Z" },
    { url = "https://files.pythonhosted.org/packages/44/de/f98430906df1545ffde0d543dd124a7a439bc2cd32b36b9c53f805df7333/cffi-2.1.1-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:68e62fe11f30d5ca8289242866f0a5291402d8529ca2178ab8afc5c9694ae890", size = 222389, upload-time = "2026-08-03T21:19:48.331Z" },
    { url = "https://files.pythonhosted.org/packages/6a/5b/717f1526b9957b34456313c31645c5b82b8fb5c3fe9e4752999be7128bfc/cffi-2.1.1-cp312-cp312-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:4a7c934f7360e8cd64fe9efadcbd10c7c6364f531e432b9a4bf5ccbc9e0e8b50", size = 210249, upload-time = "2026-08-03T21:19:49.543Z" },
    { url = "https://files.pythonhosted.org/packages/64/b3/f8aa4f3e34986c7e4ec45072d1b1b9dd295b6b18007b45518d79726dd725/cffi-2.1.1-cp312-cp312-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:3143d81e29e1e20a9ce10901ec369012947876596f75a222235965f2b7ae832e", size = 208775, upload-time = "2026-08-03T21:19:50.918Z" },
    { url = "https://files.pythonhosted.org/packages/b1/db/dceb9dd5b231e1da801793f8acc9f3c52a7e1afe40bb1aae37e02b0faad5/cffi-2.1.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:c1453022f490d2459a11819d83ad1d586e9ff65a12ac3e705ffebd46d3685dcf", size = 221822, upload-time = "2026-08-03T21:19:52.054Z" },
    { url = "https://files.pythonhosted.org/packages/a0/d2/6cd24ae3be000a634109c247d1475d62e5616d0dc78c82770942ec384248/cffi-2.1.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:208f941bb9d18e768138677f0a6d2ce01f590df56043dda1df1535ac57c88517", size = 225232, upload-time = "2026-08-03T21:19:53.109Z" },
    { url = "https://files.pythonhosted.org/packages/cb/52/3fa190537004dd7f0ab860a6dc7c0175b8667f68d1e618a46f5498d30250/cffi-2.1.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:210019b6c7cf07f081b4c54635c8cf744377001350e29cc0f81c4377b4797735", size = 223597, upload-time = "2026-08-03T21:19:54.515Z" },
    { url = "https://files.pythonhosted.org/packages/80/fb/0bb75b7039588c074b37ae99f40d9bfddf990ecb2fbc346ebccd2e56b9be/cffi-2.1.1-cp312-cp312-win32.whl", hash = "sha256:046bfc24911b37851ee1b51aab8bffe713d89c68c6a057b09484ce9fd5f69b4e", size = 175292, upload-time = "2026-08-03T21:19:55.566Z" },
    { url = "https://files.pythonhosted.org/packages/d9/79/615cc094e2fb508cade7de88d3b4f6c4ec2bab695c97bce9153dc65aadf5/cffi-2.1.1-cp312-cp312-win_amd64.whl", hash = "sha256:f53e442b08449d42821fa4a4fba000095af9f62742a500f978a9f557ec44339a", size = 185919, upload-time = "2026-08-03T21:19:56.89Z" },
    { url = "https://files.pythonhosted.org/packages/70/c6/d0ea84713fe46b243a436a18fcd47d639732747e21635c8a27191b06dc30/cffi-2.1.1-cp312-cp312-win_arm64.whl", hash = "sha256:7bde5e4cc5c10140859842b9d383af292b22639a4dffb725314baf45968cef80", size = 180093, upload-time = "2026-08-03T21:19:58.155Z" },
    { url = "https://files.pythonhosted.org/packages/9d/f4/035513d4117049066b4779dc3b7c0c0fdad175fa13731c9f4003f1cd1478/cffi-2.1.1-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:b5bdfd1c873d4e093aabc0ca84c4ca6dbc4f752afb5c86f146d9742580c9da2e", size = 194248, upload-time = "2026-08-03T21:19:59.399Z" },
    { url = "https://files.pythonhosted.org/packages/76/af/2aeb4dbb5fc41a04161ae9ff1518de7cec08e164f44a8ce6a4cf7fd2cd1d/cffi-2.1.1-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:31348097ff5bbe827ccc41795d4dd099d9f0625e7def00ee653c137a490c2a6c", size = 196908, upload-time = "2026-08-03T21:20:00.746Z" },
    { url = "https://files.pythonhosted.org/packages/a7/46/2e5fdde8555706dd98139a910ca11be02809f3f605ce956f655d0214e100/cffi-2.1.1-cp313-cp313-macosx_10_15_x86_64.whl", hash = "sha256:9d2055050ea716bd38b7f7f1579c275386646b4894c155a3e2f3cd62ed41b7c6", size = 184805, upload-time = "2026-08-03T21:20:02.02Z" },
    { url = "https://files.pythonhosted.org/packages/55/41/4c7042f317b9217502988f0873af87e16ad606dc20f84e546e3e6ce9764c/cffi-2.1.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:19ee6127ee34de7d83ce3d371ebc5ed91addbdcc39f9ab15ce4eb35a4e534971", size = 184764, upload-time = "2026-08-03T21:20:03.141Z" },
    { url = "https://files.pythonhosted.org/packages/43/1f/1c3d90d91811c8f86ced9ed637956c54bfe5b79ca98fe976d7f8c8979f6b/cffi-2.1.1-cp313-cp313-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:6a8dddef476fab96d066d578fc88526767b836ab5ab21754e1d5bf3879c31c7c", size = 214722, upload-time = "2026-08-03T21:20:04.377Z" },
    { url = "https://files.pythonhosted.org/packages/37/6f/3b5ce4c3b2192d250f04908f2bfd91ef34552ec8f7716a5d4abdb8d67bb2/cffi-2.1.1-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:f16c709686a78c727bbbf059f92b0bf41c6fc60deec706d2dc19f529175a6125", size = 222369, upload-time = "2026-08-03T21:20:05.544Z" },
    { url = "https://files.pythonhosted.org/packages/02/10/4b3c75dde3d9663c9e02ba05c2668b954f671d4bbe346413ca8c696b295a/cffi-2.1.1-cp313-cp313-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:fcd22650c908d7b7da162bbfaab594a1227a15d1643a98c68b122ac642fa2264", size = 210175, upload-time = "2026-08-03T21:20:06.75Z" },
    { url = "https://files.pythonhosted.org/packages/df/62/14f74b9543e605d17701dc797b815958b8bb70b7624ce1b832ddad48ed6c/cffi-2.1.1-cp313-cp313-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:aa9511c62d14da7aacc9b4bf51f3f697a621e83b2d6919008243c3aad168eea3", size = 208670, upload-time = "2026-08-03T21:20:08.04Z" },
    { url = "https://files.pythonhosted.org/packages/95/95/86342356ff5953b3fb06f7ef7c5bee212d45e770abc7218d451b9148313c/cffi-2.1.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:a931079504ecc49efed7744c476a5c343a92fabf66dec2db95edb1b2fdc770e2", size = 221824, upload-time = "2026-08-03T21:20:09.274Z" },
    { url = "https://files.pythonhosted.org/packages/eb/ff/7b3429ff53aafe931ed8a5fc69f481bbef7ba6de87ddcbb63d08f483f613/cffi-2.1.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:a2d7755bef5a12ed488f4ef1f1b69ee9191d7396083b755a5d2295f6edb4768b", size = 225148, upload-time = "2026-08-03T21:20:10.7Z" },
    { url = "https://files.pythonhosted.org/packages/34/34/a95870b9221e09cf4f2ce3178b1a210abdfe63a1bd357da940418d7b8d15/cffi-2.1.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:e0bcb7e0f677f543555d2adff3bf19c05f66cdb4796e5ff602442ab2fe3c4ef7", size = 223564, upload-time = "2026-08-03T21:20:12.165Z" },
    { url = "https://files.pythonhosted.org/packages/70/ea/839b50531021a647fb5e929f72cf97bc1ff702b5472166164b5b6e76b851/cffi-2.1.1-cp313-cp313-win32.whl", hash = "sha256:334644fbac4eff73d985a17a91226df55d0f394160c4cfb880e084c8f7161cac", size = 175263, upload-time = "2026-08-03T21:20:13.559Z" },
    { url = "https://files.pythonhosted.org/packages/60/a6/8b149b2c3f2e11aaa1618ef64500b45f50f22c57a977a4dff1aff1f91042/cffi-2.1.1-cp313-cp313-win_amd64.whl", hash = "sha256:1aa5645c30469b09530c4ebca77ebf8f17618293c58f8549cb1a543a50236e7d", size = 185688, upload-time = "2026-08-03T21:20:14.69Z" },
    { url = "https://files.pythonhosted.org/packages/01/9a/11f687cb39d6a3504060d5242f04f48c735afb4d3d533958a20594890cb2/cffi-2.1.1-cp313-cp313-win_arm64.whl", hash = "sha256:63bbfd5ded17c4840ac07cd8f1c21ba9d9708141f840b324f422f41b207e3973", size = 180078, upload-time = "2026-08-03T21:20:15.917Z" },
    { url = "https://files.pythonhosted.org/packages/d3/7b/d6bbf82b8b96e7391438898c42f5bd96dd02030fd5b64937d248220003e2/cffi-2.1.1-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:7dbb61fe3a7699468030f71bbe5f8a0e326a151daa91beb11a6fc1f980c55e1c", size = 194064, upload-time = "2026-08-03T21:20:17.148Z" },
    { url = "https://files.pythonhosted.org/packages/94/e6/bcc91b283be94735e268487a054004f0aa19947b6348fa367db53230abc8/cffi-2.1.1-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:f24fb43132a4c6b4cb4eb029492919b2db645be6808d738f244fd146c03c32cb", size = 196720, upload-time = "2026-08-03T21:20:18.268Z" },
    { url = "https://files.pythonhosted.org/packages/d9/99/c4b0c17cacdc9c3b8f280026286a9826d6a208c0f047591a3c3ce99b91fd/cffi-2.1.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:d28630f5854ab07ab1fd4aba756de52326c82e6be15d414b12793f1975048b54", size = 184964, upload-time = "2026-08-03T21:20:19.708Z" },
    { url = "https://files.pythonhosted.org/packages/b3/a9/9db617d05d7367c1ad0ab00b3aa6e6f9281edd689b4ee9ea0e5a84e89c97/cffi-2.1.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:661c298b4821edebead0c91edd2b00374d67ad7c5a1f7a91d4442633b79d6a72", size = 184962, upload-time = "2026-08-03T21:20:20.833Z" },
    { url = "https://files.pythonhosted.org/packages/67/b8/b42132ca113dc567d37684437b46ca1dafc885902b02a110a02d5b511857/cffi-2.1.1-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:58acb8ab8e295e6c5ea12f888cbb13cf21511ef2a3303a23f4325c29d17fe5c1", size = 222328, upload-time = "2026-08-03T21:20:22.118Z" },
    { url = "https://files.pythonhosted.org/packages/80/10/c5c0cbf0a657aecf59ef511409734230bf556f05a0d6c9eed7aa5c0a0166/cffi-2.1.1-cp314-cp314-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:456a61fa52d579ebf9df2e9552ead5129855dbaff6c1e5a9b1bc408809bdc062", size = 209985, upload-time = "2026-08-03T21:20:23.401Z" },
    { url = "https://files.pythonhosted.org/packages/d5/6c/bfa0b87b03b9238148beca990292843c9396ba069b54496596594173de7b/cffi-2.1.1-cp314-cp314-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:a4f00aa42f75d6e4595e8866e748cc1705adc0cddfeb2ca86d0d03993d63ba03", size = 208530, upload-time = "2026-08-03T21:20:24.628Z" },
    { url = "https://files.pythonhosted.org/packages/e9/02/4e7d553a7ac4b4238b38b3c1b80d486e9d4436f8d2acbf87a0997fe3f402/cffi-2.1.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:b0431303acaea1089ad4b3e9ce4e6518193def1118d4073ca848635ee4ea2e96", size = 221525, upload-time = "2026-08-03T21:20:25.758Z" },
    { url = "https://files.pythonhosted.org/packages/82/1d/a4aaf9babd75acb4d5f223bff71533bee748dd770a382619a798960ee9ba/cffi-2.1.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:64faea20f4e2613363a1a9b9c7dd73058f3ecd00133a511e72ad7c511658f527", size = 225053, upload-time = "2026-08-03T21:20:26.985Z" },
    { url = "https://files.pythonhosted.org/packages/81/10/5dc0e7bdd18e22107054288283380fc97a06ae3f1656a106908d666a3c88/cffi-2.1.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:5c58fe613dc5e5336357eff555824a314d8e43282600435c8d1cb6a7a2fedd13", size = 223213, upload-time = "2026-08-03T21:20:28.277Z" },
    { url = "https://files.pythonhosted.org/packages/0b/e9/d0061c364cde06ee43168a0d076ac1da512cbc380d44767b844ba34fe2b6/cffi-2.1.1-cp314-cp314-win32.whl", hash = "sha256:1a18a57b58cfb21fc28d72e876acf10eaed67a1ed96226f92af4df681d571c4c", size = 177682, upload-time = "2026-08-03T21:20:44.288Z" },
    { url = "https://files.pythonhosted.org/packages/a7/06/1c3e01e3ba14c39f6d10bfbac52753b7e22259e38088e5cfe1d704918690/cffi-2.1.1-cp314-cp314-win_amd64.whl", hash = "sha256:3222ba5d678f80a030e6afbcc33dc1ae5cb45facabb61cee2c7016b8432fde48", size = 187949, upload-time = "2026-08-03T21:20:45.623Z" },
    { url = "https://files.pythonhosted.org/packages/87/5b/da4e39efe18eeb89cf580ea9cfc66b6a7c3eadb808fc0cc1d3a295cb5a5d/cffi-2.1.1-cp314-cp314-win_arm64.whl", hash = "sha256:ab36d55f9ed2d067327667c2fea18dda018eb628dd6347aa01dda6cf1f5d3836", size = 182947, upload-time = "2026-08-03T21:20:46.955Z" },
    { url = "https://files.pythonhosted.org/packages/23/59/40338bf421c5accea1d45158170c87006ef1cd371b05c077e76476949728/cffi-2.1.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:7750c6449dff7864bb9bb27ddfb0267756189201a3afc911d82b3caacd70dfc3", size = 188504, upload-time = "2026-08-03T21:20:29.495Z" },
    { url = "https://files.pythonhosted.org/packages/7d/47/5ecf1023850036e674c77ec4de86182d309ae344e39e7cba984b7df5d647/cffi-2.1.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:0beceaabe56af686895136a2de78db54ecd8e4046b236b8fd6d6cb61389e9bf2", size = 188259, upload-time = "2026-08-03T21:20:31.291Z" },
    { url = "https://files.pythonhosted.org/packages/2a/9c/92934c3bea9f785b23eba304538c0b4d37a2a96d2431eb3a1bc87a11aa19/cffi-2.1.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:49cbc70e6542d4ccccb936558d1064a8012541e78f821f955cff24e357776c94", size = 223864, upload-time = "2026-08-03T21:20:32.571Z" },
    { url = "https://files.pythonhosted.org/packages/4d/45/ba4c93527bc38616a8bd36488acb69a2212d60486794f0c1f318949bbb76/cffi-2.1.1-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:e2d65b31f36619cda3999b78b2aa9632e76b78448e7a56fc4240824200e7c4fc", size = 211538, upload-time = "2026-08-03T21:20:33.808Z" },
    { url = "https://files.pythonhosted.org/packages/80/e9/b6ef565e452acb932fb0cb5443f44a78efbd1233e566f02b5a83855e9115/cffi-2.1.1-cp314-cp314t-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:28907ab9bfb6aa13184cfc17c6b8e1023c5ab6fd7076d8c20a35e59fe04f8f29", size = 210688, upload-time = "2026-08-03T21:20:34.974Z" },
    { url = "https://files.pythonhosted.org/packages/9a/95/eff5f0cee78d2eabc7eebffec40d3fc1876b5f3c95582e018bb4b99601f2/cffi-2.1.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:51b31d1c98274844cfd7838ce00bfc27c7423a4dc00fc0772fc3331c2cc90676", size = 223803, upload-time = "2026-08-03T21:20:36.564Z" },
    { url = "https://files.pythonhosted.org/packages/fa/01/579d39fb8bef00a335a23d83757b44feb24cd6345a2c451b64cb67b9c362/cffi-2.1.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:5e7cecbaadb83884793e05828cee59b210b24583b9c7425d0ba6a754fe22eb4e", size = 226763, upload-time = "2026-08-03T21:20:37.816Z" },
    { url = "https://files.pythonhosted.org/packages/8d/b0/0b44f47c60b01b57b6e2bbd92343f13a85a1d93bc46ccf6e47e244acd99c/cffi-2.1.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:25792eac27877609e7bb06d42ff88278a6624fff2ba9bbb523c09616b117e80f", size = 225688, upload-time = "2026-08-03T21:20:38.959Z" },
    { url = "https://files.pythonhosted.org/packages/eb/d2/3b7176cb570a1d3e27faf67b72f591af508036e0d8b2be2ef9af9e8c84bb/cffi-2.1.1-cp314-cp314t-win32.whl", hash = "sha256:8ef53b2de9bcb9197d31854256575d59dbac0cba72ac627bb291ef5eceb74be4", size = 182868, upload-time = "2026-08-03T21:20:40.388Z" },
    { url = "https://files.pythonhosted.org/packages/56/78/31f00c1bcd97c9bbf55f1bfdf5bc809a5de8887473e90bb9960dca825e80/cffi-2.1.1-cp314-cp314t-win_amd64.whl", hash = "sha256:616f097f2fe415bc92a247f02e11f634e1f9e9a83d327e3c915c15089c87869e", size = 194104, upload-time = "2026-08-03T21:20:41.725Z" },
    { url = "https://files.pythonhosted.org/packages/7b/1b/58496f2ed0a35de575250c02a43ab3cc2c04d494a88fed31c1cabc0fd176/cffi-2.1.1-cp314-cp314t-win_arm64.whl", hash = "sha256:ad2c86c495b899d862ea0f4b42891b8713a3bd45dd4105c7fd51c2a72f39f3a5", size = 186402, upload-time = "2026-08-03T21:20:43.042Z" },
    { url = "https://files.pythonhosted.org/packages/c1/8f/9ebe220eab48a093d1a5a5e339ab0dc7316eef3bb04d63c42f0251b61f50/cffi-2.1.1-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:dddad92b554513a31f272570678ba307fb9f618f05e3d4a5eacafff9eae03e1d", size = 194043, upload-time = "2026-08-03T21:20:48.179Z" },
    { url = "https://files.pythonhosted.org/packages/ff/69/844bad3ece306c4782c2ecb93597035b6690d48704b803914c199da1e8b3/cffi-2.1.1-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:da0e573f9f97159390c89d9f1a9e41908b66d408cc5b58d08cf3847d844c531b", size = 196737, upload-time = "2026-08-03T21:20:49.457Z" },
    { url = "https://files.pythonhosted.org/packages/1b/8a/af668013284634733f02d683458a0728739c7d6ddb5e14cb0c20832266fe/cffi-2.1.1-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:fb92203a88b3d3053034db775110081c49d28be6551923805e039924093761e4", size = 184933, upload-time = "2026-08-03T21:20:50.639Z" },
    { url = "https://files.pythonhosted.org/packages/0c/75/2f5207ff6d1a613133b23a5203cc0c2a628313b5eb3974d7956ae3c57950/cffi-2.1.1-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:2ae64be792b8966f2c69538199728b290e34726562896df1e5dc8ffd8d8188e8", size = 185002, upload-time = "2026-08-03T21:20:52.173Z" },
    { url = "https://files.pythonhosted.org/packages/e2/31/9e1313b0a6e30e91b3b3d3fff51ae99c857c07738e3afcce1f7334e1b7ab/cffi-2.1.1-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:507a24c282e0f42f8ed737cf048572cbf580468da5555764a8331735e9c736b6", size = 222271, upload-time = "2026-08-03T21:20:53.462Z" },
    { url = "https://files.pythonhosted.org/packages/50/e3/f6234a833e6e08c7007003074723c406559eecf9b48dfc97471e5a8eb7a0/cffi-2.1.1-cp315-cp315-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:246fa40ce8645a614ff682e0b70f37134e460eaf93a775e0cbe3cca585a67a80", size = 209919, upload-time = "2026-08-03T21:20:54.783Z" },
    { url = "https://files.pythonhosted.org/packages/0d/fc/5f74e293fced6edb51af3a46c4ccf6c23c9943774ecb375ddbd522c76add/cffi-2.1.1-cp315-cp315-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:471cee653ae88de62096552e6d24ccb4a5adb8c8c9f10b5054d0122c15bf2779", size = 208529, upload-time = "2026-08-03T21:20:56.066Z" },
    { url = "https://files.pythonhosted.org/packages/44/16/29e6d01b388bef055ecd6ca8244b3f4d336bd09e92d5d892187b9601084e/cffi-2.1.1-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:aeae0e330c9f6acd681f647d46cefd30c29f93e3392882e792e82080c9691399", size = 221630, upload-time = "2026-08-03T21:20:57.336Z" },
    { url = "https://files.pythonhosted.org/packages/a4/18/fa7f1f6857d5eb88a4ca99ffcbfb7c387a287ccc154c64a73e86314745d7/cffi-2.1.1-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:42a494cee34437f05546455144f2b5d9ac09b1face62bcfce597d2e521066688", size = 225134, upload-time = "2026-08-03T21:20:58.675Z" },
    { url = "https://files.pythonhosted.org/packages/e0/9f/e8e3dfa04a1b4c241f8c91faacad872b4d4efd051d49764ad4e2fd4b9fea/cffi-2.1.1-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:cc572dace3f60ef98d7b12ff411d20f5362feb31a0439eab0085bbfd349982d7", size = 223197, upload-time = "2026-08-03T21:20:59.968Z" },
    { url = "https://files.pythonhosted.org/packages/f8/7e/8debeb04f1ab9fe2a6963964cd6f1aaf7192627b83926586a6a4e089c9fa/cffi-2.1.1-cp315-cp315-win32.whl", hash = "sha256:4f42141fc14250de6dde5ee7ea4432be017252d91f19c5ad043c084cea629cac", size = 177683, upload-time = "2026-08-03T21:21:14.901Z" },
    { url = "https://files.pythonhosted.org/packages/e0/31/5158704cc474ab65c1647932e88be78dc0873f47130e253be38bcaf13d01/cffi-2.1.1-cp315-cp315-win_amd64.whl", hash = "sha256:e6e8cff14d6fb0be70a09c0bdc58096f501952d04624ebf867e0e56da2df8960", size = 187897, upload-time = "2026-08-03T21:21:16.108Z" },
    { url = "https://files.pythonhosted.org/packages/cc/4b/b3a2da8570c704ffc0f9762cdc3ec0f02c8573798e0b5cf7f11c82bbb70f/cffi-2.1.1-cp315-cp315-win_arm64.whl", hash = "sha256:27350daa11d4f10c540e6e89dada4c54feb7256ad03e9a4dc075ebad7ba360d1", size = 182935, upload-time = "2026-08-03T21:21:17.271Z" },
    { url = "https://files.pythonhosted.org/packages/d0/ef/5443574510a1207e6f6bc38ba6e1f1de36cb48fef07b2728bb896a21f430/cffi-2.1.1-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:c26608d2222fb1e94487e4a387d85f13eb55d5ed725cb25a0c589ac4ee60e7bc", size = 188464, upload-time = "2026-08-03T21:21:01.163Z" },
    { url = "https://files.pythonhosted.org/packages/7e/ae/a56fa8c4686ad50e148fcbc8d3ae0d03915ff5c30d795058988c24118cef/cffi-2.1.1-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:4be96343e422f2dfcd12ab5c9f5aebe03f82f737c6bffeca6830b3875cb44aab", size = 188262, upload-time = "2026-08-03T21:21:02.382Z" },
    { url = "https://files.pythonhosted.org/packages/53/b2/6187f46f2912276a3ae284076109cc5c8680482f11f766ccf26db4a86427/cffi-2.1.1-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:937c0052c05a31ca1daf18de3158eed4dbfcb9cc107adbea227728d647be701e", size = 223779, upload-time = "2026-08-03T21:21:03.553Z" },
    { url = "https://files.pythonhosted.org/packages/8a/f6/c3ad28bd19f77047a03084424fbd4cbe997303267c14423737324be0385d/cffi-2.1.1-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.whl", hash = "sha256:df423d40ee8654634421812bc3b196da3f9bd7d32929da813f8394c4348a5358", size = 211520, upload-time = "2026-08-03T21:21:04.863Z" },
    { url = "https://files.pythonhosted.org/packages/a0/cd/ccac9013a5bd9fd764de118674ab9c805b5ca10c19270d90ee273f8b2240/cffi-2.1.1-cp315-cp315t-manylinux2014_s390x.manylinux_2_17_s390x.whl", hash = "sha256:a730a083190634c65cca36ba5f489531576ebd79bcd5c8e172130f6453127231", size = 210673, upload-time = "2026-08-03T21:21:06.223Z" },
    { url = "https://files.pythonhosted.org/packages/52/86/2976131c639aead931c5bee5aba67e4b09fbeb8018b6f282f70803f923a7/cffi-2.1.1-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:363e05fa78e15116c3c32c210ee36884fd6b9afa6d440e47112c3bd511d64cb6", size = 223835, upload-time = "2026-08-03T21:21:07.539Z" },
    { url = "https://files.pythonhosted.org/packages/ac/0c/33a7aeab2f9c76918c52e084beb39c570db3588133412929e8ec06fab90b/cffi-2.1.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:770de9db11e84213beec501cfcaa013b019820ca881e03344dea5844f7876d94", size = 226705, upload-time = "2026-08-03T21:21:08.774Z" },
    { url = "https://files.pythonhosted.org/packages/e3/26/2cde30fdde421130bfc18f70395731a6e6b2053c6a1978a5258ff04e72fa/cffi-2.1.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:7da0c5eff80f0197f3b3d1232ec5a682a9325f4ae9016a78f5f5ca35f9ced1f5", size = 225539, upload-time = "2026-08-03T21:21:09.911Z" },
    { url = "https://files.pythonhosted.org/packages/6d/cd/a361394c94b2129d604bb846f624a8e88255a3ee33129c434a00d715e64f/cffi-2.1.1-cp315-cp315t-win32.whl", hash = "sha256:06c72bb76605a4b0cd0aad6930b69d4baf7dd5d806cfc409b824191099700e66", size = 182707, upload-time = "2026-08-03T21:21:11.226Z" },
    { url = "https://files.pythonhosted.org/packages/9b/b5/ba2b299993c26577d529b6ae29841f9e15b9fcf004d65f423f4fcf94ade9/cffi-2.1.1-cp315-cp315t-win_amd64.whl", hash = "sha256:d9c275eaacd24aa73f94ffd6de08fc3f932424d8b6c376f4bed7cde376fe7bc3", size = 193772, upload-time = "2026-08-03T21:21:12.39Z" },
    { url = "https://files.pythonhosted.org/packages/aa/29/35e016098c814cd93de9cd320c66b5bfba14dc6ecedd3cb518fa7c408c69/cffi-2.1.1-cp315-cp315t-win_arm64.whl", hash = "sha256:d18e5ac0f2f03f4f518d3e23db0f0cad7faa1da8620e9c09461d443bbf6e6692", size = 186360, upload-time = "2026-08-03T21:21:13.636Z" },
]

[[package]]
name = "coda-higher-cell"
version = "0.3.0"
source = { editable = "." }
dependencies = [
    { name = "numpy" },
    { name = "pyyaml" },
]

[package.optional-dependencies]
dev = [
    { name = "mypy" },
    { name = "pytest" },
    { name = "pytest-cov" },
    { name = "ruff" },
    { name = "types-pyyaml" },
]
notebooks = [
    { name = "ipykernel" },
    { name = "matplotlib" },
    { name = "nbclient" },
    { name = "nbformat" },
]

[package.metadata]
requires-dist = [
    { name = "ipykernel", marker = "extra == 'notebooks'", specifier = ">=6" },
    { name = "matplotlib", marker = "extra == 'notebooks'", specifier = ">=3.8" },
    { name = "mypy", marker = "extra == 'dev'", specifier = "==1.19.1" },
    { name = "nbclient", marker = "extra == 'notebooks'", specifier = ">=0.10" },
    { name = "nbformat", marker = "extra == 'notebooks'", specifier = ">=5" },
    { name = "numpy", specifier = ">=1.24" },
    { name = "pytest", marker = "extra == 'dev'", specifier = ">=7" },
    { name = "pytest-cov", marker = "extra == 'dev'", specifier = ">=4" },
    { name = "pyyaml", specifier = ">=6" },
    { name = "ruff", marker = "extra == 'dev'", specifier = ">=0.14" },
    { name = "types-pyyaml", marker = "extra == 'dev'", specifier = ">=6" },
]
provides-extras = ["dev", "notebooks"]

[[package]]
name = "colorama"
version = "0.4.6"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/d8/53/6f443c9a4a8358a93a6792e2acffb9d9d5cb0a5cfd8802644b7b1c9a02e4/colorama-0.4.6.tar.gz", hash = "sha256:08695f5cb7ed6e0531a20572697297273c47b8cae5a63ffc6d6ed5c201be6e44", size = 27697, upload-time = "2022-10-25T02:36:22.414Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d1/d6/3965ed04c63042e047cb6a3e6ed1a63a35087b6a609aa3a15ed8ac56c221/colorama-0.4.6-py2.py3-none-any.whl", hash = "sha256:4f1d9991f5acc0ca119f9d443620b77f9d6b33703e51011c16baf57afb285fc6", size = 25335, upload-time = "2022-10-25T02:36:20.889Z" },
]

[[package]]
name = "comm"
version = "0.2.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/4c/13/7d740c5849255756bc17888787313b61fd38a0a8304fc4f073dfc46122aa/comm-0.2.3.tar.gz", hash = "sha256:2dc8048c10962d55d7ad693be1e7045d891b7ce8d999c97963a5e3e99c055971", size = 6319, upload-time = "2025-07-25T14:02:04.452Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/60/97/891a0971e1e4a8c5d2b20bbe0e524dc04548d2307fee33cdeba148fd4fc7/comm-0.2.3-py3-none-any.whl", hash = "sha256:c615d91d75f7f04f095b30d1c1711babd43bdc6419c1be9886a85f2f4e489417", size = 7294, upload-time = "2025-07-25T14:02:02.896Z" },
]

[[package]]
name = "contourpy"
version = "1.4.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "numpy" },
]
sdist = { url = "https://files.pythonhosted.org/packages/83/5a/a55177dd22553a277388e8a1b3220e92de91bacb28356cdc73caa240121d/contourpy-1.4.0.tar.gz", hash = "sha256:20156f5a1ac4f8ce02656e39a61e82164a3d359796dc8026f75b062783d500e1", size = 13323726, upload-time = "2026-09-11T19:05:05.808Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/97/ba/01bde9753bdbba04a6da9d2bff3881f021bc708f654655e95fae26d3b3a3/contourpy-1.4.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:186ba929df36d61b6127da2e89cd1357e4cb79aca647381ab1a6feb0b152877b", size = 297302, upload-time = "2026-09-11T19:02:45.103Z" },
    { url = "https://files.pythonhosted.org/packages/dd/f5/c5bf67522d49a2222f3154fe46879451d26f0e35ece41770758a64ea78cb/contourpy-1.4.0-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:c76f3a5318164db7d9401132fc1b5364b784c613c93fa506e3b5e6d1bf353ec8", size = 284921, upload-time = "2026-09-11T19:02:48.049Z" },
    { url = "https://files.pythonhosted.org/packages/0f/cc/cb989599eec12fda312e127eb8e04a8b21a7a6c94bf7ff1bc68273334a42/contourpy-1.4.0-cp312-cp312-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:43c3ccbb32c6294b183dcc8e8c46dacf5ecef809497e3d48a5be298eef185ad0", size = 356332, upload-time = "2026-09-11T19:02:51.408Z" },
    { url = "https://files.pythonhosted.org/packages/47/fb/6f620d7602507817b0b4c21dd790ed68688f1f4ae9c29aacf21f08db5cf1/contourpy-1.4.0-cp312-cp312-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:86d05cec773c9507a3950122e0e40ce77c23c75ceeb2fc189514e71893cbb34b", size = 405878, upload-time = "2026-09-11T19:02:54.093Z" },
    { url = "https://files.pythonhosted.org/packages/32/4e/693c6d6bdece679f0953775eef3a1b66d56be55478d936e7deb1f3004422/contourpy-1.4.0-cp312-cp312-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:2deb580178ca19437a84bd77e4bc2cd91a8ccad212413a83c273900868b5978c", size = 408296, upload-time = "2026-09-11T19:02:56.528Z" },
    { url = "https://files.pythonhosted.org/packages/78/f9/b6831508960d559581c448532ba4df312217072975486dbf2b24fcc5b76f/contourpy-1.4.0-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:875f42444c9cf48d56f724f2637e60d0f73b3b12c9041e1484580a233edf9591", size = 383243, upload-time = "2026-09-11T19:02:58.638Z" },
    { url = "https://files.pythonhosted.org/packages/f2/21/52903825a0ae7bb625e8bd30a09816d4c3c5d6174a469c10a616166cf780/contourpy-1.4.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:f863c6100bf926cf47d13f3cd75f9bb8ebd98aaab230eeb4468b91f98f39a6b3", size = 1357306, upload-time = "2026-09-11T19:03:01.036Z" },
    { url = "https://files.pythonhosted.org/packages/d8/79/d68b1ce8539e4071518fed9523f558398f34dcd078b8927b109c72dad2ef/contourpy-1.4.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:3863ef2e2b13fe93f8c0ebb08ee400cb07153b8b0e91c5acb26e4537f283634f", size = 1427243, upload-time = "2026-09-11T19:03:03.866Z" },
    { url = "https://files.pythonhosted.org/packages/ac/f0/b75a10e9d0616b97a30de277b6dfe83f1879880854c7330337309530eb48/contourpy-1.4.0-cp312-cp312-win32.whl", hash = "sha256:5450f091ac1be0be3ad3a2a3b3f23b5e443e78c670ced4fd347d626f92a28fd2", size = 347345, upload-time = "2026-09-11T19:03:06.192Z" },
    { url = "https://files.pythonhosted.org/packages/50/a9/dab08786bb4d77ef9a046b3c1be923be4e73c5d07d91f5a54e8ea9b09e41/contourpy-1.4.0-cp312-cp312-win_amd64.whl", hash = "sha256:6e697d94e69f499ff6bebb899cae97a58d5d14f0e1fe9568b43a0248d2f9af8c", size = 234083, upload-time = "2026-09-11T19:03:08.122Z" },
    { url = "https://files.pythonhosted.org/packages/47/b9/3ba509755a970dbde5948e7142ac21f266be72f38017cc4087a05fdceee1/contourpy-1.4.0-cp312-cp312-win_arm64.whl", hash = "sha256:0c7a4c2716a4e98342221954416a836cca77c996c14ddbf22b5f01d5d93ca09c", size = 559521, upload-time = "2026-09-11T19:03:10.047Z" },
    { url = "https://files.pythonhosted.org/packages/b7/8b/62a6eacea08ea0b6ab0159a7783df7ed421ff9c1ff58fef7c31f58fa5e52/contourpy-1.4.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:e21d1d4a9db5b3a793649c7ab0ddb4697f2818929eec871a7b9c45fce7b2a1ea", size = 297330, upload-time = "2026-09-11T19:03:11.809Z" },
    { url = "https://files.pythonhosted.org/packages/3f/2f/103cdc5b7077cd569989d3ddb99ee3d4e96ee31bde8df2a6e426b2dc6195/contourpy-1.4.0-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:196759a3e4db60e1546167e361090ebb6d199aa3aafc9e34ea17a5ac3b23e814", size = 285037, upload-time = "2026-09-11T19:03:13.781Z" },
    { url = "https://files.pythonhosted.org/packages/bf/25/97001d1fdf940e6f5adfc592d4f5899fff95daf7dceead3988fe09987d2d/contourpy-1.4.0-cp313-cp313-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:9c0e07c691f3b3321913ed9b8161c50ea5f77fadd006f52f5e755359b0dcbfc5", size = 356675, upload-time = "2026-09-11T19:03:15.374Z" },
    { url = "https://files.pythonhosted.org/packages/a6/5e/9a7241a89e2f74402aefa2569e1349ad2750ff77823c04c788eaaedb7fdd/contourpy-1.4.0-cp313-cp313-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:7f861af508fca2384eef392bc1d8377cfa349b2b854cb11b45d89c75780e2561", size = 406990, upload-time = "2026-09-11T19:03:17.44Z" },
    { url = "https://files.pythonhosted.org/packages/36/81/3a4fbbf6a806eada5453a6d16f6c7d96b9f4b3e57a3127368fb545986b8a/contourpy-1.4.0-cp313-cp313-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:a03b32c2e7eda8b17757c022162c13c86f5c3d6f937dddf9ba3c3ff7b513953b", size = 407271, upload-time = "2026-09-11T19:03:19.523Z" },
    { url = "https://files.pythonhosted.org/packages/68/77/8f93ecbde1a4d11dfd460cd19a0c159f5487352e751fa87f5d78cc9db08e/contourpy-1.4.0-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:f1219a8898523cba821085f2da8a1b962cc696325763f09d7f93538ba43b2d70", size = 384707, upload-time = "2026-09-11T19:03:21.208Z" },
    { url = "https://files.pythonhosted.org/packages/05/07/e5cdf94d68961ee464de6b4fedd3d2f666584f59ccd124bb1290597122ab/contourpy-1.4.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:20da2f86bfaed60dbba729fe738c8241b1dd22b6cf7e8cbbf30df290bd04ba28", size = 1356741, upload-time = "2026-09-11T19:03:23.621Z" },
    { url = "https://files.pythonhosted.org/packages/fd/8a/2301d07accb257ac08daeb631875fada06fedd019c20ff7b00ee07e9d211/contourpy-1.4.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:6ced1670fafee703b8277ab1645072a226e74f167166eae146fb743916119b67", size = 1426793, upload-time = "2026-09-11T19:03:25.955Z" },
    { url = "https://files.pythonhosted.org/packages/7d/5d/a62648f06259d15c139b14eb8cf3c58fe53cb970a55f2bb77d1070e80a41/contourpy-1.4.0-cp313-cp313-pyemscripten_2025_0_wasm32.whl", hash = "sha256:abd0f7e51ecc52bf8c95713bd80b1c17c516a71fa391c54475308a4377903c2b", size = 117961, upload-time = "2026-09-11T19:03:27.713Z" },
    { url = "https://files.pythonhosted.org/packages/71/31/c5b7771ba6982f319ec90c0cf5c425b36891adfeee2d9f667f90b2d0c166/contourpy-1.4.0-cp313-cp313-win32.whl", hash = "sha256:510f7d93d94cf6ebf4e2cd0640bea16ab8affac7547230175b6745b596ce0599", size = 347438, upload-time = "2026-09-11T19:03:29.829Z" },
    { url = "https://files.pythonhosted.org/packages/68/c1/a59df0754bf83a6f3e153cc19d550a5b01f607e389b1c4d57f436f9139e0/contourpy-1.4.0-cp313-cp313-win_amd64.whl", hash = "sha256:6507a016976a75a15aee47809a34605de6244ccc056e6164bf9fb14b27eecad4", size = 234084, upload-time = "2026-09-11T19:03:31.657Z" },
    { url = "https://files.pythonhosted.org/packages/41/48/97224f5decb1efa5a610f912195deb45321f73ec9b9dac485cd6fe2d5a6a/contourpy-1.4.0-cp313-cp313-win_arm64.whl", hash = "sha256:423bd5f4b3f11d54a8c597234e513382e3454bb106b8ec7ae32ba4ed63f8d99b", size = 559559, upload-time = "2026-09-11T19:03:33.528Z" },
    { url = "https://files.pythonhosted.org/packages/75/b0/b548628c8dddf6e5e0a981b7fa8e4c008024df09c7d17c6a9e271edfa0b3/contourpy-1.4.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:a3e67bc1a6a4618a1dac7c3053a9ffece5ddfa2046b2670b342cf430bb0b87d1", size = 297354, upload-time = "2026-09-11T19:03:35.017Z" },
    { url = "https://files.pythonhosted.org/packages/04/5a/513484208742f65af2648c519f0b7ab034616e183c4403538024c136a1ab/contourpy-1.4.0-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:072a702e2e178f4fcf96f04775d0c059e4c917925abf0d3208ebb6865df3c23d", size = 283729, upload-time = "2026-09-11T19:03:36.818Z" },
    { url = "https://files.pythonhosted.org/packages/35/da/5a6562febc994b2c4bf9d01e57a50458ef8a2051bb3e7b35a00333e0fc26/contourpy-1.4.0-cp314-cp314-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:404dbcd9233513dfd1323b66ea593fef90e899f658f6b8a9ed8e93bd0ca669db", size = 357819, upload-time = "2026-09-11T19:03:39.058Z" },
    { url = "https://files.pythonhosted.org/packages/6d/99/7b358ce888aaa426f755daa096c99c59d17c352037344e836f20e5d3b957/contourpy-1.4.0-cp314-cp314-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:61624f6722480aa7e168fd746164e7bfdf48f8ccb6542f1613741200dc37e2b1", size = 407795, upload-time = "2026-09-11T19:03:41.293Z" },
    { url = "https://files.pythonhosted.org/packages/be/02/34d7548adf08c60967435d79d7a90882eacc84f5093435287974c7e99943/contourpy-1.4.0-cp314-cp314-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:2e741a39dfc96babe1722561e81351aeec104526c57dbe91c167c1db606c2d55", size = 408552, upload-time = "2026-09-11T19:03:42.728Z" },
    { url = "https://files.pythonhosted.org/packages/cf/8c/9677dad226e5aaac5b823d5b09d881ebc32ff1648af417597649841e516c/contourpy-1.4.0-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e439ab450c93455feb0218532ded3e946ec7a9b5f459069f122cfa44b89229f6", size = 384850, upload-time = "2026-09-11T19:03:44.402Z" },
    { url = "https://files.pythonhosted.org/packages/08/f5/e3fbeaa489c223629fbb434737cb3de4ecaca9cae4825e77b92490f640f8/contourpy-1.4.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:417be048f7e122cefbe2a34c51a1f2b0410f8eb35796f794d45475ddb7872d9d", size = 1357601, upload-time = "2026-09-11T19:03:46.746Z" },
    { url = "https://files.pythonhosted.org/packages/88/be/55fec293d342c222ed58a5d4056df4362e192af2e59527a3d5d822de8828/contourpy-1.4.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:43d80072a32299bf945de0a6dd4e034ea0162e832261de2e07a274a5adbba9c9", size = 1427340, upload-time = "2026-09-11T19:03:48.745Z" },
    { url = "https://files.pythonhosted.org/packages/86/40/0faabf453edf59b0e3633381d7ca72c3414fb9b72b5cbb08b06ed792d3e5/contourpy-1.4.0-cp314-cp314-pyemscripten_2026_0_wasm32.whl", hash = "sha256:fa1b787362a3856e63dd2b89449f6c384d55ee1beb8f94f4bcc871b40f02462c", size = 118355, upload-time = "2026-09-11T19:03:50.047Z" },
    { url = "https://files.pythonhosted.org/packages/38/0c/7ea75aa3559ae8a6805015e15a19c92b6480752ecc92526361e5776e88c5/contourpy-1.4.0-cp314-cp314-win32.whl", hash = "sha256:738c44fa71735a617f36da58e32810512407d283d5d1bb5b1cecb00d7eeba7cf", size = 356977, upload-time = "2026-09-11T19:04:11.401Z" },
    { url = "https://files.pythonhosted.org/packages/15/41/3df8cc14bb572c8b447f9dfbc876703f0f2f2896058285b5c87a1d4a638d/contourpy-1.4.0-cp314-cp314-win_amd64.whl", hash = "sha256:181bea01bc742734ae672fa00c717d855dd35e1f029536406538c52e7b0cd73d", size = 240101, upload-time = "2026-09-11T19:04:12.772Z" },
    { url = "https://files.pythonhosted.org/packages/66/01/ee6830a5aa4565662a345172f6f35eeeed625d20f1c9d4ecd35318fe4ade/contourpy-1.4.0-cp314-cp314-win_arm64.whl", hash = "sha256:64039341e2d8804f1a13bda8c69083eab935167bbd7e856cf096241f17d5bd45", size = 576359, upload-time = "2026-09-11T19:04:14.983Z" },
    { url = "https://files.pythonhosted.org/packages/51/af/49ee9c9cf012699e505c1b63c531cc99f19df50f205173092c4d541e3ec7/contourpy-1.4.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:ef47fef9a912c77e3d84b014f701e5a9340f25703e9ed3bcebe37f91fb69dc49", size = 313601, upload-time = "2026-09-11T19:03:51.452Z" },
    { url = "https://files.pythonhosted.org/packages/ad/59/ce411ab2be0f805038626d8f4ca9ce563487ff51ff6c363e7512271564ed/contourpy-1.4.0-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:96019f059bcb3774acc0104be3360a57b36d33eaaa2e1d7f77c800ca8e07618b", size = 302812, upload-time = "2026-09-11T19:03:53.022Z" },
    { url = "https://files.pythonhosted.org/packages/95/b0/390915f9af14c1e2d3b2a9ad99d85b98df4352346a51e368cbb825f813c3/contourpy-1.4.0-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:ddf5a2596d716fd3793434844caf31abc7a40b1e8718431420c89858268fb909", size = 348996, upload-time = "2026-09-11T19:03:54.594Z" },
    { url = "https://files.pythonhosted.org/packages/c7/85/e0952576d54322f3e9983b1e049a7a31f42ce82c5c29d01821e6dd3780d7/contourpy-1.4.0-cp314-cp314t-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:dd59df9e2fb0aff8bd7fd1adb9f349b7c835245a9d0f18c2f2deeb537190f2b1", size = 400272, upload-time = "2026-09-11T19:03:56.822Z" },
    { url = "https://files.pythonhosted.org/packages/d6/7d/f13543a5e1598e4a4ad01d9d5e2d65f9c09c37660616429913d606c5977d/contourpy-1.4.0-cp314-cp314t-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:b7794ea07cab575633daad8d6e963b662053391022294d3aacc1d9ba9ef54114", size = 412895, upload-time = "2026-09-11T19:03:58.487Z" },
    { url = "https://files.pythonhosted.org/packages/c5/a8/6e5eaff53507dfd2dfc428240eecda32453067277d4b3e7ca71210b2d611/contourpy-1.4.0-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:a1c8a74744fa746eeaa12f0f9ed7f8b4add9d8f1b14d95e3b5e133675eac888f", size = 377060, upload-time = "2026-09-11T19:04:00.122Z" },
    { url = "https://files.pythonhosted.org/packages/16/a3/d00e44d35511b3cead5bd794ee672d4eecf30d9de4ceac57a49d6204064f/contourpy-1.4.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:107ec46f7aa1664266d69b1181aadc953d58d39f7d8d648fa5b795d4a060b0de", size = 1345688, upload-time = "2026-09-11T19:04:02.705Z" },
    { url = "https://files.pythonhosted.org/packages/1e/01/1e533b0cae32c8edd63fe40435ec3b29345dab87321afcd28722d7f957d1/contourpy-1.4.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:5a4c89c7f38a0d7a94356d74e3391073c4325c4d47ad2fd065c3fe7dbae16c0c", size = 1416140, upload-time = "2026-09-11T19:04:04.77Z" },
    { url = "https://files.pythonhosted.org/packages/6d/0c/4ee66759f00d6a5d6909782f14f441d639fa18a4a43142e334351efc47f8/contourpy-1.4.0-cp314-cp314t-win32.whl", hash = "sha256:912c6afaa106e2f74ba22b30416b77ef7eb94e3bdc5a4df51ab147845dba9b6d", size = 371982, upload-time = "2026-09-11T19:04:06.233Z" },
    { url = "https://files.pythonhosted.org/packages/e6/ac/b3e5324138c3e3741f526663f4f265f4f69dfdf26415a39428940864a5f6/contourpy-1.4.0-cp314-cp314t-win_amd64.whl", hash = "sha256:ef9440f6f8506246269a82734f5ff9e2e4c5e775b3996fc883cc491c5257eca6", size = 262907, upload-time = "2026-09-11T19:04:07.882Z" },
    { url = "https://files.pythonhosted.org/packages/19/37/c9aa45e47819dc15a38fc5c81a2fb987fde55e9d3b991fbde514e3b6b5f5/contourpy-1.4.0-cp314-cp314t-win_arm64.whl", hash = "sha256:fc9feef8f1f001c5b87decadc67c4a5d1eebb62ca39c4763d1237ff62cf2b707", size = 587071, upload-time = "2026-09-11T19:04:09.898Z" },
    { url = "https://files.pythonhosted.org/packages/cc/74/66d4e6fbea3bcb3fd4e5ae21c039ba31b8fc408b35884b4bc09b88016dce/contourpy-1.4.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:79b06c60d5e569ce12c5da8f0c51217cdc484386e2349fa717c30fafb56d2871", size = 297358, upload-time = "2026-09-11T19:04:16.718Z" },
    { url = "https://files.pythonhosted.org/packages/2e/8d/8f7f25e71d73f15d7859943189900d2d348e740388c9ef52a0180d284762/contourpy-1.4.0-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:6f963ea9f0d68d2b6a02d861e3c0aae09ae25ba21f243fcf281e9fed468b078d", size = 283732, upload-time = "2026-09-11T19:04:18.087Z" },
    { url = "https://files.pythonhosted.org/packages/f0/90/957549e3b03c407c670e3e191db63f4aef60dab6605bc967af3a806b543e/contourpy-1.4.0-cp315-cp315-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5545ff38229c15d11d822fc6f7415b932da9f4975f53e305b7b96ebfb01f889c", size = 357820, upload-time = "2026-09-11T19:04:20.077Z" },
    { url = "https://files.pythonhosted.org/packages/56/4c/fa8de87d907b41b05d03f4945a51675cd67319650d01b4c927d209ffa6ee/contourpy-1.4.0-cp315-cp315-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:630d32f06cedf37b7f1dd2b6a12e4492826bd477a4c9c7b2e2fee6ce3a2cea76", size = 407804, upload-time = "2026-09-11T19:04:21.781Z" },
    { url = "https://files.pythonhosted.org/packages/04/e7/96bd4f4a4ae285727befbdb4b332d53a2654cc5da4585d2525b47a063e1f/contourpy-1.4.0-cp315-cp315-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:be85d160e7c795113c2a93254dde2fc7e86b375322570eee78b420969426973c", size = 408559, upload-time = "2026-09-11T19:04:23.432Z" },
    { url = "https://files.pythonhosted.org/packages/ae/94/39660e8dc309f96bf7971eb4ec5659f272f84e42b34c9990a96ecce8442c/contourpy-1.4.0-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:018227e134b73090b06f911e773a526c77c9af426be29065500ce096a5accd4c", size = 384861, upload-time = "2026-09-11T19:04:25.198Z" },
    { url = "https://files.pythonhosted.org/packages/ab/7b/411dccbf73d5d19da49bf7735786b3baf4ddb1456412d48ae4d4ab1fc761/contourpy-1.4.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:4bffcb2e8cc5c0e837631acab59dd04265fdac376550e7c3e310523877c68cb7", size = 1357612, upload-time = "2026-09-11T19:04:27.614Z" },
    { url = "https://files.pythonhosted.org/packages/a0/39/bf2442130e7d5aae75a4de4504f0c8aca3ef3da3feac3940ee27ca985d83/contourpy-1.4.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:cc87f2ffa84a49a77d76cb792f28a48ff3b05a222aa0b2bddbd839ba78e1d5ca", size = 1427345, upload-time = "2026-09-11T19:04:29.646Z" },
    { url = "https://files.pythonhosted.org/packages/96/60/e5d9196dd83ccd7dd103762982b10ef19a4f72e8ef67ae7157699b9be0bb/contourpy-1.4.0-cp315-cp315-pyemscripten_2026_5_wasm32.whl", hash = "sha256:c8be3392b84cf43373a488874dc1ebf46f60784a70977f92586e18019d71c7ed", size = 118157, upload-time = "2026-09-11T19:04:31.091Z" },
    { url = "https://files.pythonhosted.org/packages/1a/b2/ae3d90f08ba2ed82189d93b55ffbd41e559760e89af4f9ef54d51869f41d/contourpy-1.4.0-cp315-cp315-win32.whl", hash = "sha256:618137ec5778fb76d494c9ec854b104a377fddba0d128bef7136cce2c3bf0df8", size = 356982, upload-time = "2026-09-11T19:04:52.913Z" },
    { url = "https://files.pythonhosted.org/packages/02/a0/36648fff407dcf8b8482985d33367ffc0fe90be72383869312cd0bd00a1b/contourpy-1.4.0-cp315-cp315-win_amd64.whl", hash = "sha256:ea09dc704029930cbd097f75cb0cc1db9852adbcf1a151fac7e9559f7bcbfd19", size = 240101, upload-time = "2026-09-11T19:04:54.587Z" },
    { url = "https://files.pythonhosted.org/packages/07/09/49e987a96706b8f877596cee00d558d7880793a833addc6b33f80805e5dc/contourpy-1.4.0-cp315-cp315-win_arm64.whl", hash = "sha256:a5e2bb871b90cd7a52bdee63bf80ef7acb46398d27efc66d7679240016efc5aa", size = 576375, upload-time = "2026-09-11T19:04:56.515Z" },
    { url = "https://files.pythonhosted.org/packages/e3/18/820ba24a070fe2a834af73e52245c501960746f5c1777ebc64ec0c0dec12/contourpy-1.4.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:432e89f835cf01f8d2123a130a3126b17ee6e0348e4d62c0973872b30aa873bf", size = 313543, upload-time = "2026-09-11T19:04:32.582Z" },
    { url = "https://files.pythonhosted.org/packages/d3/4c/f61a63d8107e0c1c3fa47d30ce45abad90b2ad48a1a9a4510332db7e0176/contourpy-1.4.0-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:3e0a2392533e5e2abdf277c951047516acc8d2f3c42b2dd9dc34c907c9ebabf2", size = 302702, upload-time = "2026-09-11T19:04:34.257Z" },
    { url = "https://files.pythonhosted.org/packages/9d/93/5af95cb5113ecc6e780ca0c6c79756a2cea8833f971bbae112dd4ad73ded/contourpy-1.4.0-cp315-cp315t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:758e7496cec3195fc28a28945eab3ceef348c47fb95c7afc2eca2f3901209c8c", size = 354370, upload-time = "2026-09-11T19:04:36.158Z" },
    { url = "https://files.pythonhosted.org/packages/47/75/5a9942446647202beb7b4d150891bfcb78fb112c73862484bbe4cc031092/contourpy-1.4.0-cp315-cp315t-manylinux_2_26_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:bee6ff96653e0807cd0f8eaef00174a031e3a2effa5c20f49a5a8d574b05af23", size = 402340, upload-time = "2026-09-11T19:04:37.914Z" },
    { url = "https://files.pythonhosted.org/packages/c3/4f/bfdb0c67775a584f957211936661289789c4d0ec3e988bca2c8c02f8090e/contourpy-1.4.0-cp315-cp315t-manylinux_2_26_s390x.manylinux_2_28_s390x.whl", hash = "sha256:a58b5f130afec61a093d743cdda435cc4047748b6791627e34a68f41ec3a9b07", size = 410721, upload-time = "2026-09-11T19:04:39.925Z" },
    { url = "https://files.pythonhosted.org/packages/65/d3/dddf13d6bb26e145c99debd1f2695018b5f3e24452dd9bfc9904c9d2ec89/contourpy-1.4.0-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:b9dc493e7924e5aa32d89d0b8e50986280f3d4b284968a792787bd7bcffd3cad", size = 382604, upload-time = "2026-09-11T19:04:41.793Z" },
    { url = "https://files.pythonhosted.org/packages/37/b4/89f0a5f6c6ccd322eae2704c7e933c82a4e594a61773933b4b0a18646866/contourpy-1.4.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:c927ec747633e68c9920bcaad48b0bcefe648812b822f18c34e2d0e2270a3d2a", size = 1354996, upload-time = "2026-09-11T19:04:43.856Z" },
    { url = "https://files.pythonhosted.org/packages/5d/29/fc91cc1ac6f3b591a269f4357b656d6ed0c39eb17c148f41f6da2f9729b9/contourpy-1.4.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:80c7fc8e7ac217777ce7ba2db3cf8478652b5a4b335283111012ff9eaac9d842", size = 1425030, upload-time = "2026-09-11T19:04:45.981Z" },
    { url = "https://files.pythonhosted.org/packages/d8/b8/bb129f524210c5d3eb8616876e02af280fba8b5554e0ac1afad80b51e06b/contourpy-1.4.0-cp315-cp315t-win32.whl", hash = "sha256:90feb8da006803a95ba573fddc9536357d0c3faddc3a4c9e22816ca49af52878", size = 371854, upload-time = "2026-09-11T19:04:48.106Z" },
    { url = "https://files.pythonhosted.org/packages/d8/b1/bc774d9d200cfc4f073bba78b1bb1cb3b55bf1c8c345eae41fc2db510459/contourpy-1.4.0-cp315-cp315t-win_amd64.whl", hash = "sha256:de503609fdb71f597634ca64fb4bd2f13d27c97f140e912b1e8ed93544840df0", size = 262450, upload-time = "2026-09-11T19:04:49.502Z" },
    { url = "https://files.pythonhosted.org/packages/54/bf/eb4ff492e1c3d027617b5a20e4e6d63a035b41b8cf77a95950159556a3a5/contourpy-1.4.0-cp315-cp315t-win_arm64.whl", hash = "sha256:78ed5c5f962b3e156109f0531b174a65ba80d13cc681a70227b12524c162e184", size = 587064, upload-time = "2026-09-11T19:04:51.148Z" },
]

[[package]]
name = "coverage"
version = "7.16.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/2f/55/d1eaf3e73781174340a00dc1ba2aee8a65f82fadb18e2797b192b6b3925b/coverage-7.16.2.tar.gz", hash = "sha256:ca64d9f1f384f151b9511bec01126072acd2f313439f8ed015a22d8790aab6fa", size = 971999, upload-time = "2026-09-27T12:29:01.118Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/5e/2c/f8296c63c5d542f3d21aed685e56b7031a419037d155bb3382fc0940d249/coverage-7.16.2-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:218d742afca2b5ad5ca759e93eddedfbcc6eadf8322f080dcefc40b7bd4e2d48", size = 223969, upload-time = "2026-09-27T12:26:16.753Z" },
    { url = "https://files.pythonhosted.org/packages/90/23/6f3dcb1423a0d43216e402ea1746e4a7c7c44f38896b97dd573790f56a40/coverage-7.16.2-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:a9a638be322a8d76a41cdb17781c7f82aaee6a66493d8ffb7e2c09ee22423d99", size = 224328, upload-time = "2026-09-27T12:26:18.15Z" },
    { url = "https://files.pythonhosted.org/packages/ac/7d/8f3b6dc920e3fc6732f7678785a2091db439f186afbec30dbf2214d9b1f7/coverage-7.16.2-cp312-cp312-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:724bd0f1e81856b35e59fc98cf7b4e544a3cb662e4e0864dca73d4326ee9d808", size = 255832, upload-time = "2026-09-27T12:26:19.799Z" },
    { url = "https://files.pythonhosted.org/packages/d1/36/6c45f15be4eca4ac1062c6a55a323286494c99726a7e58951fe85967ac08/coverage-7.16.2-cp312-cp312-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:5375ebd99038021b35e99dc88255022912c06565d316212f4a576e4b08d30f5d", size = 258571, upload-time = "2026-09-27T12:26:21.199Z" },
    { url = "https://files.pythonhosted.org/packages/34/fb/b54cbeba3ad89082c2e441278681859e538322cc34b84b2af7ebff00080f/coverage-7.16.2-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7a076277ca9f5750cc230f0f578ebd2620cec60255b25707361699fef6fb465c", size = 259680, upload-time = "2026-09-27T12:26:22.822Z" },
    { url = "https://files.pythonhosted.org/packages/6e/a2/0dc65ec3d61930e1e4c2e371763b15eb4290896eb343a12d5d3091308116/coverage-7.16.2-cp312-cp312-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:58d4a54c6ea672afef66d49be922a2c69826c5ae1a42a9cd94f0c9c2bacdf800", size = 261945, upload-time = "2026-09-27T12:26:24.336Z" },
    { url = "https://files.pythonhosted.org/packages/d6/93/5fad7a61f2c14e08e98946fc31c1c7ffc1195061bf3fdc351db3be77a863/coverage-7.16.2-cp312-cp312-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:0dcbcfcc059117284c603ff8cb61a65872512882f84a8cf0339241f7f7c2f148", size = 256191, upload-time = "2026-09-27T12:26:25.89Z" },
    { url = "https://files.pythonhosted.org/packages/2d/47/74e5de9227b939ece9f64e729645ddc4296bea10dbfa98721c1333c8be2e/coverage-7.16.2-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:afdf43b72ef3876c1fe66423b91466e37877c9e81e8cec70542b7e8525b9d1b7", size = 257610, upload-time = "2026-09-27T12:26:27.35Z" },
    { url = "https://files.pythonhosted.org/packages/13/fe/2cf28d40b43645d1b72388fe3ee7f7c747533a6a9557bb8c24a7ae74fe1a/coverage-7.16.2-cp312-cp312-musllinux_1_2_i686.whl", hash = "sha256:9acc7f7ec4a1b5f89bd929fde5b8a714f6fafdc6cc18725413d510aa082b47ad", size = 255757, upload-time = "2026-09-27T12:26:28.949Z" },
    { url = "https://files.pythonhosted.org/packages/d7/3d/7c149fd99fc8bbc39c80db5e688d1d39fd040be2ecb78b8335a51a55b9c0/coverage-7.16.2-cp312-cp312-musllinux_1_2_ppc64le.whl", hash = "sha256:80d3f7b48d43ee8fc5e8707a8adb43d743a5a1a85256c25a24f9d6d0e2238fa6", size = 259822, upload-time = "2026-09-27T12:26:30.515Z" },
    { url = "https://files.pythonhosted.org/packages/e6/3f/b283fce09d5995e227bd8e513358dd7471bedc0f78abc85a925ebdb0a2f6/coverage-7.16.2-cp312-cp312-musllinux_1_2_riscv64.whl", hash = "sha256:126d1af8804d7224421fe991ff65d3ce649081560df7a98b1a5ffff07f9923bd", size = 255325, upload-time = "2026-09-27T12:26:32.037Z" },
    { url = "https://files.pythonhosted.org/packages/bf/91/f3325edf0c4223fb1fe1532b8dbef2a1d2f729459a9a7d1a44d073bae534/coverage-7.16.2-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:c19cd6d025c1673f22afcd22c7df8a662d779e05d8e3fa6820c22afb895b0206", size = 257191, upload-time = "2026-09-27T12:26:33.525Z" },
    { url = "https://files.pythonhosted.org/packages/c4/89/21eb5e83ecf2eed523c4eb3d65ae513cd082c8fd1b6deb34c4cb6c332f97/coverage-7.16.2-cp312-cp312-win32.whl", hash = "sha256:152877cdc8a07264882cfcd503ba56a3ef6cba56a70e8c70f6eb8ffd7384789a", size = 226034, upload-time = "2026-09-27T12:26:35.021Z" },
    { url = "https://files.pythonhosted.org/packages/db/de/e3ad6d864c0833624b4f1f9b53f9e58e116c945e5e965c3f1e172c5e84cd/coverage-7.16.2-cp312-cp312-win_amd64.whl", hash = "sha256:e6c52d3307824ff93b39efd99e4185d557db40bd841452abfb32e5d9151ca162", size = 226569, upload-time = "2026-09-27T12:26:36.604Z" },
    { url = "https://files.pythonhosted.org/packages/3e/c1/bccc58ebe5489cc70628f635c1932fd371f5d7da850dbcf960f95f4c4afc/coverage-7.16.2-cp312-cp312-win_arm64.whl", hash = "sha256:a678c0b6b22086ec2427359d22e37445d4a792f5fdbbc744112c7dade65cad02", size = 226372, upload-time = "2026-09-27T12:26:38.406Z" },
    { url = "https://files.pythonhosted.org/packages/f0/f6/8eb4f220ef24f84fb27d852d4f9bf83e0c73ec1a4a08dd9a87e3f4529739/coverage-7.16.2-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:1a37c6e478cf687e1aa30a593d19c92c02fad9d122b51ab73f51b8dc7a0c0fc9", size = 223993, upload-time = "2026-09-27T12:26:40.164Z" },
    { url = "https://files.pythonhosted.org/packages/40/23/d4bbaf0c154e0b0c2b5264890dbf6ef098dcb50ec8f2469be9490d191660/coverage-7.16.2-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:0993d0e90858c03943d3cb152e068a20dd4707924deec84dd2230261baae3b1b", size = 224368, upload-time = "2026-09-27T12:26:41.762Z" },
    { url = "https://files.pythonhosted.org/packages/7f/48/fc1e88fd571ec5cb38150b7f89f7696ca1bdf9920e01432febb69774cc85/coverage-7.16.2-cp313-cp313-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:bb2fc905bbf4e6b7f40806ea79e31515abf6349594cdf0adf27c4215f0463204", size = 255358, upload-time = "2026-09-27T12:26:43.442Z" },
    { url = "https://files.pythonhosted.org/packages/1d/56/6785397d07c29c8e70fbb9a07e97d062b43c21ffc5f12385917847f09f63/coverage-7.16.2-cp313-cp313-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:4358b9c8c0125b460407f3017c6cce8156e904b32772c5630d27112f52bdbfe5", size = 257955, upload-time = "2026-09-27T12:26:45.725Z" },
    { url = "https://files.pythonhosted.org/packages/27/3b/c8cdd07721e5f99abd81cea970d971997f99bf158c0b85f51bd284179c8b/coverage-7.16.2-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1f15254427c9b33eedac4f198eaf9e356eb4f6214551afb43da6194a2c088ad7", size = 259183, upload-time = "2026-09-27T12:26:47.208Z" },
    { url = "https://files.pythonhosted.org/packages/9b/11/606b192fe43d32574ec6238549d48de588fdcc18485682a5ec0a8ac357f2/coverage-7.16.2-cp313-cp313-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:9a75a4704ff640e46170042eec1f984385a121227c505d5a16ad8e495f452541", size = 261325, upload-time = "2026-09-27T12:26:49.084Z" },
    { url = "https://files.pythonhosted.org/packages/67/90/eea481f8b0305ceeb33f081a5f47e298391dbd1b589de0c4b3b3aa50d3f2/coverage-7.16.2-cp313-cp313-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:14253fc7bb15749b849795a06f5d3b6d8bc3fb8a4b5ddc341faf7a89dce205fc", size = 255531, upload-time = "2026-09-27T12:26:50.509Z" },
    { url = "https://files.pythonhosted.org/packages/6b/be/dedbf9aea1457b120c27ac10b8fc2a357f37fa2b54c3e7286d42980a0a2a/coverage-7.16.2-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:921415102a90637fcc2e3f169f61dad7699ecf690e8639fc21b813acbedc0967", size = 257329, upload-time = "2026-09-27T12:26:52.005Z" },
    { url = "https://files.pythonhosted.org/packages/fa/cb/b25c19d5bb2bd0f2e4e27fe8e2ffcae80c7a91ae181c0dc749ed60e9b1a4/coverage-7.16.2-cp313-cp313-musllinux_1_2_i686.whl", hash = "sha256:cce2bc991293f15cc4084ca116827b5900c5f34e1a54dfe83f10ab5c43162eb7", size = 255294, upload-time = "2026-09-27T12:26:53.634Z" },
    { url = "https://files.pythonhosted.org/packages/5f/a2/892c5c5f4ad44b7b2ca009aee705191f3f268f15052244f2f9e3539b2e35/coverage-7.16.2-cp313-cp313-musllinux_1_2_ppc64le.whl", hash = "sha256:e1fa594c887365b69745f25a416806e61085dd07b94c9eae68a6e20730629b23", size = 259444, upload-time = "2026-09-27T12:26:55.243Z" },
    { url = "https://files.pythonhosted.org/packages/ed/99/a562537deba0a3e370182ae71c149be796c39d8087365f17a09188f27145/coverage-7.16.2-cp313-cp313-musllinux_1_2_riscv64.whl", hash = "sha256:11e597173af1dc33d5f8a7332ada544199269a223af1ee1770ddd5e245ad0fe8", size = 255111, upload-time = "2026-09-27T12:26:56.851Z" },
    { url = "https://files.pythonhosted.org/packages/2d/20/854ec68641a9b3362ff068a32dfa41637299761617ef253791dbade6fc76/coverage-7.16.2-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:3e7f99698ba3a7d13988bdd984b7ebf13af4dbe2166dc8502eef90d77603b0a4", size = 256882, upload-time = "2026-09-27T12:26:58.41Z" },
    { url = "https://files.pythonhosted.org/packages/db/0d/748e4518b0ac0f9ff2687c248a6e5f8c0737306e709372632a2556f84443/coverage-7.16.2-cp313-cp313-win32.whl", hash = "sha256:f80bd9f9633eafc73d0a913ba2645c96ba58bba1befc30590f7c0fbfde59d865", size = 226045, upload-time = "2026-09-27T12:26:59.983Z" },
    { url = "https://files.pythonhosted.org/packages/31/fa/6e46edba66a183fe4d99d4bb52c173287e9b8dddabe0888d24cb8210e580/coverage-7.16.2-cp313-cp313-win_amd64.whl", hash = "sha256:8be099e979fc42559328a21828281b4578304191ae46ed4e80a407048a82eee6", size = 226581, upload-time = "2026-09-27T12:27:01.494Z" },
    { url = "https://files.pythonhosted.org/packages/1b/d9/9ef6845367600b336ff75d000444a0d32497d6972c833141bd39356abf68/coverage-7.16.2-cp313-cp313-win_arm64.whl", hash = "sha256:28ff850182a67d117990fa2ce5ea1032836d8c9630dae867e8bdd3bff4533b79", size = 226409, upload-time = "2026-09-27T12:27:03.116Z" },
    { url = "https://files.pythonhosted.org/packages/59/4c/577fc0803dab4155dcf808faffbdd7b159256781c0874a8586e17b81b149/coverage-7.16.2-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:4ee546b9e4872ffa194bf07ac87bfa1202ebb824d0795dc1ef22f175545ca90a", size = 224138, upload-time = "2026-09-27T12:27:05.141Z" },
    { url = "https://files.pythonhosted.org/packages/75/9e/e3785ba3ecba2bd11efc74bfe2801ca4b78c4480b15a375648d809a59da3/coverage-7.16.2-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:a2fac6895eb299a2e52d7bbb8fb3903502b9da8d3f5309ceb16ec40c646b58ee", size = 224445, upload-time = "2026-09-27T12:27:06.805Z" },
    { url = "https://files.pythonhosted.org/packages/f0/d0/963ff22d3fd27117da3b8cc442f5bdc91196f783321e1a8ff0ec43476772/coverage-7.16.2-cp314-cp314-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:57ff3783f99d75a1e81dd56a9737eb5665e6736a5d93258ba596b6dcad8fd05b", size = 256112, upload-time = "2026-09-27T12:27:08.43Z" },
    { url = "https://files.pythonhosted.org/packages/a8/d4/a306940c81c6ae759e82fff27d20b7fdc6896e422b821f51313cce212b6c/coverage-7.16.2-cp314-cp314-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:35f37886699cb9abd29958247d718628d5bc6f39e623dff66a09e546c42a7e03", size = 258727, upload-time = "2026-09-27T12:27:09.927Z" },
    { url = "https://files.pythonhosted.org/packages/b9/a3/d3d99d93b02517087aa05bc0cf2d04d372956b849e5443e059079901429b/coverage-7.16.2-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0fd7a86fdda7cb6d616d178654bd0ad6bc0f3f33c2e478aa598500a1a9e34eda", size = 259909, upload-time = "2026-09-27T12:27:11.55Z" },
    { url = "https://files.pythonhosted.org/packages/08/44/39dd599181726758dd185ae4dc0c0ab3aeabf7ca70e68e145060feeaaa16/coverage-7.16.2-cp314-cp314-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:ac0f3b379c94acc2f7dce5f5f0b24d44fa1cc6a509717ef83dfee07450c2117c", size = 262481, upload-time = "2026-09-27T12:27:13.17Z" },
    { url = "https://files.pythonhosted.org/packages/99/e8/91ee43f6ded411460c359d7e1aebde4d6fd8f00a2e5394182d9d212eb23c/coverage-7.16.2-cp314-cp314-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:7d0732c83746bc24123c581a85d9dd96b70ddb538c9076020aa1a041790361e9", size = 256012, upload-time = "2026-09-27T12:27:14.91Z" },
    { url = "https://files.pythonhosted.org/packages/11/8c/e9499ddc33197bd7eabcb1118ca81756fc874457b324e2b479a4804b2ad2/coverage-7.16.2-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:7b451c68218c150f616bc9649783ec8de76a59792c759b43aa0c9c0466a465e4", size = 257898, upload-time = "2026-09-27T12:27:16.588Z" },
    { url = "https://files.pythonhosted.org/packages/5f/6e/c081cb5991a0afba99f9c4ad6c74a5fce9513a38ddc64e3e6680c6fed9af/coverage-7.16.2-cp314-cp314-musllinux_1_2_i686.whl", hash = "sha256:a56ac4fa5a75c7e182e8f62600cfb4aff43c5ed7356a034f3557659c3bec1d90", size = 255938, upload-time = "2026-09-27T12:27:18.19Z" },
    { url = "https://files.pythonhosted.org/packages/b2/42/1c3d819e8f9b6eb01c2fe90874d67a8882adb9507e0bbb09361ed131ea89/coverage-7.16.2-cp314-cp314-musllinux_1_2_ppc64le.whl", hash = "sha256:4cc4f73aa3fabc36e32046d6cd2971405948d8a903636508a3d3b2f9128b3a95", size = 260368, upload-time = "2026-09-27T12:27:19.903Z" },
    { url = "https://files.pythonhosted.org/packages/19/4f/d70eac07901fd587b6ab05e659b52afe13959992aa5113bf6cce059cc572/coverage-7.16.2-cp314-cp314-musllinux_1_2_riscv64.whl", hash = "sha256:723dcdab91357159b722935b500ee8abc0a66c8c432e1e9fabf4cc7598952de8", size = 255620, upload-time = "2026-09-27T12:27:21.621Z" },
    { url = "https://files.pythonhosted.org/packages/34/5e/6d87af88317d3d9a9b18a9ca1bc1673eb516917f296e579d0d4a55cb3490/coverage-7.16.2-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:5397e21a90dde0e9c6896b77ded8f0be26b66f8b22b33aed41f6043ed95d55e6", size = 257521, upload-time = "2026-09-27T12:27:23.358Z" },
    { url = "https://files.pythonhosted.org/packages/79/bb/90c2641170d2fa1a6757b3f8450ba2740197317b0ddd749e9604b914e886/coverage-7.16.2-cp314-cp314-win32.whl", hash = "sha256:848893e1d361448c113dc2f0913503522a6f7be231d0e38333d2a22d9698a011", size = 226248, upload-time = "2026-09-27T12:27:25.153Z" },
    { url = "https://files.pythonhosted.org/packages/30/08/d8d0478bb02c8eb0ae20a496fc80c40fcf4d3450bd184300d682ba2d28a6/coverage-7.16.2-cp314-cp314-win_amd64.whl", hash = "sha256:5a27b731c171e43dc8b5f32b76a5051dde2ec9b9366c87028f08a7088ebc2c7b", size = 226732, upload-time = "2026-09-27T12:27:26.907Z" },
    { url = "https://files.pythonhosted.org/packages/32/3f/0001da22155b0a8ce063ec0f7e64ecbe17b373f306e7a74435f6d6accb72/coverage-7.16.2-cp314-cp314-win_arm64.whl", hash = "sha256:1c569a9fd25505f1cd6bea90588818f90373ce90e2632e2cacf19ddbd6e14fdb", size = 226645, upload-time = "2026-09-27T12:27:28.588Z" },
    { url = "https://files.pythonhosted.org/packages/d7/85/6d8813aff9b8b8586691a9d33c43c5604f7227622574da7cdc3d91a86861/coverage-7.16.2-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:d93db87adb6b1c1b408dce4763314b55d76a9f589e96783a84ac9e7689e48bdf", size = 224871, upload-time = "2026-09-27T12:27:30.32Z" },
    { url = "https://files.pythonhosted.org/packages/5c/70/444f3a4981ac2cda40fdcf4cc9b56a4e1a33c222abeb33e51ed3e3eb2a6b/coverage-7.16.2-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:aa62c85046473959c13ba9edca9dc90a77d5c1095b1ba313556314d77fe5b036", size = 225123, upload-time = "2026-09-27T12:27:32.33Z" },
    { url = "https://files.pythonhosted.org/packages/d0/c1/980681cd7b33eb66ac835044116ef0a92e11fcc7bdd866cc89d10b1130b9/coverage-7.16.2-cp314-cp314t-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:db76506aa5416081f3e8974ae0f7965c58ada0bb0ef7339ac86099588dbb20d3", size = 265049, upload-time = "2026-09-27T12:27:34.085Z" },
    { url = "https://files.pythonhosted.org/packages/b2/e3/87679875c33bb2191f0f05544a1cc9adcc940fe0c35443a10f2df753dde5/coverage-7.16.2-cp314-cp314t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:a0f2285329dac10ab08f79cb11f5692c497018e6c7c511f95e6fd63a70b8f831", size = 267717, upload-time = "2026-09-27T12:27:36.025Z" },
    { url = "https://files.pythonhosted.org/packages/76/64/5d372776d6eb523d4e93bafba2253f96984e3b18261c4cc56a50863c6d0d/coverage-7.16.2-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:382d3346d56b0eec1b793d53a4c88799c8053f516aa3a8d7c44315696954bacf", size = 270047, upload-time = "2026-09-27T12:27:37.96Z" },
    { url = "https://files.pythonhosted.org/packages/be/c1/44082ff0cbf9f97d0043f57970a71204097ec7ba606361a9fd2065393669/coverage-7.16.2-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:648352b94507179d82637292e7ae8802508d95f78e2f00a705a50b6c48011681", size = 271360, upload-time = "2026-09-27T12:27:39.766Z" },
    { url = "https://files.pythonhosted.org/packages/b8/17/9a215efe25b5e0ecc87c89dbe525c4a87d14d87c8c0c7316ef140a5f6f3e/coverage-7.16.2-cp314-cp314t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:fb2bde05838fffae1a1bf75e5d411a6cac3e4e9bb97e6640fed8cd47888b33f0", size = 264736, upload-time = "2026-09-27T12:27:42.072Z" },
    { url = "https://files.pythonhosted.org/packages/a2/da/7f0a31af8e448107d4d32844bd684757f51ea907bc0c68c8fd537b2123ff/coverage-7.16.2-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:6a75180829efb8ae62b4aded25be6ddca1c888d138d2d82e21d93bfbd88f41cb", size = 267600, upload-time = "2026-09-27T12:27:43.85Z" },
    { url = "https://files.pythonhosted.org/packages/dd/a4/3bfecbd3366b775bacdcb3330394d356cf384b5d8f5b2146ac4b14b252b5/coverage-7.16.2-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:99704f73721e23859112072d522076e11c31744fc96b5652e5dd2018aa4359f7", size = 264767, upload-time = "2026-09-27T12:27:45.768Z" },
    { url = "https://files.pythonhosted.org/packages/b8/3f/5d62163732d87e4a0c4710a0eab30f0fd6a2d480112abe2029f014fe8c9d/coverage-7.16.2-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:29309ccc86b7f33df7db12813c299f215bbbc470ed6292d0bedd63ffae1ebf64", size = 269026, upload-time = "2026-09-27T12:27:47.787Z" },
    { url = "https://files.pythonhosted.org/packages/49/4d/8e4579f225426535085a9be371cc75e3b026d058d679b80affbdfb4c3ef0/coverage-7.16.2-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:30c1b65d529e46569899fadca59e4a87c1faf2886923f1307ba61e654d4f3c20", size = 264147, upload-time = "2026-09-27T12:27:49.681Z" },
    { url = "https://files.pythonhosted.org/packages/d1/36/ef1f77e2c3f7bb03c2b13b9a2006f88700fdd75535ef158d70049f425c1c/coverage-7.16.2-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:dcf4bc2aab4e16b1c4c0c2005918f23a7dd5d7821ddae82caed9e3342dc2fcce", size = 266376, upload-time = "2026-09-27T12:27:51.551Z" },
    { url = "https://files.pythonhosted.org/packages/be/79/0cb2bf4428830dec971c718c2c841a039c084415c99e67281f5a72841aab/coverage-7.16.2-cp314-cp314t-win32.whl", hash = "sha256:a9cd3de0a5bfe7b0e21ee10e1a14e3d61bf52efc88217ab1d95d6ace6970bd46", size = 226585, upload-time = "2026-09-27T12:27:53.945Z" },
    { url = "https://files.pythonhosted.org/packages/3c/f9/da17121c16667fd84998e972200ae226a41540f6ea4795776c6d99e8976f/coverage-7.16.2-cp314-cp314t-win_amd64.whl", hash = "sha256:611a44e5229a59d7483ce830160e1a0e85f700562c7a5651c7c63fb8f4eb528c", size = 227378, upload-time = "2026-09-27T12:27:55.778Z" },
    { url = "https://files.pythonhosted.org/packages/74/89/01179c62d1b7e6e33bd5001566b02d7f778cf33d3ec1e81e94ca170c517f/coverage-7.16.2-cp314-cp314t-win_arm64.whl", hash = "sha256:22957cef43ce038641de78ba995de7568d2d6a37c6ddbf7fa0fd7d1ae2344d91", size = 227064, upload-time = "2026-09-27T12:27:57.496Z" },
    { url = "https://files.pythonhosted.org/packages/4c/57/52935003c3f627ba6e5203d7179aad32448c10899663a30336aba8e81a2c/coverage-7.16.2-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:414c26dfdb96aac2d570a54e03008f001e32eb2d413705365503648c6bd361d8", size = 224140, upload-time = "2026-09-27T12:27:59.343Z" },
    { url = "https://files.pythonhosted.org/packages/31/38/df472520f3e626524d7e2fc9d6da0afe7895a2f1489d36b48af8ca40bb41/coverage-7.16.2-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:00d3eb96e9988c45f50cccd1f1496571ac5c1f91386ac02c4d55516eeda19a24", size = 224449, upload-time = "2026-09-27T12:28:01.299Z" },
    { url = "https://files.pythonhosted.org/packages/0c/aa/3be084d5b82e63ccdad4ed751e4acbae294673573e30481d29f8b7402eec/coverage-7.16.2-cp315-cp315-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:4dbbd1155ca46e6e0b6b89d204428c56ef6a459af21333f365d135a2820e5a09", size = 256060, upload-time = "2026-09-27T12:28:03.185Z" },
    { url = "https://files.pythonhosted.org/packages/de/29/48fca82a7ebf7ff7b2e35019cc9537e7f65e4d2aa1215cc5a8792c989251/coverage-7.16.2-cp315-cp315-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:8fc15cc8d0d06e873c00ef18e1372d605f9aaf3de27d8c24e50782e75bc8b843", size = 259106, upload-time = "2026-09-27T12:28:05.15Z" },
    { url = "https://files.pythonhosted.org/packages/06/3d/b2d5986f2dd53fe201aa1be2e4ab204fa1aed5101e67c0dbbb419b850aee/coverage-7.16.2-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:9c6afdd69218202bc1758c9a14b86b8cf1084f37ed2ca143e567a103772b16d1", size = 260674, upload-time = "2026-09-27T12:28:06.868Z" },
    { url = "https://files.pythonhosted.org/packages/ce/7e/b50160be3506ead12e6480d14279af7f0f17627694300a2d1fd2c42d2ff5/coverage-7.16.2-cp315-cp315-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:aba5c63b7afdc749cc9eae943d5b868cba2b261a176378fa1c5a30bc8bc89982", size = 263139, upload-time = "2026-09-27T12:28:08.771Z" },
    { url = "https://files.pythonhosted.org/packages/14/5e/7c805ac9a32606de1399bd7e9bd375aa2f973dc61b12680d9e6403c2e891/coverage-7.16.2-cp315-cp315-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:9174f0af24e5eff248b9dbfe76ec5275a3d19d37edbc2810543f12cf97347a34", size = 256591, upload-time = "2026-09-27T12:28:10.842Z" },
    { url = "https://files.pythonhosted.org/packages/ab/9e/76f1ed129a2daf658a3ea17122824cf2e3b91fea0460d8d3664fc5a61018/coverage-7.16.2-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:80e9fdb4c3d926b6ba721d4bf7435bdb869c3527ae7803290361d0ab73db13b6", size = 258708, upload-time = "2026-09-27T12:28:12.962Z" },
    { url = "https://files.pythonhosted.org/packages/5a/b7/8d62e75f48b527619239a65294f842d4b7fd02a0839d43ae1de80184e2df/coverage-7.16.2-cp315-cp315-musllinux_1_2_i686.whl", hash = "sha256:7b3bce4a0d05401d70b7d0d5ca783e686bc9d30e81dbd7d980d532609bf809e4", size = 256562, upload-time = "2026-09-27T12:28:14.934Z" },
    { url = "https://files.pythonhosted.org/packages/b8/8d/0a15f95c3afb78e947c52644786ba4bc9de259905687dd720d5e6fae2e76/coverage-7.16.2-cp315-cp315-musllinux_1_2_ppc64le.whl", hash = "sha256:44f21e407b278efdfc1ee5e481e00518bd1d500310a30a5fbf2bcbedfef4aaf0", size = 261077, upload-time = "2026-09-27T12:28:17.215Z" },
    { url = "https://files.pythonhosted.org/packages/25/00/88389987305a47d732866c07c8a500000ab574df9505e3114ac69c8d027f/coverage-7.16.2-cp315-cp315-musllinux_1_2_riscv64.whl", hash = "sha256:59c3926585e1cd1f2190f4b2ac9014de1bbeaf0d5d0587b0dc6b0aa90d17896a", size = 256034, upload-time = "2026-09-27T12:28:19.08Z" },
    { url = "https://files.pythonhosted.org/packages/92/02/34d079d4952ad461bde037d353f9a6e037a7edc45fe0f9ee8781ff73f028/coverage-7.16.2-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:066429634299e14dd2d511e1e85f8f9cecc500781f6b41907c0dd6f1baea7e63", size = 258034, upload-time = "2026-09-27T12:28:21.242Z" },
    { url = "https://files.pythonhosted.org/packages/f6/d8/3e59a62879285b464ec1b10fd824fbc1af9ce66e842cd39974f80a0becc4/coverage-7.16.2-cp315-cp315-win32.whl", hash = "sha256:893ea9cf86cb8d2546812ac93d973aaf2ee1fb45110a873b014214fd23e3725e", size = 226252, upload-time = "2026-09-27T12:28:23.102Z" },
    { url = "https://files.pythonhosted.org/packages/f4/e1/128026e1b2836e9ad6b219207ba9edf1c5e0088a7869e23088aee7fbbe7a/coverage-7.16.2-cp315-cp315-win_amd64.whl", hash = "sha256:01c6908bc613b420c26c818fe948e1b97dfd041a53c98b01c63bd8321f5c9aae", size = 226728, upload-time = "2026-09-27T12:28:25.21Z" },
    { url = "https://files.pythonhosted.org/packages/a8/f4/c9fa8e7cf525ca7748ac52b0ee89331d13fe09808e45c679830708782e90/coverage-7.16.2-cp315-cp315-win_arm64.whl", hash = "sha256:967d72c835d7a8cf0af99ec813a2d06e3db6df706402f1fe85b31b437645f495", size = 226648, upload-time = "2026-09-27T12:28:27.136Z" },
    { url = "https://files.pythonhosted.org/packages/a2/13/e96b045447a856666f36f9c653e2a80bdaa732aaaf72412b19aa2c26a473/coverage-7.16.2-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:98d9c97f51b334b0adce7b964442a9af33c1a00c6ac856984cc5dc8d18f81c75", size = 224858, upload-time = "2026-09-27T12:28:29.169Z" },
    { url = "https://files.pythonhosted.org/packages/23/90/087f6ad1bd3df059632ca3407a4e6552ed1053ee35354de0a771acf35423/coverage-7.16.2-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:3e861f1071dcc2fec1e88bef0920f6b1eaa66a143555b4f8ab79ba2b0f30ef55", size = 225139, upload-time = "2026-09-27T12:28:31.131Z" },
    { url = "https://files.pythonhosted.org/packages/7e/8e/285dcef0184358044e7cbcd810a1bdc9566bc620f54702d605477155df4a/coverage-7.16.2-cp315-cp315t-manylinux1_i686.manylinux_2_28_i686.manylinux_2_5_i686.whl", hash = "sha256:fb9d92ecfe2d5b494367c67f7446f8b75b68d8d0c8cf3bc3e6997478be25d9e2", size = 265090, upload-time = "2026-09-27T12:28:33.04Z" },
    { url = "https://files.pythonhosted.org/packages/06/b2/cc83f3a6e5789a4e89059c69555bc641c2efcde568405a1c06fc702951ab/coverage-7.16.2-cp315-cp315t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:eb57acff4a74246ae513c142d4b36e18c389c3aed8661914a53f7cd0071031b2", size = 268254, upload-time = "2026-09-27T12:28:35.135Z" },
    { url = "https://files.pythonhosted.org/packages/ac/41/f548c19530f5d66ac6e3c92bbcbc49da7261de3a458b9f3e54a3efb1a0b2/coverage-7.16.2-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:444889f7f66b74e4455c0a97e0e166dd41177f1dca8c0239a47cff25e05ba7e1", size = 270695, upload-time = "2026-09-27T12:28:36.959Z" },
    { url = "https://files.pythonhosted.org/packages/94/61/4dc27cf82ef96434d2874110ad0cc10ea4621025705dc5049862bd3bd181/coverage-7.16.2-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:a740ea6f083c6db7b926534d159508f80ba275ab35e722522de0d18d0f56e55f", size = 271853, upload-time = "2026-09-27T12:28:38.821Z" },
    { url = "https://files.pythonhosted.org/packages/38/29/bf8072b1b8bd5f2de8b21460a404460b1a2b97e80a9464c78ec0271f6199/coverage-7.16.2-cp315-cp315t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:8e209591f7c41ae4a9171335cf6156afda0b21de73b02f73f5aa95b2d5fbb08d", size = 265644, upload-time = "2026-09-27T12:28:40.815Z" },
    { url = "https://files.pythonhosted.org/packages/7c/2f/0aecb8721be5cdeb8afd9d6d9f6b463f074e4d8d37f00f4c42442522709f/coverage-7.16.2-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:396bb16e04ce04efbb3df91456ae4e3da918e69ecdf67fb711b0a0fdf35ccce0", size = 268530, upload-time = "2026-09-27T12:28:42.725Z" },
    { url = "https://files.pythonhosted.org/packages/ab/0b/92b4b7628268ee711249958e68fc0328779bd3d9a7ab4715379465aedb84/coverage-7.16.2-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:9cdf19874e0d247f32f03609200370343c3c7aa260b191d8c2bb251d36198283", size = 265154, upload-time = "2026-09-27T12:28:44.684Z" },
    { url = "https://files.pythonhosted.org/packages/7b/d9/41c95c1ab29b3dcd357cd1227181d1c98185632aca41ce670ce671b23a43/coverage-7.16.2-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:fd3d72233eb8b48acc94fa57d44e2d32ce8e7abed02882ccb6d855ccc4ed33ec", size = 269799, upload-time = "2026-09-27T12:28:46.672Z" },
    { url = "https://files.pythonhosted.org/packages/80/07/ebeb259aa5362b033a137b86d7274ff4b109d59be8cc9913889b783bf75a/coverage-7.16.2-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:bb4ffe96aa663cee727659db5a2afeb38c95f8677b747d447b90d6d4874ea2c5", size = 265196, upload-time = "2026-09-27T12:28:48.996Z" },
    { url = "https://files.pythonhosted.org/packages/b2/18/8437620f90d023680a072eee02f968055f3658bbfb7d386d0ea34cfb7f30/coverage-7.16.2-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:dba2edfb054f6d4a08df9d1637c39a5aa3865bca6617c13c86be21e45658a59c", size = 267266, upload-time = "2026-09-27T12:28:51.361Z" },
    { url = "https://files.pythonhosted.org/packages/28/6c/f08e8ee4293e6434035424180bef4d45e028e8ecc006c61bf9453e74405e/coverage-7.16.2-cp315-cp315t-win32.whl", hash = "sha256:251aed777c47c77aba047096d4542889db089227655711dfc2b9c54ef0e15e35", size = 226583, upload-time = "2026-09-27T12:28:53.33Z" },
    { url = "https://files.pythonhosted.org/packages/f7/fd/3f939c2847f4a72c20cff8b1ac33da78ea91a2d38d9b43336e60db719103/coverage-7.16.2-cp315-cp315t-win_amd64.whl", hash = "sha256:2aca0bdfa9e91621d5b09d815357bf63def4fc0e9cb66da67bf2cf93f3b1a6f5", size = 227374, upload-time = "2026-09-27T12:28:55.158Z" },
    { url = "https://files.pythonhosted.org/packages/5a/35/b98cdc354c952402132e675a87f2cc3227fb68f959c84aaa491fbe15933d/coverage-7.16.2-cp315-cp315t-win_arm64.whl", hash = "sha256:b88841e654f09732804809e435b3e005a929ffd9998b872b7b213957b8759cb8", size = 227064, upload-time = "2026-09-27T12:28:57.075Z" },
    { url = "https://files.pythonhosted.org/packages/3f/0c/7a64e1ac90541a8edf50daef0914848011fb057a5bf55284a4811e21939a/coverage-7.16.2-py3-none-any.whl", hash = "sha256:11d28e9123a9156cb405d8d27b44256c9a58fb5decc2073a8f17862057e3aa0f", size = 215754, upload-time = "2026-09-27T12:28:59.075Z" },
]

[[package]]
name = "cycler"
version = "0.12.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/a9/95/a3dbbb5028f35eafb79008e7522a75244477d2838f38cbb722248dabc2a8/cycler-0.12.1.tar.gz", hash = "sha256:88bb128f02ba341da8ef447245a9e138fae777f6a23943da4540077d3601eb1c", size = 7615, upload-time = "2023-10-07T05:32:18.335Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/e7/05/c19819d5e3d95294a6f5947fb9b9629efb316b96de511b418c53d245aae6/cycler-0.12.1-py3-none-any.whl", hash = "sha256:85cef7cff222d8644161529808465972e51340599459b8ac3ccbac5a854e0d30", size = 8321, upload-time = "2023-10-07T05:32:16.783Z" },
]

[[package]]
name = "debugpy"
version = "1.8.22"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/44/9d/3cb6693342acf96802dba89934a5b8da43c201d764ebd1f2c0514a3d42bd/debugpy-1.8.22.tar.gz", hash = "sha256:e489c7268e1c7b41e13b438d9c533d2a7af73fb59bf8cd30fead8286c1c39c4e", size = 1710877, upload-time = "2026-09-15T21:44:02.578Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/73/21/5c7f5c66eaeee57c9dadb0bbff22efddc8d99cdbd3d036c806175f1828cc/debugpy-1.8.22-cp312-cp312-macosx_15_0_universal2.whl", hash = "sha256:4ad076f4f66cb8acb79e4384d48b1ea60a0b1957aa0b1112d4887ea3a4df60e0", size = 2499375, upload-time = "2026-09-15T21:44:18.478Z" },
    { url = "https://files.pythonhosted.org/packages/7e/ec/7389798843643ea5bc6a08480ba1b855377c70e2ed90189c0a03594e401e/debugpy-1.8.22-cp312-cp312-manylinux_2_34_x86_64.whl", hash = "sha256:8a697acec45dbc70d17fb5d9f4f61989fc294d273c69de487fd10cb35fdd75eb", size = 4000941, upload-time = "2026-09-15T21:44:20.245Z" },
    { url = "https://files.pythonhosted.org/packages/20/f4/64ce7a2499550929e08654360b270409eeda3e321b7c27027d9c919aa36b/debugpy-1.8.22-cp312-cp312-win32.whl", hash = "sha256:12bc7f368182b517cf26c76a2393fff65354e365fa1552b6241e66edff17997b", size = 5359040, upload-time = "2026-09-15T21:44:22.218Z" },
    { url = "https://files.pythonhosted.org/packages/4b/fe/e7d3b72874cdd327bda295d1995a01e426857ae9cbaaba74fd997bc3afbc/debugpy-1.8.22-cp312-cp312-win_amd64.whl", hash = "sha256:371a4ba4a5975eb958393903f3254cf983da7b1c7c178b3f987ee427f42515e3", size = 5398304, upload-time = "2026-09-15T21:44:24.119Z" },
    { url = "https://files.pythonhosted.org/packages/6b/f4/fee6d40f5865aa84e1100c9df1a0f2cf8991776b61f11f433ff277df4415/debugpy-1.8.22-cp313-cp313-macosx_15_0_universal2.whl", hash = "sha256:c21dd7e1ec22556bb41dc3bf6b86c603e440ec889c4acb27d7206354b2106c54", size = 2493531, upload-time = "2026-09-15T21:44:25.835Z" },
    { url = "https://files.pythonhosted.org/packages/bc/4f/8df91270afbf61fc5ab202951f28451194a7eb093704b26da11cb0ecd308/debugpy-1.8.22-cp313-cp313-manylinux_2_34_x86_64.whl", hash = "sha256:c1ffb9953708b648ecf6acd2e5ad2c002bf68785ed618197dd4463a2a7226f39", size = 3994351, upload-time = "2026-09-15T21:44:27.31Z" },
    { url = "https://files.pythonhosted.org/packages/4f/11/2e34a4f21d6155b0c58003fd6fca9819df7d6fe7d7acd83b146b648a57ee/debugpy-1.8.22-cp313-cp313-win32.whl", hash = "sha256:ba810a66b437e3c43ca0ce0892404f010338286263ca8e5108442d76a9485337", size = 5359071, upload-time = "2026-09-15T21:44:29.064Z" },
    { url = "https://files.pythonhosted.org/packages/d0/f5/c2b3e8260388d7b76bc4e5a3a29648a0ca47dca6a2721d6549ff2d944eee/debugpy-1.8.22-cp313-cp313-win_amd64.whl", hash = "sha256:f49b1d6cecf326b63c06d7f517e4a6642777f758c58cb799e7bc5a6dd74721c2", size = 5400362, upload-time = "2026-09-15T21:44:30.857Z" },
    { url = "https://files.pythonhosted.org/packages/ea/95/d97240bb68b86db8d0a07602be068aae9e50f17063d696a4c6f619975311/debugpy-1.8.22-cp314-cp314-macosx_15_0_universal2.whl", hash = "sha256:e6744ac1850c73c2ba7b29a126cf9ab74efd1831190720e8fee17ef5389c8f5d", size = 2493148, upload-time = "2026-09-15T21:44:32.518Z" },
    { url = "https://files.pythonhosted.org/packages/70/9e/994fe1fb23dd4a5a8d059a0dc95da4b0821907200a61c2d5a4fdc21b6cf8/debugpy-1.8.22-cp314-cp314-manylinux_2_34_x86_64.whl", hash = "sha256:0c1104233340196e5cbf5514e7dfdbb98968e730cfd7fdd6f3d72a082be838a9", size = 3961025, upload-time = "2026-09-15T21:44:34.387Z" },
    { url = "https://files.pythonhosted.org/packages/37/e0/66319918883cf6dd6dea3805210c3cafd9e65dfaa6f8b852482cff10a026/debugpy-1.8.22-cp314-cp314-win32.whl", hash = "sha256:feea785c7bbeb8cfd5b01a63f9061c899dc468c8be81671141a29305774fa294", size = 5359408, upload-time = "2026-09-15T21:44:36.128Z" },
    { url = "https://files.pythonhosted.org/packages/94/53/5b4d91f7fffb9393ac907133201d1da0c070d57e463ee8e2ec1db3cb63b6/debugpy-1.8.22-cp314-cp314-win_amd64.whl", hash = "sha256:d593a330297332ec435f3965c448b6d500e03f33675cf2063178bc76377a788e", size = 5397429, upload-time = "2026-09-15T21:44:38.429Z" },
    { url = "https://files.pythonhosted.org/packages/24/71/580df4aed96c9b23c9cbb049907d8ac1347050afdb8f450df20649d51578/debugpy-1.8.22-cp315-cp315-macosx_15_0_universal2.whl", hash = "sha256:a9eca6ab09a61534e923064400081e016f7e1d8430cc6e8b7a9cecd2f59e2b07", size = 2493380, upload-time = "2026-09-15T21:44:40.074Z" },
    { url = "https://files.pythonhosted.org/packages/b0/10/a323945b0966e560c40fe48470d2847bfc7692a8f550d7086e9a28f5b623/debugpy-1.8.22-cp315-cp315-manylinux_2_34_x86_64.whl", hash = "sha256:b7dbde1fb822d100802d505b2aed6d0813b1a0a2015d495cb8798b2215d5d1e5", size = 3975456, upload-time = "2026-09-15T21:44:41.623Z" },
    { url = "https://files.pythonhosted.org/packages/ef/f9/4383635281999c3eaa44bf327de523ba42240b35eb87c1130adac4a829c6/debugpy-1.8.22-cp315-cp315-win32.whl", hash = "sha256:225d063f81708c2546999e7edfac0198b2d5c2f144797dc64858f867948633e0", size = 5359469, upload-time = "2026-09-15T21:44:43.234Z" },
    { url = "https://files.pythonhosted.org/packages/7b/14/4fe9f46a9c825c8cbc6dc4aebc2a885b0bceb37ce2a37699c170482e7a40/debugpy-1.8.22-cp315-cp315-win_amd64.whl", hash = "sha256:b17a4896520f1c6da09ce76ec8215df0b85b0b6f3617526a4c65c2315340875a", size = 5397869, upload-time = "2026-09-15T21:44:44.783Z" },
    { url = "https://files.pythonhosted.org/packages/56/3d/c7dc9f35bc9e22cdb53679f844bee40fd5cff871862f60595869a433400d/debugpy-1.8.22-py2.py3-none-any.whl", hash = "sha256:a9e9d3550e15ca479c59333e90845029190531f0cacfedab3b815a57bd913947", size = 5374857, upload-time = "2026-09-15T21:44:54.454Z" },
]

[[package]]
name = "executing"
version = "2.2.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/cc/28/c14e053b6762b1044f34a13aab6859bbf40456d37d23aa286ac24cfd9a5d/executing-2.2.1.tar.gz", hash = "sha256:3632cc370565f6648cc328b32435bd120a1e4ebb20c77e3fdde9a13cd1e533c4", size = 1129488, upload-time = "2025-09-01T09:48:10.866Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/c1/ea/53f2148663b321f21b5a606bd5f191517cf40b7072c0497d3c92c4a13b1e/executing-2.2.1-py2.py3-none-any.whl", hash = "sha256:760643d3452b4d777d295bb167ccc74c64a81df23fb5e08eff250c425a4b2017", size = 28317, upload-time = "2025-09-01T09:48:08.5Z" },
]

[[package]]
name = "fastjsonschema"
version = "2.22.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/33/a4/9473c7c3b87009d9c1d74034e4a0f6a35ff0d42dd0f9866d0c3ec4e9217b/fastjsonschema-2.22.2.tar.gz", hash = "sha256:72064e12356a7d6ef02165be2946b9abadbdf238536e07eb587e3dbaa33099cf", size = 385171, upload-time = "2026-08-15T19:47:08.853Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/49/82/2755c7c982086f00d4dab85bc120ec35045a9fc2191893a6ce79afe94443/fastjsonschema-2.22.2-py3-none-any.whl", hash = "sha256:0fb3915616adac85ccfdd737d26be1089845d2019819505b42d39888458f74d4", size = 27413, upload-time = "2026-08-15T19:47:04.406Z" },
]

[[package]]
name = "fonttools"
version = "4.66.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/87/b6/126c659ab7e0e03e01a5f5d223abf7b2c0691ae92718085a212a3924a2a3/fonttools-4.66.1.tar.gz", hash = "sha256:64967c6ddb0d4c610dfd8cb1485981b2d27972ddfb7d4bbbd9e199d2a089c450", size = 3694174, upload-time = "2026-09-29T16:11:53.706Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/06/1b/fcb22638f2f5918c855abfbab203701e4b03739953d26a59f3e6e59b8f30/fonttools-4.66.1-cp312-cp312-macosx_10_13_universal2.whl", hash = "sha256:8526b2b7ec4db6b81efb83438be52b1264eda9a4994d867163cfe8c65581ce8d", size = 3097433, upload-time = "2026-09-29T16:10:07.869Z" },
    { url = "https://files.pythonhosted.org/packages/7f/0d/f51141407f9a64efc9fb39b94b0194c4a99c1ffff50834e7ca7a3f1cdd53/fonttools-4.66.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:6946fe7bfb28590a1fd4061a17609c9a843952deb65dcf30d1fe725070c3e7a4", size = 2587566, upload-time = "2026-09-29T16:10:10.099Z" },
    { url = "https://files.pythonhosted.org/packages/75/c0/5810d73f9102eb1a08f26b8f7a6c22498622b43e05e684cd5ec602be8ffd/fonttools-4.66.1-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:09ae73bd219e1245debd8376077a0fa6e03175e255c4f51bae5f6a271bfe384a", size = 5416460, upload-time = "2026-09-29T16:10:12.182Z" },
    { url = "https://files.pythonhosted.org/packages/a6/6e/babde908b879a3b51ffc230919d06a804912559dd4cf8c94f3fa2af69fec/fonttools-4.66.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:7b8ff9e0edbcee2fbf7dff0c41b9041c1901c26acf64e23adb67495012df11de", size = 5397326, upload-time = "2026-09-29T16:10:14.133Z" },
    { url = "https://files.pythonhosted.org/packages/e6/98/8522cc7a5e5ad64a2b2b6e9598489809ed4956c532b887c65b131b8500b7/fonttools-4.66.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:38ce8f5fbd5c17dd2153d47d7c8d4108f3deda3f2b4a79b60ddc470a58faded3", size = 5353857, upload-time = "2026-09-29T16:10:16.375Z" },
    { url = "https://files.pythonhosted.org/packages/15/f9/ab87d67c23178886e57f24397b3113b4ac35297f086467c2c4d4231671a8/fonttools-4.66.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:8aed2bbcd6216253ef1b015763593365ee8084f621dfa53bb957c19d5e05f7cd", size = 5517604, upload-time = "2026-09-29T16:10:18.791Z" },
    { url = "https://files.pythonhosted.org/packages/d4/20/e126062610aea31919310b0b3de4d0bbe73ccbdcb3d0409cc52027db93ee/fonttools-4.66.1-cp312-cp312-win32.whl", hash = "sha256:9ea6c93091cbf83161a544388746a0911550bd98cb911faca3591cf5ead166ac", size = 2435084, upload-time = "2026-09-29T16:10:21.145Z" },
    { url = "https://files.pythonhosted.org/packages/f0/af/5c245a0587e5b7b3dd209f640b9f70d8e63404ad8dc93819ba578d685985/fonttools-4.66.1-cp312-cp312-win_amd64.whl", hash = "sha256:261d8dc95845e751f975fe8d6075600593ee253470d46d1b84801688051b09f6", size = 2486987, upload-time = "2026-09-29T16:10:22.924Z" },
    { url = "https://files.pythonhosted.org/packages/cb/f4/e410b8c913da5b3fdbb4d16db0f2d2a0952f59c4db8d52dcf2d421d82044/fonttools-4.66.1-cp313-cp313-macosx_10_13_universal2.whl", hash = "sha256:53e5854ea8003efec34adc0863c18ce91da923018354d27366f7fee7db928d7a", size = 3095249, upload-time = "2026-09-29T16:10:25.261Z" },
    { url = "https://files.pythonhosted.org/packages/5c/6a/275108baf41d9f2f4d1d77cf5f1e22200fe47efd5099dafabc3eba0b6197/fonttools-4.66.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:60f5ea17aed4262630afa43f26997ceabd6417fa05dcedf54c665f5a29193e18", size = 2587288, upload-time = "2026-09-29T16:10:27.101Z" },
    { url = "https://files.pythonhosted.org/packages/db/e7/11e5e6beb7e336d80f0ca870ae080033a91ebfe34fd5390dbcf78f8df56f/fonttools-4.66.1-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1801fdad5600118327171e0e8aa79f7cc48831dd55ab36998c9de03bd5ffe6cd", size = 5389836, upload-time = "2026-09-29T16:10:28.988Z" },
    { url = "https://files.pythonhosted.org/packages/4c/1c/6ec22372362b03350fe3da7bf33491a07cc9a553a36dd2383b76ec1741eb/fonttools-4.66.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:83572afe48733bad7a4a9c11721d3a726c2e976d82b063fc9bdd049d76955abd", size = 5372059, upload-time = "2026-09-29T16:10:31.011Z" },
    { url = "https://files.pythonhosted.org/packages/4b/4a/cb7971f1c0f40f891028ee8c46dadc6897ef61e44aa925a23fba2ef06e2a/fonttools-4.66.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:08d8956e3ec990c75230d92f1630b215e8f3738c83a003421c22b31ebfd0ce15", size = 5332824, upload-time = "2026-09-29T16:10:33.563Z" },
    { url = "https://files.pythonhosted.org/packages/e0/86/563e671f1d43fa8ffb2518d7fe16630fb16c7faf0420cc39f8e80181f486/fonttools-4.66.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:fdf4afd75c643e60ef4a96fe64fc8a9def27d2a542112332371a9e5066885f9a", size = 5490659, upload-time = "2026-09-29T16:10:35.788Z" },
    { url = "https://files.pythonhosted.org/packages/79/f7/2573ddfd256be6503458f8523e2893443e66257fc17f6055d7e0f0e721b7/fonttools-4.66.1-cp313-cp313-win32.whl", hash = "sha256:dbb7b950f8c02deaffb6968994691e8589d671b7ef8396bc9d5b5c0dfbb7292f", size = 2433450, upload-time = "2026-09-29T16:10:37.738Z" },
    { url = "https://files.pythonhosted.org/packages/d1/86/68bc2be04b83535607fbb70ebb2ba02380bf4286d79597c4515b7d247187/fonttools-4.66.1-cp313-cp313-win_amd64.whl", hash = "sha256:43d1284c1964666ee833f2badd3017dc138f53d4889043ffca66c5ce4188f188", size = 2485146, upload-time = "2026-09-29T16:10:39.772Z" },
    { url = "https://files.pythonhosted.org/packages/12/83/c745b210ec49379ebfe627e166b527f44671a1f6ec5e1e219d91caa8964d/fonttools-4.66.1-cp314-cp314-macosx_10_15_universal2.whl", hash = "sha256:b18803cbdef248e7ee1be59cb277fbbe1da1faaa6f726fa5d3557904e6a3d967", size = 3099264, upload-time = "2026-09-29T16:10:41.998Z" },
    { url = "https://files.pythonhosted.org/packages/35/af/dd698f10bf0f743873077259e8a6fce075861dde3bb01eb22b2c4f7aefe8/fonttools-4.66.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:f08ab7f8461c37ecfdd29ad97fb0c0780b50501bd664bb0f46b6e83ed2b9d2a7", size = 2588769, upload-time = "2026-09-29T16:10:43.933Z" },
    { url = "https://files.pythonhosted.org/packages/c5/65/10b5caa2aa779e62411b67949bda9741d4d7532ba0b6dea647b715131260/fonttools-4.66.1-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7cf4f996f9b1cb549bff9ea4c50813988a26ec922c95cfa85c7e4f1270447e06", size = 5374278, upload-time = "2026-09-29T16:10:45.727Z" },
    { url = "https://files.pythonhosted.org/packages/6a/db/9ac5c6773feec1b40e57eac106d869886f66a1e44082d343ac1e1e1fb773/fonttools-4.66.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:9261ef507f2dd74203443a472b65b5a26429eb378f975016dec7dc7305b24898", size = 5317826, upload-time = "2026-09-29T16:10:48.056Z" },
    { url = "https://files.pythonhosted.org/packages/04/0a/69beb11f6b714ac90ee73ad4600ac91d7dd4e1ce361d087c8425bb8472de/fonttools-4.66.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:e1cde50b3ec84ca6fe63ca815de183dbecb88e8adf8ada82d8ea130ef12b2b43", size = 5316239, upload-time = "2026-09-29T16:10:50.201Z" },
    { url = "https://files.pythonhosted.org/packages/33/a8/7a77359e469d3a638df91d3e225cef4a3c1184c20e98381238042f7835fa/fonttools-4.66.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:d8f0a8f16c4f3a5a87ca971de2631792d8cb4d570951f2000acf712f157d40db", size = 5449423, upload-time = "2026-09-29T16:10:52.337Z" },
    { url = "https://files.pythonhosted.org/packages/93/cf/ea0b2f1ef90431b1879d6e6c680a7fde497129cf511ab995ade0ff8e19a7/fonttools-4.66.1-cp314-cp314-win32.whl", hash = "sha256:b878c78b2af11b879bd4f26bb0d8bda2a4c64543fdd3f28efe2c80f97f043885", size = 2437673, upload-time = "2026-09-29T16:10:54.281Z" },
    { url = "https://files.pythonhosted.org/packages/b2/53/629dbb4a40c4a7b3de61442c6b4430d36ab6e0e8cf941c547f4fd66f3337/fonttools-4.66.1-cp314-cp314-win_amd64.whl", hash = "sha256:05aeb146451f37289f782c3c861f3d0f4b86c2dd2e4620b46683544c7406640e", size = 2489763, upload-time = "2026-09-29T16:10:56.262Z" },
    { url = "https://files.pythonhosted.org/packages/0e/59/342e5fce9438f88882524128d1feb0311d4014cb6f8bdeb4607fcc00713f/fonttools-4.66.1-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:66fad3b7874062c2a2692f0ae6dea56d24f01b778c7f191950ca3ff997e25a88", size = 3172931, upload-time = "2026-09-29T16:10:58.563Z" },
    { url = "https://files.pythonhosted.org/packages/50/92/96196ebfd02676f28fa9b3776d85e18281bca0c8450d7e214c40e346bf92/fonttools-4.66.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:eef76d5796e604f9d6753fa6d323c4eb9f4e0e43f1dcca553f3e6914f1667b64", size = 2621937, upload-time = "2026-09-29T16:11:00.845Z" },
    { url = "https://files.pythonhosted.org/packages/e7/c3/3f4b761037ebc2e5597c52c218a9e95dbc4a2cab572828654f6004f422f5/fonttools-4.66.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:c47299bca4b5acaaeb32100f77b944feea151de9ef1773365a410dc3d49b945b", size = 5546932, upload-time = "2026-09-29T16:11:03.126Z" },
    { url = "https://files.pythonhosted.org/packages/b6/d1/3f506cc79608becbc287785db8c44eb3f93079b49752266eb9f57700ecc4/fonttools-4.66.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:dfba62cc93199ba62c376f90f2a9147d92730d301e44f88e013e50ff5edf6193", size = 5353546, upload-time = "2026-09-29T16:11:05.394Z" },
    { url = "https://files.pythonhosted.org/packages/6d/27/6534d84430ba1641185f8a0c9e2c7ecd395b15ff98f96967e3fb3c728b09/fonttools-4.66.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:2c7340497cf53490293e0c2b61011e0191633022ede0a0a964a68157a98b0fb4", size = 5414313, upload-time = "2026-09-29T16:11:07.618Z" },
    { url = "https://files.pythonhosted.org/packages/27/17/831ceca06d78855b11dc203b0e3ba5e6fd8a63a71ee0343ea8bd367fda55/fonttools-4.66.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:c666fefdd5613a0e99aa4516e6ff4ef87aa86cf1c7ba12a73550f4770e46b750", size = 5449661, upload-time = "2026-09-29T16:11:09.997Z" },
    { url = "https://files.pythonhosted.org/packages/2e/e4/21dc18bcbc8d0354814f6ea58af3d76d3bcd9b0d7246df454cb9e00c1740/fonttools-4.66.1-cp314-cp314t-win32.whl", hash = "sha256:2ce4c93160535761f22c80b2afbc96cabc09855363a5d1a5554265b8a4c85901", size = 2471431, upload-time = "2026-09-29T16:11:12.237Z" },
    { url = "https://files.pythonhosted.org/packages/b5/f4/eb0489e7d58ac0d3387584afc7f3e505f60f60fe4b4f5a0274f013d444a2/fonttools-4.66.1-cp314-cp314t-win_amd64.whl", hash = "sha256:b13c8c541ce0b794add3211b3641cc0e113d707f73e06235e6fe9731bd7c45a9", size = 2521288, upload-time = "2026-09-29T16:11:14.52Z" },
    { url = "https://files.pythonhosted.org/packages/eb/95/235679d5fe4265c251418cd02321de069281a700415389e14c4cce442e3d/fonttools-4.66.1-cp315-cp315-macosx_10_15_universal2.whl", hash = "sha256:2d637468dac23aac0e223bd52e66f8faa3b0dfcef57435460fa2107e830226cd", size = 3093646, upload-time = "2026-09-29T16:11:16.809Z" },
    { url = "https://files.pythonhosted.org/packages/ad/2b/7bcd4046b3b5644c563059cce6421b488fe57f65c59171ef01ed11b66d3a/fonttools-4.66.1-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:90de3477394c73481d27d2b86091c1c736053ee13ff52c42f0e151948e8578c6", size = 2587335, upload-time = "2026-09-29T16:11:18.721Z" },
    { url = "https://files.pythonhosted.org/packages/ff/b6/05a093ec04fa2ad449ecc67638aad0f8d60df380df2471b68b549fe2a4b2/fonttools-4.66.1-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:d84ac0bf776b68396185bd919dd29e633d94300660335efc40b55b294b886903", size = 5371509, upload-time = "2026-09-29T16:11:20.742Z" },
    { url = "https://files.pythonhosted.org/packages/65/a9/55effa83e64b9ff4f379d9186236d50d03f6d4770d8346805c1b6620c370/fonttools-4.66.1-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:0dc6fd99cb8c30941036308b148da9432640442a6f26f36d71dad9be24cbd0e9", size = 5334853, upload-time = "2026-09-29T16:11:22.928Z" },
    { url = "https://files.pythonhosted.org/packages/af/a8/44bb4021c585b76f8e480116e1f3fca62eb7d88fe5794e2ec84c10d2da76/fonttools-4.66.1-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:d3b5403e82d0c7659ff1d9f956e29a3a68d094f043e9f5bc0442796fc3a4fb58", size = 5311704, upload-time = "2026-09-29T16:11:25.393Z" },
    { url = "https://files.pythonhosted.org/packages/63/dd/dd482902fb7fd8b71d3b6508431a57938b5e41b29bf6fb252ed3cfce065f/fonttools-4.66.1-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:b8b71db96d605784e2c5ebf0788a406018ea8fdd80338491f4c83613d5cd1fec", size = 5459477, upload-time = "2026-09-29T16:11:27.536Z" },
    { url = "https://files.pythonhosted.org/packages/3c/a5/07611ba4d4b298b90908cb15005a6d730c334e25548f5175a09907b2eea6/fonttools-4.66.1-cp315-cp315-win32.whl", hash = "sha256:668f092bc0de8902167df6a0d5c5aedc3b4f9e43cf88eea92e9b46a2bd3968f5", size = 2436532, upload-time = "2026-09-29T16:11:29.653Z" },
    { url = "https://files.pythonhosted.org/packages/42/a5/5c39a05bf7c518743c6072cd75b63cd27285c58a70b1086e923fc071fb84/fonttools-4.66.1-cp315-cp315-win_amd64.whl", hash = "sha256:7f49f2834f5d006fe0f3bb10fec73b261806c50941f0cfbc08294074ffc32210", size = 2488769, upload-time = "2026-09-29T16:11:31.967Z" },
    { url = "https://files.pythonhosted.org/packages/c0/a6/1205f7a7dd746581498457e55bfbcdfbea87105a454a7b3465259816bb79/fonttools-4.66.1-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:71c7ca1b5f46f5dd549f56b47d47c0b709217675c23d3a7bc6aa1a69b6d9bbae", size = 3164459, upload-time = "2026-09-29T16:11:33.897Z" },
    { url = "https://files.pythonhosted.org/packages/33/42/915ff8f3c5d3bc9877007e708774e52f7ec431f9e59f607a86e50fe1864c/fonttools-4.66.1-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:2d320483928c7831f0139ecb361954a26b2e2a8995681200155835dd8cd4a7d5", size = 2618183, upload-time = "2026-09-29T16:11:36.067Z" },
    { url = "https://files.pythonhosted.org/packages/0b/c6/cae2f6ebe38f8927a8d0978a349b202047268016344991a14ae978c2aee3/fonttools-4.66.1-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:2aeb745f2664eb811026997c95628071137a777ea2ad296deec9cb393f0b23cf", size = 5524861, upload-time = "2026-09-29T16:11:38.099Z" },
    { url = "https://files.pythonhosted.org/packages/f2/14/1941629956b526d6fb46ee764cf0942221f0238581adb94de0ac229fe67f/fonttools-4.66.1-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:3087a430722aba8de429c2539fd2a58a9cf05238cdfefd8626460001052ca878", size = 5346561, upload-time = "2026-09-29T16:11:40.366Z" },
    { url = "https://files.pythonhosted.org/packages/62/1f/b7e7f4757dcae74285f4ecd8453d870d63c7ba38a3d46bd9175a124c350b/fonttools-4.66.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:058cd823b80bac59e64dfad9e3b6fcd677852f9a3804971bbf6b48cc611e785c", size = 5392826, upload-time = "2026-09-29T16:11:42.653Z" },
    { url = "https://files.pythonhosted.org/packages/d9/71/76db3cbdcfac0e9b3ba26e1e6e8740040cfe5f7b5199dfb9b854bc8da2c3/fonttools-4.66.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:56d41d650cb8fc6cfe1d85ed7c62a0a56cbeed07bc65ca795475b914d401312a", size = 5439233, upload-time = "2026-09-29T16:11:45.088Z" },
    { url = "https://files.pythonhosted.org/packages/10/37/cdc6b213c9fbabdf36e9169f845e8596b419c7e0cceba48e5594b952d2cf/fonttools-4.66.1-cp315-cp315t-win32.whl", hash = "sha256:c258eba62260beb33c110b03a6912cefa3635239c4ab5615b7225fb6f7b85238", size = 2468614, upload-time = "2026-09-29T16:11:47.363Z" },
    { url = "https://files.pythonhosted.org/packages/fb/35/e2247e7e29e8da213e02691a6ada7a30592c7bc0d1db8d2786ebb9bea138/fonttools-4.66.1-cp315-cp315t-win_amd64.whl", hash = "sha256:5de5d80fbc0e50ff794c244e8fb7afd3eadfe0fa232ba8b162b8c551df22fcb4", size = 2516977, upload-time = "2026-09-29T16:11:49.425Z" },
    { url = "https://files.pythonhosted.org/packages/f6/10/d45b74135d5d642cb3a4fb0a957c1613ef93de4c8548671dfc3a5bf38299/fonttools-4.66.1-py3-none-any.whl", hash = "sha256:7234ae9e28db64273fbbfa72caebd0a97e3bdba6b05064114741b9539ef339d0", size = 1202222, upload-time = "2026-09-29T16:11:51.678Z" },
]

[[package]]
name = "iniconfig"
version = "2.3.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/72/34/14ca021ce8e5dfedc35312d08ba8bf51fdd999c576889fc2c24cb97f4f10/iniconfig-2.3.0.tar.gz", hash = "sha256:c76315c77db068650d49c5b56314774a7804df16fee4402c1f19d6d15d8c4730", size = 20503, upload-time = "2025-10-18T21:55:43.219Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/cb/b1/3846dd7f199d53cb17f49cba7e651e9ce294d8497c8c150530ed11865bb8/iniconfig-2.3.0-py3-none-any.whl", hash = "sha256:f631c04d2c48c52b84d0d0549c99ff3859c98df65b3101406327ecc7d53fbf12", size = 7484, upload-time = "2025-10-18T21:55:41.639Z" },
]

[[package]]
name = "ipykernel"
version = "7.4.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "appnope", marker = "sys_platform == 'darwin'" },
    { name = "comm" },
    { name = "debugpy" },
    { name = "ipython" },
    { name = "jupyter-client" },
    { name = "jupyter-core" },
    { name = "matplotlib-inline" },
    { name = "nest-asyncio2" },
    { name = "packaging" },
    { name = "pyzmq" },
    { name = "tornado" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/7a/05/e5499c8b762387d83926bf0389e8fff888c9bf6e7af30566a8527bc12f4a/ipykernel-7.4.0.tar.gz", hash = "sha256:4330114d22b9b33575b2c7c68753fc8faabbbcfbc60b0cdff9f14dd4ce63742f", size = 192731, upload-time = "2026-09-29T16:33:11.468Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/a5/f8/8b5c10c7f36ab5a3b5c4703669e5b14e44e98782b58e535dd30670e8799a/ipykernel-7.4.0-py3-none-any.whl", hash = "sha256:a6757f790ddc5a6006b813d82da1a9dbb65b3a00f2b6607df776418c6566ec1c", size = 123184, upload-time = "2026-09-29T16:33:09.612Z" },
]

[[package]]
name = "ipython"
version = "9.17.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "colorama", marker = "sys_platform == 'win32'" },
    { name = "ipython-pygments-lexers" },
    { name = "jedi" },
    { name = "matplotlib-inline" },
    { name = "pexpect", marker = "sys_platform != 'emscripten' and sys_platform != 'win32'" },
    { name = "prompt-toolkit" },
    { name = "psutil", marker = "sys_platform != 'cygwin' and sys_platform != 'emscripten'" },
    { name = "pygments" },
    { name = "stack-data" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b9/32/99451b1283ec5d92ad77073f12e1c667dc10775384d8f15c2914207149dd/ipython-9.17.1.tar.gz", hash = "sha256:8919be8c27f20a6f4423145028063f6637b42a03ce57665bb12015ee1f073529", size = 4539289, upload-time = "2026-09-01T08:29:32.6Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/2d/1e/65b59cf518c106aa755e7f7da3099027738687a862ec785060702a481320/ipython-9.17.1-py3-none-any.whl", hash = "sha256:6d1645743cfd1a07eb695d85aa2b5fa66721f8cbae9431d4049f7084bbf06509", size = 639038, upload-time = "2026-09-01T08:29:30.673Z" },
]

[[package]]
name = "ipython-pygments-lexers"
version = "1.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "pygments" },
]
sdist = { url = "https://files.pythonhosted.org/packages/ef/4c/5dd1d8af08107f88c7f741ead7a40854b8ac24ddf9ae850afbcf698aa552/ipython_pygments_lexers-1.1.1.tar.gz", hash = "sha256:09c0138009e56b6854f9535736f4171d855c8c08a563a0dcd8022f78355c7e81", size = 8393, upload-time = "2025-01-17T11:24:34.505Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d9/33/1f075bf72b0b747cb3288d011319aaf64083cf2efef8354174e3ed4540e2/ipython_pygments_lexers-1.1.1-py3-none-any.whl", hash = "sha256:a9462224a505ade19a605f71f8fa63c2048833ce50abc86768a0d81d876dc81c", size = 8074, upload-time = "2025-01-17T11:24:33.271Z" },
]

[[package]]
name = "jedi"
version = "0.20.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "parso" },
]
sdist = { url = "https://files.pythonhosted.org/packages/46/b7/a3635f6a2d7cf5b5dd98064fc1d5fbbafcb25477bcea204a3a92145d158b/jedi-0.20.0.tar.gz", hash = "sha256:c3f4ccbd276696f4b19c54618d4fb18f9fc24b0aef02acf704b23f487daa1011", size = 3119416, upload-time = "2026-05-01T23:38:47.814Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9a/93/242e2eab5fe682ffcb8b0084bde703a41d51e17ee0f3a31ff0d9d813620a/jedi-0.20.0-py2.py3-none-any.whl", hash = "sha256:7bdd9c2634f56713299976f4cbd59cb3fa92165cc5e05ea811fb253480728b67", size = 4884812, upload-time = "2026-05-01T23:38:43.919Z" },
]

[[package]]
name = "jsonschema"
version = "4.26.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "attrs" },
    { name = "jsonschema-specifications" },
    { name = "referencing" },
    { name = "rpds-py" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b3/fc/e067678238fa451312d4c62bf6e6cf5ec56375422aee02f9cb5f909b3047/jsonschema-4.26.0.tar.gz", hash = "sha256:0c26707e2efad8aa1bfc5b7ce170f3fccc2e4918ff85989ba9ffa9facb2be326", size = 366583, upload-time = "2026-01-07T13:41:07.246Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/69/90/f63fb5873511e014207a475e2bb4e8b2e570d655b00ac19a9a0ca0a385ee/jsonschema-4.26.0-py3-none-any.whl", hash = "sha256:d489f15263b8d200f8387e64b4c3a75f06629559fb73deb8fdfb525f2dab50ce", size = 90630, upload-time = "2026-01-07T13:41:05.306Z" },
]

[[package]]
name = "jsonschema-specifications"
version = "2025.9.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "referencing" },
]
sdist = { url = "https://files.pythonhosted.org/packages/19/74/a633ee74eb36c44aa6d1095e7cc5569bebf04342ee146178e2d36600708b/jsonschema_specifications-2025.9.1.tar.gz", hash = "sha256:b540987f239e745613c7a9176f3edb72b832a4ac465cf02712288397832b5e8d", size = 32855, upload-time = "2025-09-08T01:34:59.186Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/41/45/1a4ed80516f02155c51f51e8cedb3c1902296743db0bbc66608a0db2814f/jsonschema_specifications-2025.9.1-py3-none-any.whl", hash = "sha256:98802fee3a11ee76ecaca44429fda8a41bff98b00a0f2838151b113f210cc6fe", size = 18437, upload-time = "2025-09-08T01:34:57.871Z" },
]

[[package]]
name = "jupyter-client"
version = "8.10.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "jupyter-core" },
    { name = "python-dateutil" },
    { name = "pyzmq" },
    { name = "tornado" },
    { name = "traitlets" },
    { name = "typing-extensions" },
]
sdist = { url = "https://files.pythonhosted.org/packages/c5/2a/906772148a06e48885039e0250c340b770a55bbf37b08d6ee0449df369c3/jupyter_client-8.10.0.tar.gz", hash = "sha256:9f7116294dca55f1785be880057d44544db9b1567718d92cb33c58886afb9497", size = 360653, upload-time = "2026-08-28T12:17:10.854Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/0f/88/7c548de1f6c2ade7c931a3282da73f9274fa6a1531091be682f89c85efb9/jupyter_client-8.10.0-py3-none-any.whl", hash = "sha256:5f73f24f22fa25192cfff6b23c051932a2473a797b05734aff495b392103e14e", size = 110184, upload-time = "2026-08-28T12:17:09.028Z" },
]

[[package]]
name = "jupyter-core"
version = "5.9.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "platformdirs" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/02/49/9d1284d0dc65e2c757b74c6687b6d319b02f822ad039e5c512df9194d9dd/jupyter_core-5.9.1.tar.gz", hash = "sha256:4d09aaff303b9566c3ce657f580bd089ff5c91f5f89cf7d8846c3cdf465b5508", size = 89814, upload-time = "2025-10-16T19:19:18.444Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/e7/e7/80988e32bf6f73919a113473a604f5a8f09094de312b9d52b79c2df7612b/jupyter_core-5.9.1-py3-none-any.whl", hash = "sha256:ebf87fdc6073d142e114c72c9e29a9d7ca03fad818c5d300ce2adc1fb0743407", size = 29032, upload-time = "2025-10-16T19:19:16.783Z" },
]

[[package]]
name = "kiwisolver"
version = "1.5.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/ba/07/bd78e6a8fae171ea041ef5bba3ed21a003522fa088834b069b1909981f30/kiwisolver-1.5.1.tar.gz", hash = "sha256:f1303ef2eec81262a4b708c3e858afe58d7c75ad91c1c05266eda7673369859a", size = 104395, upload-time = "2026-08-28T10:28:27.153Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/6b/9b/65b302742389c6f96f2956bef5decf26011309feb2fc5d79613af18adea4/kiwisolver-1.5.1-cp312-cp312-macosx_10_13_universal2.whl", hash = "sha256:63fb7294b768f444eb4b068965f2662f28c2fd4161e23bd60fcf3ff27b74c046", size = 123876, upload-time = "2026-08-28T10:25:27.44Z" },
    { url = "https://files.pythonhosted.org/packages/71/74/c21f339956f6f691b2ed7e31d5f3ae767304df6c460192739fc830853051/kiwisolver-1.5.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:0ebdef3eae5336568147c39a55be6a2036ffde53faa9ca2d978989ae7c2da12c", size = 66487, upload-time = "2026-08-28T10:25:28.728Z" },
    { url = "https://files.pythonhosted.org/packages/84/e5/bdb34e21523e01dceda064d63713f3bdec91388af24fba1eca7ea5e85864/kiwisolver-1.5.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:1798e83840c3f627246104c4d8a9639c60fa068adf9ce92b61791781fa8a68c1", size = 64660, upload-time = "2026-08-28T10:25:30.071Z" },
    { url = "https://files.pythonhosted.org/packages/fc/f4/dadfec469313c7f428efa7e84b4aba9732f813c13ea7131a24b7b008ef57/kiwisolver-1.5.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:34633ecf50d16187ab8e5528b7a2530f2feb4e23f300db4672538b51cfc5cd38", size = 1477929, upload-time = "2026-08-28T10:25:31.495Z" },
    { url = "https://files.pythonhosted.org/packages/6f/35/09c58daac34e6f6ea5c6dee0094b422118e5a7c265586008a95fd135ac5f/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:d27c2123977cb9269c30a49ba45f03a4323017ef693e19db4ec9dbe1299a3002", size = 1278499, upload-time = "2026-08-28T10:25:33.375Z" },
    { url = "https://files.pythonhosted.org/packages/19/32/739765e24fbad29d13f83e546ea4abc215a78cea9d677ca09025b027724d/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:6a797a1cefc8b9c93170db580337e1fe3d011ad18b1299943231279406342048", size = 1296677, upload-time = "2026-08-28T10:25:35.059Z" },
    { url = "https://files.pythonhosted.org/packages/df/32/03304d1010e2cc45e5b3b52cef7e43fed3a2a5cd6c87a89b4a88e1d85b5d/kiwisolver-1.5.1-cp312-cp312-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:2551cf9917af48ee7c4b29cc82320489508cf96fd26a51f6fc124de661cd44c7", size = 1346037, upload-time = "2026-08-28T10:25:36.705Z" },
    { url = "https://files.pythonhosted.org/packages/3e/57/4c49377bfd274450dd72ecaa13eaac32ea804a03363e4d1db0c5aa999ceb/kiwisolver-1.5.1-cp312-cp312-manylinux_2_39_riscv64.whl", hash = "sha256:38f6e0deb4d0a4615efe0c4efc5990b06ae450ab50a0b321c0b078b6d238c083", size = 988248, upload-time = "2026-08-28T10:25:38.299Z" },
    { url = "https://files.pythonhosted.org/packages/cb/c3/38df144a08b6c5d75ca4504e5cc3141bb3bfef64c04f4ef48204f42711b6/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:bfd1de989b3330420e29de39352f5c049905c9e3ee67233a50d550e3d652c148", size = 2228722, upload-time = "2026-08-28T10:25:40.038Z" },
    { url = "https://files.pythonhosted.org/packages/e7/11/3221838a89cd64d9b386353e000cd8a296069a20fbe3584507fdfd5bebae/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_ppc64le.whl", hash = "sha256:1209042a623ddfda5497e4066c7b77651dde8e1d3a9dd97599dc7e97f3b9b78c", size = 2325216, upload-time = "2026-08-28T10:25:41.699Z" },
    { url = "https://files.pythonhosted.org/packages/83/d4/075c219230697bb5db910d37262b9bacf880f92b4811a02ab81ed073a253/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_riscv64.whl", hash = "sha256:26e8268480be5061d509e29669d59103c067a26377a56491630ece11762e3858", size = 1977689, upload-time = "2026-08-28T10:25:43.559Z" },
    { url = "https://files.pythonhosted.org/packages/bb/08/1d219c3c2dd960983d0d4da623d916e9de6385df2b0bab3d1af0e9b8fccc/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_s390x.whl", hash = "sha256:d79308fa689fac89cbcfbd4dbfc80b5f95c54c5a7fd4d194be221f9d33d026e6", size = 2491443, upload-time = "2026-08-28T10:25:45.242Z" },
    { url = "https://files.pythonhosted.org/packages/ba/d3/024208ec1079d273f1047468d1bdffbf38bb75b7b268090fd3a0301b9d9a/kiwisolver-1.5.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:b03af77d77e50edba2030fd5f7c352ff209314b09030a3cba7c14edf9a09a444", size = 2295200, upload-time = "2026-08-28T10:25:46.984Z" },
    { url = "https://files.pythonhosted.org/packages/6e/7c/7b210498f9f92e1cd7855f260fa69ef056881087b199ee20c208f0e4189a/kiwisolver-1.5.1-cp312-cp312-win_amd64.whl", hash = "sha256:06a6917674de9e0fe3f66f5430787f59a9f2ddb64af9b714eaec547e29ef5c19", size = 70748, upload-time = "2026-08-28T10:25:48.444Z" },
    { url = "https://files.pythonhosted.org/packages/94/61/ef0daa157c8bb23672f7423e0d14c39db1dc6ef8ed47e6bc54c9c1bef3bf/kiwisolver-1.5.1-cp312-cp312-win_arm64.whl", hash = "sha256:ad8b9671348d7c8716715652ae11f85ed0eb99e265a2df2ca490577d69860b2c", size = 68324, upload-time = "2026-08-28T10:25:49.81Z" },
    { url = "https://files.pythonhosted.org/packages/08/c1/88018321d976f53c421e379c43bc6993e70ce0c8a3ec5edc4bfe102257f6/kiwisolver-1.5.1-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:b6ae6a0328f0bc035741820fdeecdcd67bf4694eee03972e843663107122f450", size = 62272, upload-time = "2026-08-28T10:25:51.02Z" },
    { url = "https://files.pythonhosted.org/packages/85/d2/712bc17ea4f1d216034928069d612defbc6c95a471c55a7203a39faecb1a/kiwisolver-1.5.1-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:886fc26012f0e8b5f69d1cfe6d711f6b11f194621539bf8e6bb1c25c5dc82724", size = 64481, upload-time = "2026-08-28T10:25:52.22Z" },
    { url = "https://files.pythonhosted.org/packages/1b/e6/6c5380d676f43b6d918033962ea5e72360ca69e5a404154bc496b598ffdb/kiwisolver-1.5.1-cp313-cp313-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:aefe930d113798330e9462f7874542977869c0613cba3262e2de3a8d5dee8f3a", size = 66260, upload-time = "2026-08-28T10:25:53.387Z" },
    { url = "https://files.pythonhosted.org/packages/92/6a/7087f5822cc8bb272679641404b1966a42504dac9ee74e2b33840475a0aa/kiwisolver-1.5.1-cp313-cp313-macosx_10_13_universal2.whl", hash = "sha256:a5ca5aebae78a0bc13c1943af4af615d4966c5b650b05d5aa83b50e427196fee", size = 123876, upload-time = "2026-08-28T10:25:54.644Z" },
    { url = "https://files.pythonhosted.org/packages/5c/4b/9f385087ca09ee5ab9c09c6832561a7d2f7c78d3e5661d511e669f70e439/kiwisolver-1.5.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:1ed0f5e49d0ceff8b72190824d9e59c062fbbc02c231b853112c78474b3f5ec2", size = 66487, upload-time = "2026-08-28T10:25:55.899Z" },
    { url = "https://files.pythonhosted.org/packages/47/8b/40d33ffd2f378094ed462e9a9a0907e59d4de9845e65a59561272da350d4/kiwisolver-1.5.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:77a4c8187a5948d7f8795adb765a3c7b553d07d86d88e43038fc32fc1fb9a3f3", size = 64673, upload-time = "2026-08-28T10:25:57.048Z" },
    { url = "https://files.pythonhosted.org/packages/ab/43/86aacc027959108b4c66eeae8b73cedb057dfa6eb3a335d05ad65197081c/kiwisolver-1.5.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:74ad5c3dad54a4641b4c28cd15ded70899d04459c6c7aeacafea716be97cce6d", size = 1477992, upload-time = "2026-08-28T10:25:58.479Z" },
    { url = "https://files.pythonhosted.org/packages/ed/40/b1d0369048c79733a32c8abb0f2718532e6630641368e33a81384246e844/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:21e46b23a2da695c364124817bc01d970effd5483147f8d66a6a7167e3f6b851", size = 1278821, upload-time = "2026-08-28T10:26:00.121Z" },
    { url = "https://files.pythonhosted.org/packages/61/a1/fa71c1792272ff9461432715ae60ffb7e11a4d7ac3bf68961b9cab6c60cf/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:75d9b1cf8258462dbdc1eeda718c96ea7f079324c09067f6daabfcf37712b7fe", size = 1296805, upload-time = "2026-08-28T10:26:01.868Z" },
    { url = "https://files.pythonhosted.org/packages/a3/49/3f0bd94af8e06ecc47eb834b195a06f05d48711ceb2352c56d6835160f0e/kiwisolver-1.5.1-cp313-cp313-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:8fca690b00c4c48f6c2a547b0160ed511357093a4e4c9b47e0fadf3128066d89", size = 1346109, upload-time = "2026-08-28T10:26:03.59Z" },
    { url = "https://files.pythonhosted.org/packages/a4/44/3afe6ef9cf06d61220953a8963e94eca978491be1d9547cb01d82a1efa08/kiwisolver-1.5.1-cp313-cp313-manylinux_2_39_riscv64.whl", hash = "sha256:876bbfd276473d3daffe30e8c975df4ed9429967b41a6cb362dbb5155b6f13ad", size = 988252, upload-time = "2026-08-28T10:26:05.306Z" },
    { url = "https://files.pythonhosted.org/packages/e4/30/a12bd7a7285a211e1747c3eec77b8c614dbfcc1dad942f7611a1a6921ae5/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:f942903fde7363d1d879057ec5de01310efda2597161784d752fa9953a01a71a", size = 2228846, upload-time = "2026-08-28T10:26:07.312Z" },
    { url = "https://files.pythonhosted.org/packages/a1/6b/233e2958abf0dab7b18d07e52f286e02e519d7651bfbbe97af9347564109/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_ppc64le.whl", hash = "sha256:c90d3022d8a94778939cda8638c6c8da8fa757b8958dad7ec868ce29c87681b8", size = 2325583, upload-time = "2026-08-28T10:26:09.093Z" },
    { url = "https://files.pythonhosted.org/packages/42/8e/7673060a27b01405b580058510adef34687069d229800239f5e44682d4d0/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_riscv64.whl", hash = "sha256:8a34616dc2521cc8dc1d7d081734da63539f021ac0450ce950908340c6e7aa2f", size = 1978221, upload-time = "2026-08-28T10:26:11.127Z" },
    { url = "https://files.pythonhosted.org/packages/3f/7b/1b882fc1a8b4a0bb8084e7d1d85004116d08c92c0705d31f2928dec607f2/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_s390x.whl", hash = "sha256:8bf4df63592c2a66b4f8edc5df2544998c288aa02f96ce0acd880cd1de8c8127", size = 2491819, upload-time = "2026-08-28T10:26:13.348Z" },
    { url = "https://files.pythonhosted.org/packages/39/9c/426deb49e62c5f69464b64bbeca064d3b758a7506b8913d986ef34f4619c/kiwisolver-1.5.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:d09037ca068d784ebc4aec290ef952ca27ac15dd9c0b5801a88c6e1096b83e6b", size = 2295520, upload-time = "2026-08-28T10:26:15.042Z" },
    { url = "https://files.pythonhosted.org/packages/f5/22/deabbb3ad6d918d74b7831b2d8ae7151b09d21c87974e5ee8a456f58c94c/kiwisolver-1.5.1-cp313-cp313-win_amd64.whl", hash = "sha256:dc23390afe9f4ef9ac3bcc72a03a56eebbde03f4c571a32cb38f859cff9a6524", size = 70758, upload-time = "2026-08-28T10:26:16.504Z" },
    { url = "https://files.pythonhosted.org/packages/b9/71/02fa5c2fd92068bb8952847e70ee6c5cb280e7febe11653d17812acc53dd/kiwisolver-1.5.1-cp313-cp313-win_arm64.whl", hash = "sha256:186884a58486651e3c217b6acea0a53eaa9498fdd472057c46f2f0fb5c25aad5", size = 68329, upload-time = "2026-08-28T10:26:17.658Z" },
    { url = "https://files.pythonhosted.org/packages/dd/87/2d5dfad0daf17dcc18d98c48ed2332fc3f051cf599e60be6182a30dd4cf1/kiwisolver-1.5.1-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:0324cd2567259b7a095f6cf18a52b0ffc6f3de9e69528ff1bc0e7a37bd43ff1a", size = 62337, upload-time = "2026-08-28T10:26:18.778Z" },
    { url = "https://files.pythonhosted.org/packages/08/c8/83e1624f15d6262b470dbcc80b09979fd4d5b2ea3ddfc6b6e3327e235726/kiwisolver-1.5.1-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:74ea337e0ec3f6f342a36a4f1b5cd94dd9affddcd28ba9aae2905af932ee8c6b", size = 64513, upload-time = "2026-08-28T10:26:19.909Z" },
    { url = "https://files.pythonhosted.org/packages/c9/2d/827ec30eb07f528c08d8459ffb318ae91a56d793ee8acbea8b491f0ff906/kiwisolver-1.5.1-cp314-cp314-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:ee9df1f0d77b9c6e94f4ac0fec533fbddd5ea3a327807f18d7b069ae019ded80", size = 66287, upload-time = "2026-08-28T10:26:21.078Z" },
    { url = "https://files.pythonhosted.org/packages/53/11/5c43a562529dad8def4b81e5e1877c612a7e0298105a5939b3b409d2079c/kiwisolver-1.5.1-cp314-cp314-macosx_10_15_universal2.whl", hash = "sha256:fc271a6f0a2126958f4090e5507b9da5848927dae331f8f763bd4aa642b3d2cd", size = 123940, upload-time = "2026-08-28T10:26:22.475Z" },
    { url = "https://files.pythonhosted.org/packages/64/db/9bd6c505c95128c258a55236bfbb3a7a3fb6023f863316b6d7d9f3c69052/kiwisolver-1.5.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:9b3092d8992a1d69b7a59c3e39f35e1b9be327a17f68a7c35fc17329e337d6f2", size = 66493, upload-time = "2026-08-28T10:26:23.743Z" },
    { url = "https://files.pythonhosted.org/packages/e1/f4/b3007a3ed5c9be73f81161140684cf7d9bdb9c4b632f5f484d2a1c713fb9/kiwisolver-1.5.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:c2306e8bb53601979fcb3fa09cc65e031876d9ae01eff2fcbcd7a84ef94d5bc1", size = 64720, upload-time = "2026-08-28T10:26:24.95Z" },
    { url = "https://files.pythonhosted.org/packages/a1/13/08188f0cafa3a800403e4ff62b9aad4e7a17f9c4c7e080dc8f18c64794cf/kiwisolver-1.5.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:18a0cfb124546a4c2e6087c5f3029c7f44b37c85b142e0ced71f73a7599ac208", size = 1475867, upload-time = "2026-08-28T10:26:26.393Z" },
    { url = "https://files.pythonhosted.org/packages/8a/3e/053bdc3c9abdb8f2606225eda398adca25c0c91ab90add8222a69db65ee0/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:34ec467940442c9943016fb2d4c81d1ba84351eeca2f1a78f8bc87f1ba0d414c", size = 1282865, upload-time = "2026-08-28T10:26:28.118Z" },
    { url = "https://files.pythonhosted.org/packages/5e/64/a44c341b36b610588cc2f1e89b3cae072a3119aa8be578e90987cd640751/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:a83ee7107df13abe42a54a6654670eef9bb39425cf2e27f65e0007465e1286ab", size = 1300865, upload-time = "2026-08-28T10:26:30.125Z" },
    { url = "https://files.pythonhosted.org/packages/60/5e/7e7d716dca38c714478b741257a5b4a321d9932b8d851551a136dcaf3984/kiwisolver-1.5.1-cp314-cp314-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:bebb89489b279b2f5661bbbb2abcc87bcd4a46607bb4a5c966f04f1db6b8df9a", size = 1348071, upload-time = "2026-08-28T10:26:31.829Z" },
    { url = "https://files.pythonhosted.org/packages/10/1a/2b98fdda8bf45b7be317e48ed12393d44334394d315c74b81f4a14c0e31b/kiwisolver-1.5.1-cp314-cp314-manylinux_2_39_riscv64.whl", hash = "sha256:509735237ae0d849e8a843551d423d2500d2e0a9ac1611a145658b29c0fb9f85", size = 992191, upload-time = "2026-08-28T10:26:33.544Z" },
    { url = "https://files.pythonhosted.org/packages/b6/55/d893f5ede0e50f9e3fcf01f6015f42ec7d9cd221e26772701fe4a98745f9/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:824c3d763a05ea9e9003610145186b0e9848c7584a5575c79bac5a8e7cd80bad", size = 2233854, upload-time = "2026-08-28T10:26:35.282Z" },
    { url = "https://files.pythonhosted.org/packages/b1/82/f85f6279555a6ee1639fef7bfe83adb037a03e11a6fc9eaa54b8d0380339/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_ppc64le.whl", hash = "sha256:1fff05e239575b1481b6ed1a782f6fad616efbf1f0b1f44e6e85c4dfe426e483", size = 2330621, upload-time = "2026-08-28T10:26:36.9Z" },
    { url = "https://files.pythonhosted.org/packages/56/31/e11aea078f66fc2fffcc179d38ca90d9da97652a241b64519169742ba46a/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_riscv64.whl", hash = "sha256:0627b9bceb9c3cdcf12b8a18655eedfed2692b038df27423383c120d0b7dc2d6", size = 1982848, upload-time = "2026-08-28T10:26:39.01Z" },
    { url = "https://files.pythonhosted.org/packages/af/ea/2956b63bf5140ca46aa2c2818e6aa03e2d5754dd2fa41db1c6b28922940c/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_s390x.whl", hash = "sha256:8a708a47ade1fe19e8371d5da076bac0dd4b0a5a7985ad6c637f7f7e361b6baa", size = 2494850, upload-time = "2026-08-28T10:26:40.837Z" },
    { url = "https://files.pythonhosted.org/packages/11/d1/3829542258d8b3fc0898d221e7ef0e2c83eca0d348709bb8dbe54f3d4005/kiwisolver-1.5.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:007a5553dfc4f4e8d184f588a0200e2cd4b63a59cc8796df3c39909e679dc7a0", size = 2298067, upload-time = "2026-08-28T10:26:42.803Z" },
    { url = "https://files.pythonhosted.org/packages/4e/0e/49522e1ab5788cbaf63a26fbd3b851f9028616828c961b8a31b35cb96df8/kiwisolver-1.5.1-cp314-cp314-win_amd64.whl", hash = "sha256:f4167e87b397f273dc2356fcf1eaf50a6bac51e6105f45103ef7129c8efb0255", size = 72282, upload-time = "2026-08-28T10:26:44.268Z" },
    { url = "https://files.pythonhosted.org/packages/f5/b6/22e7ca5315d363e6f81c9f37c9472e12e7b298731e77c0428e6a911a2c39/kiwisolver-1.5.1-cp314-cp314-win_arm64.whl", hash = "sha256:5c490db2168a508088f59140dd392556a54b8bd1048fc6383c8baff13c359673", size = 69855, upload-time = "2026-08-28T10:26:45.725Z" },
    { url = "https://files.pythonhosted.org/packages/30/8c/03a9cfbe871964c8758a816eb03ac96c806da2795a9a7cd9bf9648bfb594/kiwisolver-1.5.1-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:4d4ca09bf13cff792b1884f64b98ee6c2467930d632233be25c56b442d99f10e", size = 126289, upload-time = "2026-08-28T10:26:47.023Z" },
    { url = "https://files.pythonhosted.org/packages/f2/e3/14ce3041ca79dff9c9d884ca00c7bf32374e76028a865a9ecd99b4f5a517/kiwisolver-1.5.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:44b8faef94f1857e77fa0238f3390ff1ac51d2ea20a487e2e452a59fd2b5f5ca", size = 67709, upload-time = "2026-08-28T10:26:48.268Z" },
    { url = "https://files.pythonhosted.org/packages/af/c4/45030471a66ec8ef042e9f96ffe1d522c9ab12da180186a0898966fc1385/kiwisolver-1.5.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:2ae70bc59790d2af72a3f76f24b272403e135070340281108b447cb77ea70819", size = 65909, upload-time = "2026-08-28T10:26:49.523Z" },
    { url = "https://files.pythonhosted.org/packages/42/73/17dce073a6ae259bb32cf9d686c4079d2e538868bc45967462bf33df914a/kiwisolver-1.5.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:43844c1a7ad6d723d5b5b4c4fc7f5bd399c40e288120d16257c7c9e8765c6e85", size = 1584907, upload-time = "2026-08-28T10:26:50.933Z" },
    { url = "https://files.pythonhosted.org/packages/8c/84/ae3c75909f507283cbfcc7e916c7e822579ef962020b97e6882b27b4478f/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:22d5e5aaad6be121f2515765e3b1c444352cb8eb4c86510801db8f2e50757316", size = 1392474, upload-time = "2026-08-28T10:26:52.638Z" },
    { url = "https://files.pythonhosted.org/packages/34/31/8bcc83caad5bce8fa4577152389848bf6bc110e51e573a2b4e7c2aa34c89/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:3fa5855898f6d3d01b72ccd48a2d65cbdee301251603fefe34e2025bddba219c", size = 1405246, upload-time = "2026-08-28T10:26:54.248Z" },
    { url = "https://files.pythonhosted.org/packages/55/72/220345537d790cf4ae54f8acfff4b5cc2468e0702a384d651cf7a771c63e/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:d66a64dd5dec136040ec2ae94aa026a912ee60fdd45bc28d3db30037fd809e88", size = 1456099, upload-time = "2026-08-28T10:26:56.042Z" },
    { url = "https://files.pythonhosted.org/packages/cd/10/3725fd2398f66d18c34b4e0f81a8d03764cd4f4f089f58a527f0b4428086/kiwisolver-1.5.1-cp314-cp314t-manylinux_2_39_riscv64.whl", hash = "sha256:9e51c119992ea8820706871c30a4642ec76de20ae82f9b50b9a45517d8e9f810", size = 1073695, upload-time = "2026-08-28T10:26:57.658Z" },
    { url = "https://files.pythonhosted.org/packages/86/cb/28d6e09e66b93e4588b2e6b7d84d020ccefea09e2f4de788510a07efeab7/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:70ed9a45c7484d2b30cdacf60d220f494a1763b9fec1ad03285c6553fa0889f2", size = 2335355, upload-time = "2026-08-28T10:26:59.202Z" },
    { url = "https://files.pythonhosted.org/packages/6a/b3/a0f31d5e4e40af7dc97c36b8a74fdd3a36cf3c8bbd098da9a23466ff6a94/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:98b208a7cc42c803445ef551d6753cc42a5ea13e9cab1ee66cd8b9cb70195330", size = 2426524, upload-time = "2026-08-28T10:27:01.181Z" },
    { url = "https://files.pythonhosted.org/packages/2f/c9/728f63bd58c72cafdc79fc306abeeac7391bec03b757a48dadeb30906521/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:c6834b92dd2428e2dd85ef3d85f723d3c12f20aaf43a2ddd4f944ca25d833408", size = 2063430, upload-time = "2026-08-28T10:27:03.06Z" },
    { url = "https://files.pythonhosted.org/packages/84/df/ce188b96f92f9a2c958231da140768918cba53c9713dc887b82f85462118/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_s390x.whl", hash = "sha256:5d142e352eb13facc7dd047489aebdff6ba78576c239f1ea04931979caaf0567", size = 2597513, upload-time = "2026-08-28T10:27:05.072Z" },
    { url = "https://files.pythonhosted.org/packages/69/d6/76947c8203768968382e5bd74d9cc95654746703a61ea53015f2c74a2e06/kiwisolver-1.5.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:f9b1c4900736e489a812c529100de4b8fb617d4db075e931e213c57424b83d9b", size = 2394488, upload-time = "2026-08-28T10:27:07.423Z" },
    { url = "https://files.pythonhosted.org/packages/e4/d4/14b21e4eb203c4d15425e8b6a2c625a320b4a1f2f7557eead63ffc30ffb7/kiwisolver-1.5.1-cp314-cp314t-win_amd64.whl", hash = "sha256:5978c3340f16a35c30f8ab2fa7bcf559973c55f1a5ef6970e1f621acf3c4db13", size = 75404, upload-time = "2026-08-28T10:27:08.892Z" },
    { url = "https://files.pythonhosted.org/packages/cb/f5/53157899fc7f45f76421b77b99eb1639dd0f83f26ff9d76300c96bb4a3b0/kiwisolver-1.5.1-cp314-cp314t-win_arm64.whl", hash = "sha256:ca307d6c259e5c98d3cb9ade55342b47a6839762caf2536f3d7b46ee660cc82e", size = 72946, upload-time = "2026-08-28T10:27:10.944Z" },
    { url = "https://files.pythonhosted.org/packages/75/62/f786c3a27f181fa339d851a77e266d208e776b9883cabc40a5b041a31b5a/kiwisolver-1.5.1-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:bb7c99f0673c03017a3ee01e54a5c2617a05468b11eabe513b0080e063ed95b1", size = 62420, upload-time = "2026-08-28T10:27:12.308Z" },
    { url = "https://files.pythonhosted.org/packages/02/cd/58a91ed25fbad0facdf503297b03768efab04bdf3141e5e3b49a34be7443/kiwisolver-1.5.1-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:0d8924877ce22e17326a99a418c3c82037da078df3c6a260b13eca677444e6e7", size = 64577, upload-time = "2026-08-28T10:27:13.502Z" },
    { url = "https://files.pythonhosted.org/packages/f6/5c/d501ef5a0958b226eac28306d24d5e5f114be0ace50e19cabae7b6b3b197/kiwisolver-1.5.1-cp315-cp315-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:534f02c1abb31ed6dbd3515545285c330b2f12d00fdb1fdb71658b9ca5a13a6a", size = 66284, upload-time = "2026-08-28T10:27:14.813Z" },
    { url = "https://files.pythonhosted.org/packages/a3/a6/8fbecaf4fc18c02f31f05e47a84c010a80e3ec391ed2f0bdade1d62b5954/kiwisolver-1.5.1-cp315-cp315-macosx_10_15_universal2.whl", hash = "sha256:cea20da04494e662b83c872683bf4ff2345206043d036315ed0e924b652e7294", size = 124031, upload-time = "2026-08-28T10:27:16.193Z" },
    { url = "https://files.pythonhosted.org/packages/7c/c6/bf3090d2983b4204347cbdbe952116e7c3b2abf62b4e33e50167a13e75ee/kiwisolver-1.5.1-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:7fd82debf43c6acd0a94359d232f6bb516ee13f269a7993736a9ac9f988bb5d9", size = 66489, upload-time = "2026-08-28T10:27:17.506Z" },
    { url = "https://files.pythonhosted.org/packages/85/de/562dddef55fdd7c291da8626d6619e72b5fc0870e6ccca0e149a5731e7f3/kiwisolver-1.5.1-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:18170a77ddfecf40ec60d0928268dc95880c881864e015a8f34094ed18b9b9ad", size = 64806, upload-time = "2026-08-28T10:27:18.673Z" },
    { url = "https://files.pythonhosted.org/packages/89/b1/ba7b9c0164ce1cf62bf2872db63b8483289cf0f3110d6f9390eb09e409ed/kiwisolver-1.5.1-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:ca7f6fe0f37ca978a1e5eb7a3a68e6413f417e78e838324947ffd420202b198b", size = 1482211, upload-time = "2026-08-28T10:27:20.039Z" },
    { url = "https://files.pythonhosted.org/packages/13/dc/34da54efb4976616d45c20aae32d70e89d6e7395ed908029154d1609ef22/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5b973887ff782cfd6b67c9904ad8ca542e0bc5e4961503408b423b5a688b4d38", size = 1283739, upload-time = "2026-08-28T10:27:21.82Z" },
    { url = "https://files.pythonhosted.org/packages/5a/3a/30ffb62bee646e266e98a1b5cd276d9c75b6116fbfcb87c1190838c1b6df/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:f76fc85bd054c806960f917ec0f329e24e436f1712267d90588e4c39890caa63", size = 1301681, upload-time = "2026-08-28T10:27:23.876Z" },
    { url = "https://files.pythonhosted.org/packages/a9/8d/13c70be22a8506880b35fdc38dca36629613bc493405c79f4037f2cd2bb9/kiwisolver-1.5.1-cp315-cp315-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:828f75af2b0080c8a972e75f649ab46af008e92c6104a57a759157200b835b75", size = 1349159, upload-time = "2026-08-28T10:27:25.899Z" },
    { url = "https://files.pythonhosted.org/packages/82/0e/993972b8ec6767f47cd69818fb3a5ff14510557d29f7d1a839be7574fa1b/kiwisolver-1.5.1-cp315-cp315-manylinux_2_39_riscv64.whl", hash = "sha256:431dc224a1a92a5c8f582d96e505196a3b5997a7271076678da2dfde67b77e9a", size = 997613, upload-time = "2026-08-28T10:27:27.507Z" },
    { url = "https://files.pythonhosted.org/packages/36/82/ca26eddd2eda2420dfc56693449c1f821f78b485da9cbde9904c03af3f93/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:61e9a64c7635095a6bfe483e2ff055d437c59bd45f3617a228b37277f0185d62", size = 2235109, upload-time = "2026-08-28T10:27:30.113Z" },
    { url = "https://files.pythonhosted.org/packages/c7/84/97d920881e10840b8d7c7185620298e3e4c88820b05514e3a15a258b08a6/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_ppc64le.whl", hash = "sha256:3c24cd69455e1b00ddf770c13b6e2c33e07d6dc3f2d34add0bf9277c5c6bbd46", size = 2331207, upload-time = "2026-08-28T10:27:32.795Z" },
    { url = "https://files.pythonhosted.org/packages/e2/ce/34d74b8f25acc58800f4c09268371e8d6159cf0f1206f1e4dc7835629b48/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_riscv64.whl", hash = "sha256:27add358abe374ebaa3b8763ef380bc99051b5a4b18d94878366a9e4f59efef0", size = 1986696, upload-time = "2026-08-28T10:27:34.628Z" },
    { url = "https://files.pythonhosted.org/packages/0e/01/f892644014612527aef7031d3306a2ffc60b3cb044f802c1561f8e5e14f3/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_s390x.whl", hash = "sha256:255605693a483db7bd5c79f60437f7bf658f7f520d61aa42722e32257c941951", size = 2496400, upload-time = "2026-08-28T10:27:36.818Z" },
    { url = "https://files.pythonhosted.org/packages/32/6d/d8284e66e697026536e5f418b9cfe56567bffd3c775e3ecfbae373605854/kiwisolver-1.5.1-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:7d38b0c279c3032e8c9cc013b405c6df8e1668dbf15465779aa7f15f61201812", size = 2302967, upload-time = "2026-08-28T10:27:38.803Z" },
    { url = "https://files.pythonhosted.org/packages/46/0a/69a355e27f32ba50d5b6369949b6a1702e122f5277c89bc76d452b81c1c4/kiwisolver-1.5.1-cp315-cp315-win_amd64.whl", hash = "sha256:958254518717542d02d0688d0d20cbf771da5e415e6f49543f92481c850a4540", size = 72283, upload-time = "2026-08-28T10:27:40.491Z" },
    { url = "https://files.pythonhosted.org/packages/ef/d8/7a95be90c33dcdd52204d4aa6384d731443225b887283bbd8b61e7931f6c/kiwisolver-1.5.1-cp315-cp315-win_arm64.whl", hash = "sha256:da3275833be0edbaf4830fae08bae3dc7219f40ce0c37eaa6c25825957e06612", size = 69860, upload-time = "2026-08-28T10:27:41.835Z" },
    { url = "https://files.pythonhosted.org/packages/31/f8/9bc493e7f5707788ba7f621902c68f82dc3a7ba03c78fbd337b026cef1ed/kiwisolver-1.5.1-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:470d420f98d368d6f010633a20659b544c5fdfa5329e6b70219f2ef08fd4a7ef", size = 126336, upload-time = "2026-08-28T10:27:43.379Z" },
    { url = "https://files.pythonhosted.org/packages/d1/82/3aea86b3f99712db825e9ac5631bf99571e818a8b8961ff98cebd798413e/kiwisolver-1.5.1-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:83f78128fa28705fa85d01c59771c72fe81c11bd0e6155edbb9f818983a7d761", size = 67698, upload-time = "2026-08-28T10:27:44.613Z" },
    { url = "https://files.pythonhosted.org/packages/84/7d/8daafc5d2e7f9c47a4f78f8865d86d2a9cf399c2a85f86c44a993594410c/kiwisolver-1.5.1-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:9506e892bcc3b409831d363c6f53e5985e1c8d1f6f6b0256d00358684ff85378", size = 65945, upload-time = "2026-08-28T10:27:45.932Z" },
    { url = "https://files.pythonhosted.org/packages/3d/c9/51dc974d9130da70a8c47a96160123443d387ffe1b6b833d6f91d9429339/kiwisolver-1.5.1-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:cea90547bfd93807e0013a004dc76552be44fad3bc1cc2b38610a9e889ed098f", size = 1588030, upload-time = "2026-08-28T10:27:47.678Z" },
    { url = "https://files.pythonhosted.org/packages/e6/86/f3e1a730e7a995149d8d3ff9e313b6d8a17b2cf1d98a8eff139dc30463fb/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e8e4d953faaded9ec7ede36824e9814082d22d4c7b1eafbfa079ecba8cd0d076", size = 1390760, upload-time = "2026-08-28T10:27:49.676Z" },
    { url = "https://files.pythonhosted.org/packages/4f/3b/8ba25a2b5a0d2375e046f1b72de5179513f0be95aba6e7b094c89303929f/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:7e9c01d3dd7ceba4d1d436cc021d40d592466e40b9bc7f5d83dc4e98a5c9cd8c", size = 1403279, upload-time = "2026-08-28T10:27:51.242Z" },
    { url = "https://files.pythonhosted.org/packages/18/d0/278d5cb8be812740027d5ca0a7eda0c375488a88d6dce0fa60fcc2591ad2/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_24_s390x.manylinux_2_28_s390x.whl", hash = "sha256:37f801b5d7cc0e5a548921308e059fd2b057bb42972b591cfa3049f95423c4ed", size = 1454429, upload-time = "2026-08-28T10:27:53.213Z" },
    { url = "https://files.pythonhosted.org/packages/94/37/bcbab41063ec284c1d200efe5087cf087798c2f8916960aa8a20dd303290/kiwisolver-1.5.1-cp315-cp315t-manylinux_2_39_riscv64.whl", hash = "sha256:e68e151428b5384f766cd25739bf77c7e4a3dc93b5ded7a12118d9fbfdf78ab6", size = 1073225, upload-time = "2026-08-28T10:27:55.089Z" },
    { url = "https://files.pythonhosted.org/packages/cb/c5/ab79dcdf5ae28909a51210ae0a1c579e97ff997b3466414f0d04c0994583/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:8f8fddb8e323bd6eee4e54e69a39243beab22689070f4c66b472c4cc88bb89d8", size = 2334335, upload-time = "2026-08-28T10:27:56.78Z" },
    { url = "https://files.pythonhosted.org/packages/8d/8e/71d047468a189041d9c93f3b76844b924f9793b188c44bd149fa258912da/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:3cc210010fd2f438a3ed430b45f1b501fd13a8618bf984dc2c5ce5b69b78752e", size = 2424982, upload-time = "2026-08-28T10:27:58.639Z" },
    { url = "https://files.pythonhosted.org/packages/7d/37/1347461bbea6d0e1f0580b94ef603b18e72c2be5f667fa1653867361a00b/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:b5664603a253efd3a75716d793d1d3a6a82723b61dc6db767b2460bbbeec4c0f", size = 2062857, upload-time = "2026-08-28T10:28:00.407Z" },
    { url = "https://files.pythonhosted.org/packages/1f/87/c7f0976c9cd0d127643351bc0c9929e0b8899d7f49d4ec238cd909e39c42/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_s390x.whl", hash = "sha256:a7b85b2cc6ea45e5f7e8c9a30bc9fabd47cda09106cbb4b967335c3e6c43b69d", size = 2596022, upload-time = "2026-08-28T10:28:02.183Z" },
    { url = "https://files.pythonhosted.org/packages/e3/9a/59a6f6ae6f938c15076be2c21b6cedea973d71bb1349ec84fa485fab82cf/kiwisolver-1.5.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:ab620eb663952455271ac37f9aaad86b73c969c02f11f53cea405b38e96a4300", size = 2395634, upload-time = "2026-08-28T10:28:03.977Z" },
    { url = "https://files.pythonhosted.org/packages/e9/2d/8982c1fb7926da5bb7ed60318c3665b5c3f941447271ac982960a11b8637/kiwisolver-1.5.1-cp315-cp315t-win_amd64.whl", hash = "sha256:cb6fae641357ed2f6e533c0d3c6504a4a5703621a50c89459e46051d56b61140", size = 75379, upload-time = "2026-08-28T10:28:06.307Z" },
    { url = "https://files.pythonhosted.org/packages/07/78/ba7b6dfa1708b82b373ac056928a30c545d5c1a627df9839dcec3c6c1881/kiwisolver-1.5.1-cp315-cp315t-win_arm64.whl", hash = "sha256:b390aec180a7c054919c04898835e1c77bced23ea8383eb2c570213bf25d1a86", size = 73011, upload-time = "2026-08-28T10:28:07.578Z" },
    { url = "https://files.pythonhosted.org/packages/a9/c4/1407df7512a5b36cc79840e01710dc575733c461b13ab866cae77eaf87f3/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-macosx_11_0_arm64.whl", hash = "sha256:482676e5bd48d70ac99d9fc78863469845421e01184fa83f1f9366dc49f7e974", size = 134002, upload-time = "2026-08-28T10:28:08.881Z" },
    { url = "https://files.pythonhosted.org/packages/16/45/c37a21ad5c0ab581a93c55ad544721aaa1f0ae94edb29c6a678a23d013e6/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-manylinux_2_24_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:072bdb15a3c19a5b5dbc8f8fb1f4e1884bf4f3507eeb4cc6334401274d37a5c0", size = 194292, upload-time = "2026-08-28T10:28:11.06Z" },
    { url = "https://files.pythonhosted.org/packages/a6/c1/69f00d627949580e43d57af0aa465df46868d7c29801c137a55374101294/kiwisolver-1.5.1-graalpy312-graalpy250_312_native-win_amd64.whl", hash = "sha256:a5a00665d1a0e26763a7338d7e911d4598fbc1d50dd0d6b7919b7dc6c5d6569f", size = 73362, upload-time = "2026-08-28T10:28:12.449Z" },
]

[[package]]
name = "librt"
version = "0.16.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/04/f5/9dc696772d241814bacac7880bac32f2930b5a6ebc1f85317b83161a011c/librt-0.16.0.tar.gz", hash = "sha256:ac38d6d8d66bf3d744148dbbc0b8e193e195a51e364ed55e224631f5721891fc", size = 219839, upload-time = "2026-09-29T00:55:32.891Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ad/76/bbdaeb87b7c47b5c7343e90222b9bfa4e4a8a83f647e02933ad0129225b1/librt-0.16.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:fe52bf4641069e7978a14253b036cb9002def1926317e710f2e249f8a8c47742", size = 151028, upload-time = "2026-09-29T00:52:41.508Z" },
    { url = "https://files.pythonhosted.org/packages/fd/0c/ab8ed3dab0085931aec4a792c7eaac8dc6c5ff4691fda3a5360d9d8a9cd2/librt-0.16.0-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:5bcc2c4726ced915b00de0c9856a4eeabfb3fddb93e10e0b8f735b7709358b6d", size = 155283, upload-time = "2026-09-29T00:52:42.873Z" },
    { url = "https://files.pythonhosted.org/packages/eb/36/494e79d460c80c1f030661e8287c9eca5e1ad652dc2b2180b6cd42abce0a/librt-0.16.0-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:ff7baa55f8e7c69851419e50a666015d02a74198716fd45c0125a2112e0a389f", size = 503185, upload-time = "2026-09-29T00:52:44.638Z" },
    { url = "https://files.pythonhosted.org/packages/9b/34/a8464038dd9db6e4381fa2b6eb73dc9a50888d77102c4c139304ac35cddc/librt-0.16.0-cp312-cp312-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:b95d5d92ab83d39e760a52091bb1baba664f3a2351e39b1e16801e5747c2f0e9", size = 496738, upload-time = "2026-09-29T00:52:46.441Z" },
    { url = "https://files.pythonhosted.org/packages/6a/53/e0e5e334ef0c6ed27039d323819368b9ef6712be87d55ee2bf9799398afd/librt-0.16.0-cp312-cp312-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b6d085d70bce51d43c5c7c36d63490770180d8779e71c49305c87b4213918de7", size = 513818, upload-time = "2026-09-29T00:52:48.068Z" },
    { url = "https://files.pythonhosted.org/packages/ad/f7/7ce72cbf19d0addd05090b339152fd0548a02562c2866a603e6e3b3da2df/librt-0.16.0-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:36e53948e99bbe3ffea257124cfcae1cfb01831555c9a9c903c9f9a72db7fd07", size = 531952, upload-time = "2026-09-29T00:52:49.816Z" },
    { url = "https://files.pythonhosted.org/packages/83/22/0b1bcb6a8e723c8b4fd60dfc8ae8ec6461c54073fbc8685efeb8d900d407/librt-0.16.0-cp312-cp312-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:54d11f726aae9df5a6ffbbf0a03a52449bbac84a53ef03669cb41cdfd4ae41bf", size = 524465, upload-time = "2026-09-29T00:52:51.354Z" },
    { url = "https://files.pythonhosted.org/packages/64/2e/e9c23b8b9df1813da1be205deca9606beb7ddd033972246cd426d05374a0/librt-0.16.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:4323193ac0cd025f85af531df8ba91bf24d1973b401697347a6282e8fd3fcf5e", size = 543191, upload-time = "2026-09-29T00:52:53.284Z" },
    { url = "https://files.pythonhosted.org/packages/bc/e5/6a8b21b342c03ed7e230fa3afbfd2edc58e6e87ef1f0d11fa2b9a748c252/librt-0.16.0-cp312-cp312-musllinux_1_2_i686.whl", hash = "sha256:e42f8e098b9c5396fefa05fb1cc7e33b0e08fc51da106b5de4a45fd22aac6743", size = 546979, upload-time = "2026-09-29T00:52:54.932Z" },
    { url = "https://files.pythonhosted.org/packages/84/9e/b5129023eced1be01e01c22757f53be551d463b1bb7264f787927404c1d6/librt-0.16.0-cp312-cp312-musllinux_1_2_ppc64le.whl", hash = "sha256:39ec1d5a14e37baf1450a6cabf03fe552340808bf1ad9d71824ab90117716459", size = 555317, upload-time = "2026-09-29T00:52:56.869Z" },
    { url = "https://files.pythonhosted.org/packages/71/89/28bba5938c725fe91f06bf93f7fa6c6b150229df53a87b454b0d5c2a796e/librt-0.16.0-cp312-cp312-musllinux_1_2_riscv64.whl", hash = "sha256:d1aabe3925cbb4a08d15b7b20ba4011b53019da0c4173a25155139b7b1baed65", size = 535846, upload-time = "2026-09-29T00:52:58.475Z" },
    { url = "https://files.pythonhosted.org/packages/22/92/63773026614f888c5d4e370e395ce42ca604b89f70b3acdfedbf94851b80/librt-0.16.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:300c3ffdc459f4a779a8411ecb188e3ac0b1ff3a3a7b099642555dedae06c69b", size = 573700, upload-time = "2026-09-29T00:53:00.127Z" },
    { url = "https://files.pythonhosted.org/packages/66/8f/347d4677eefb57cd9f8e01d95a1dcee9a91b4e44e664173c32ff6f3752e5/librt-0.16.0-cp312-cp312-win32.whl", hash = "sha256:c17194318e4c0c0348b36f36c2ec7534436fe0a4c15582403162a4f08c80797a", size = 106158, upload-time = "2026-09-29T00:53:02.031Z" },
    { url = "https://files.pythonhosted.org/packages/f0/2c/5193dc81127cd5ddfad031391b046bf32dda219b38463ab872407ca30646/librt-0.16.0-cp312-cp312-win_amd64.whl", hash = "sha256:25a58a19ea8d83b68209f04912df765e9260635ef77646542ed4b4abe6bc7940", size = 126176, upload-time = "2026-09-29T00:53:03.445Z" },
    { url = "https://files.pythonhosted.org/packages/ff/3d/9668a400c8dd81d162eba38b33fa49fa6205f1a64493570a13fbb815c3ee/librt-0.16.0-cp312-cp312-win_arm64.whl", hash = "sha256:f7be7cf555bc30ec12622e9447299cc4a9b8ff307548b634794353db0c2065dc", size = 116572, upload-time = "2026-09-29T00:53:04.815Z" },
    { url = "https://files.pythonhosted.org/packages/46/cd/ae5e0e9dba45d1399aa04a5395bcc0bead40d9fa06dc903634a7b4d7473d/librt-0.16.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:c5e6144e68b577f157519f2ba88ca20e3ed61c29b00e5cdfa76cd2d45acf059a", size = 151036, upload-time = "2026-09-29T00:53:06.284Z" },
    { url = "https://files.pythonhosted.org/packages/41/5a/48a16e323c5f9447a94cce7b59babf60fa04e62c3365ecf060c77ed8b320/librt-0.16.0-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:33f41443a1f4e1f099331b3d8120e409fbff84b9760bc1cc9ea496f37ddaa5cc", size = 155211, upload-time = "2026-09-29T00:53:07.72Z" },
    { url = "https://files.pythonhosted.org/packages/3f/29/0f59299eb4251a409b2e690ad4b7d9f8a676db829d7817ec961f32b44f7e/librt-0.16.0-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:7e510b7770bee609617a3374a96548eb114cae048023e3f049ee449e7ff2db32", size = 502587, upload-time = "2026-09-29T00:53:09.191Z" },
    { url = "https://files.pythonhosted.org/packages/de/ba/d6fb4ef8d1537c396079d72289f16be7cd35a366e5065c51253fea2760b6/librt-0.16.0-cp313-cp313-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:efc49c462d4516b8a58b00b490078fa64689fd1fe66970cc190131d7afb8027e", size = 496146, upload-time = "2026-09-29T00:53:11.016Z" },
    { url = "https://files.pythonhosted.org/packages/52/fc/8c50dd4d7cc97c0ee8f252c8a3104980f234391cf1519b554e8b9de08b60/librt-0.16.0-cp313-cp313-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:92caf82ebef5e12d21c72242b70d1e92536f1711cf2a727a4c276de4b4469087", size = 513336, upload-time = "2026-09-29T00:53:12.655Z" },
    { url = "https://files.pythonhosted.org/packages/a9/59/16c409c56f708eda2db9a0553662845d45e3871c77d70a240dae3f3bdc56/librt-0.16.0-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:17bac7f7a16b328fff77e440287693eb017abde913595b5827ebccbc21ecd8a6", size = 531689, upload-time = "2026-09-29T00:53:14.39Z" },
    { url = "https://files.pythonhosted.org/packages/88/82/d34772a6c29d1446dcca6e64d74062efd508523ab351aa16625a4689d5cc/librt-0.16.0-cp313-cp313-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:5b976054553670829985ed767feb78fb6bcede0175327c4844dd5c281c1be659", size = 524537, upload-time = "2026-09-29T00:53:16.064Z" },
    { url = "https://files.pythonhosted.org/packages/77/8f/24c5631313746131ccee53bc91fdc8374f9cf25e0082a1fee9c93bb98acc/librt-0.16.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:0058f9d68721094105917254c72ac0569117bb7b13b9769cf45d26d89f9d21cd", size = 543231, upload-time = "2026-09-29T00:53:17.939Z" },
    { url = "https://files.pythonhosted.org/packages/f2/cb/5f8e0d41dbd8b499c2265e939c31acc9ba59845565bf99539ad1c06aebcf/librt-0.16.0-cp313-cp313-musllinux_1_2_i686.whl", hash = "sha256:30b7beaf3f4487b7d8adef1f158b49067cb4d5a19fa7a3bf31a4e7a820e435c5", size = 546499, upload-time = "2026-09-29T00:53:19.666Z" },
    { url = "https://files.pythonhosted.org/packages/be/61/063052de441d1385f59cea4223f184bf9e5d125de1ae3239b490aa1e486e/librt-0.16.0-cp313-cp313-musllinux_1_2_ppc64le.whl", hash = "sha256:468df902df016a06eb0e40b0747dc8d14e47d7a38b18b63b1fb167d85cb94d63", size = 555261, upload-time = "2026-09-29T00:53:21.292Z" },
    { url = "https://files.pythonhosted.org/packages/14/11/a2ada0529372268d6401afa9d457a095b68cd7753532b6f7f33049a19b43/librt-0.16.0-cp313-cp313-musllinux_1_2_riscv64.whl", hash = "sha256:aea7b1f2b125dad5de85f049136651bff256c883c65e6b9209b2da0a1ac3cdef", size = 536029, upload-time = "2026-09-29T00:53:23.07Z" },
    { url = "https://files.pythonhosted.org/packages/23/9d/5bb6d38853382986dca702fc7e06c8256d30f5fa0676d882773b744610dc/librt-0.16.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:a8afb6557920860b7a3a596eb804cf37e09e7cf8a803db2478c202acc72d8c2e", size = 573748, upload-time = "2026-09-29T00:53:24.696Z" },
    { url = "https://files.pythonhosted.org/packages/99/f6/0025cde35ff7f607684dc775a2b2d732cce2561cec050a6ee1fb2e1fc6fe/librt-0.16.0-cp313-cp313-pyemscripten_2025_0_wasm32.whl", hash = "sha256:77c7a2b4fe2c1369e0d5aa1cade26740a7b14be32fbc9a5535d617d20065c39d", size = 79861, upload-time = "2026-09-29T00:53:26.089Z" },
    { url = "https://files.pythonhosted.org/packages/93/93/303b8592909bd583f83f02818ffbea3f7647ca1e22b1cd5465d04b8145fe/librt-0.16.0-cp313-cp313-win32.whl", hash = "sha256:02d89c813d5ff74b17df72d3a34819d132cd168e56b81bf755b809bd9e46b8c4", size = 106236, upload-time = "2026-09-29T00:53:27.43Z" },
    { url = "https://files.pythonhosted.org/packages/cf/24/80bbb463c60ed18e29cb26aba386ddb76609580e4e7160710e550587018c/librt-0.16.0-cp313-cp313-win_amd64.whl", hash = "sha256:14ed6ebe3e4f85f326d7920011ad30ff49ed9334e62cf88caef9ba973d9e3a92", size = 126180, upload-time = "2026-09-29T00:53:28.7Z" },
    { url = "https://files.pythonhosted.org/packages/43/80/b1a6fbdd7da825cdd55c71aa81eb6cfa82c513c360774152eacb50b4a771/librt-0.16.0-cp313-cp313-win_arm64.whl", hash = "sha256:83d4041a3d9b2fd053a8a4e1f22878b3e5833e2712956382d5c048d791454e91", size = 116557, upload-time = "2026-09-29T00:53:30.012Z" },
    { url = "https://files.pythonhosted.org/packages/1e/93/9e0cf7da129a93c3dc7f45bc3cd4a660f2aaa995aa8a6f95c2583ef41239/librt-0.16.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:931a0bb0fcac88f263e269e46eb30ba8e21402cd3c62ca40cb97034c0693fab1", size = 149844, upload-time = "2026-09-29T00:53:31.391Z" },
    { url = "https://files.pythonhosted.org/packages/8f/26/8a90d2a8f2b2e471bb486b7aec117b8ae622715ed6c39853aec48ea20073/librt-0.16.0-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:1bc17e54e5305f8d40b7ca203671ff5a9e59c1d0f8ea0f625dcca53a3984de11", size = 154111, upload-time = "2026-09-29T00:53:32.718Z" },
    { url = "https://files.pythonhosted.org/packages/35/ce/67abb46258da4d3e42ff5b141db6f38c59357bef84c7979f183b22f924f1/librt-0.16.0-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:877698bf6bca5721d8be345f2fe09778e40ecadea8b58c73075f2b1a53666bf2", size = 494234, upload-time = "2026-09-29T00:53:34.466Z" },
    { url = "https://files.pythonhosted.org/packages/12/f9/ea7162414a16f8f1bbd3b493ad6d22b926c5471916e078350bdbca8c4e5f/librt-0.16.0-cp314-cp314-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:5981c011b306781ce561e18e14230a14524a3d8109b97553666c942c18f31a96", size = 491173, upload-time = "2026-09-29T00:53:36.124Z" },
    { url = "https://files.pythonhosted.org/packages/b1/09/9b3e869060dd33f9989b80ba4fea306f6db8cecefcdfe6d7346ef0603f65/librt-0.16.0-cp314-cp314-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:afced3dfc17cd805ecf7a3d77996a71cf5f2c75aa66eb0c21a9930f4fc992f86", size = 505547, upload-time = "2026-09-29T00:53:37.686Z" },
    { url = "https://files.pythonhosted.org/packages/50/07/79007d2165f649ea93e08c0962d1d62c70af9cde77965255095bf9d96f9a/librt-0.16.0-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ca8052401c55d7511dda6760719fda7618067e83535d7d0010096d216c34b667", size = 523057, upload-time = "2026-09-29T00:53:39.301Z" },
    { url = "https://files.pythonhosted.org/packages/61/0c/8fbaff66d0ba376d8864653f5acce1569bae27e89648671f26f7eca67ab8/librt-0.16.0-cp314-cp314-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:1e511762a074005bb0aa569166779834e75e438370226930d0ce1866d4b6a33b", size = 515158, upload-time = "2026-09-29T00:53:41.012Z" },
    { url = "https://files.pythonhosted.org/packages/df/2e/23ff0dece76f07a4124413a57682efa0bbeb5765ac0122bc0955513f82ca/librt-0.16.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:f1e8591bd8a5a628cd7f07954c6a1592359a878bf032957a8e9057a41d644311", size = 534183, upload-time = "2026-09-29T00:53:42.451Z" },
    { url = "https://files.pythonhosted.org/packages/26/c4/e11dea21d9a29486eba78887380374189d472734fa32cc50cb37ca44d3d0/librt-0.16.0-cp314-cp314-musllinux_1_2_i686.whl", hash = "sha256:a4aaefb4ba6c07e1aeebb2795c8958148f1d6f9af3b555b53d23d766edb6d67a", size = 540663, upload-time = "2026-09-29T00:53:44.272Z" },
    { url = "https://files.pythonhosted.org/packages/44/75/e873ae158a8b7f5359be33e7fd6c1fbe02d9a78a3e89a77de6b0e837f476/librt-0.16.0-cp314-cp314-musllinux_1_2_ppc64le.whl", hash = "sha256:d92db7a0f6aee44f1baee94750457e8d2d1c6ccea41842de6268d34e8dc7eddd", size = 545908, upload-time = "2026-09-29T00:53:45.812Z" },
    { url = "https://files.pythonhosted.org/packages/ba/36/8939d3f6a93e11bd9592e6fe28d2b44f1c2dc4bed6e22e72359a91e18ffb/librt-0.16.0-cp314-cp314-musllinux_1_2_riscv64.whl", hash = "sha256:378dfaffb38e59c24a87cde5713cd865d51ff7383fa12947f3907f306ea1ca55", size = 523302, upload-time = "2026-09-29T00:53:47.596Z" },
    { url = "https://files.pythonhosted.org/packages/71/14/35309f44a077f0f42ade0e2e7cd88c0cea760c661af205c01ea90d3c0e1f/librt-0.16.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:3e0c39bdc85370422e8b637be76eb1fd07d30967551b03e62267dd156f553152", size = 565911, upload-time = "2026-09-29T00:53:49.278Z" },
    { url = "https://files.pythonhosted.org/packages/78/0c/df6255b94967f3159ebc46f08d8e783c12da6ee269ddb74b2efed63c640c/librt-0.16.0-cp314-cp314-pyemscripten_2026_0_wasm32.whl", hash = "sha256:1b384b90ab79a7bc30b566895809a636e0666f21f3cf12b54823d025b7e83839", size = 79119, upload-time = "2026-09-29T00:53:50.938Z" },
    { url = "https://files.pythonhosted.org/packages/6b/44/d30d5a5461378c9d33f36736c6791c3b4c4ba4b1ffe0da7350aedcb2c9a0/librt-0.16.0-cp314-cp314-win32.whl", hash = "sha256:52327da75a94012e7f932f913d20d3876bed3c102be00e6c3e8600ff7bdd58a7", size = 100140, upload-time = "2026-09-29T00:53:52.205Z" },
    { url = "https://files.pythonhosted.org/packages/c2/98/769712f356a1e897df3581bb0c3100375d054a000de26099360ea65b5111/librt-0.16.0-cp314-cp314-win_amd64.whl", hash = "sha256:3f0b8114c44b2ac06ff5dacd08e07e8e807ff4f46083f2a1602685122559be41", size = 120464, upload-time = "2026-09-29T00:53:53.495Z" },
    { url = "https://files.pythonhosted.org/packages/bf/d3/ae2abccc8bdc8b063c1613a77686e17b74e9d3d60cfe6f12c63fa2821b9f/librt-0.16.0-cp314-cp314-win_arm64.whl", hash = "sha256:8caf96a4ef8fb27d0ac0d1ad8337d26a240acd4a02fe4345d0a8f264753e8f99", size = 110889, upload-time = "2026-09-29T00:53:54.817Z" },
    { url = "https://files.pythonhosted.org/packages/e4/26/0737d4be058dd6376eade7dd8b380d4b869b6394cee929393a5a431c45bb/librt-0.16.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:953107e2f68d0f3512c48f898b0dbf0ce5cc52bba0f318d847c985dc555ee4cc", size = 159838, upload-time = "2026-09-29T00:53:56.22Z" },
    { url = "https://files.pythonhosted.org/packages/01/96/9bc96531d7c620e9949af904470f02e3fa8f35129ab8e8f281c51eaa3788/librt-0.16.0-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ad37d5b9abd49c9a655dcda7ea52a8a752884062ef1ee71ae17c2f2a0f81fe6a", size = 162018, upload-time = "2026-09-29T00:53:57.532Z" },
    { url = "https://files.pythonhosted.org/packages/0e/fa/b0289dcb186eb3f97221ba00da5f4bd3ba7fa5e99752d48aa8d336615334/librt-0.16.0-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:2c4aa329c17bd1aaea4f6e89335d8ccd494b3a5830b6654462273e50e11023f0", size = 703983, upload-time = "2026-09-29T00:53:59.024Z" },
    { url = "https://files.pythonhosted.org/packages/d9/ab/05ebbbde7530fc5eeb58fbd1581522a9f64f132fa703c4c595eed6e14760/librt-0.16.0-cp314-cp314t-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:0ead24d2562a49473dddd9efef8581f020007eb0054389c3ee3ffad38b1ca4c9", size = 683847, upload-time = "2026-09-29T00:54:00.671Z" },
    { url = "https://files.pythonhosted.org/packages/a3/75/f52aeecd4dbadbddf80725ba7de126d8bd5d0eb66247eae17a81ed90dd4d/librt-0.16.0-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:02118f56a9c36ddd07dfd9b919d9ecc117ba20a90987d56aa4c429fa34509188", size = 698045, upload-time = "2026-09-29T00:54:02.247Z" },
    { url = "https://files.pythonhosted.org/packages/e6/55/fa277a835cd6eb42380591ceb85f48c5b4d2b2d7e2cb9869e1e17d24d237/librt-0.16.0-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:4e29522c62e28595ff7e324c6834ade51127707f0e255b18d1c1cf03d39c1048", size = 724640, upload-time = "2026-09-29T00:54:04.078Z" },
    { url = "https://files.pythonhosted.org/packages/25/e4/2cf64354f3fde8ebd591b3b48f96510bee24ac5f7d1e567adbbe210abdbd/librt-0.16.0-cp314-cp314t-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:3ff4b2367926b69c6215635902cccb04048e73094e9862900d27cb2c6bbff143", size = 731748, upload-time = "2026-09-29T00:54:05.741Z" },
    { url = "https://files.pythonhosted.org/packages/f8/c9/c180af3e94e01aa529fa93d7733fec2abc47f222345400cf21d5481d5f8a/librt-0.16.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:c6f1b27bf1632a7e016af9f145f82be95e1edd7721a646505c21059257cb5a04", size = 754960, upload-time = "2026-09-29T00:54:07.38Z" },
    { url = "https://files.pythonhosted.org/packages/95/d6/01073aa78c58f356b10d9c57b3fe9abb143df338142bcd316df417b89db0/librt-0.16.0-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:5696d7f52e7b37217cb3a8f92c744fe835942602fdd4c1a8bc4741d3bfdce15e", size = 747000, upload-time = "2026-09-29T00:54:09.06Z" },
    { url = "https://files.pythonhosted.org/packages/f7/d8/1de3783908658d697a8cfc00582f61299ffba7796d7260c112e4700b1109/librt-0.16.0-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:6072e92dd876ff6ceeb6cf371e35e51f479349837391341f479b08df4564242b", size = 749569, upload-time = "2026-09-29T00:54:10.702Z" },
    { url = "https://files.pythonhosted.org/packages/b7/32/e817f66c96d6caa8bb8435ff93c4c220624d59efc506be59ab98fcd01d0c/librt-0.16.0-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:39ca4f2f2fe05de8e63493da592d84311adabe5bef52b193851981da9816b302", size = 729483, upload-time = "2026-09-29T00:54:12.25Z" },
    { url = "https://files.pythonhosted.org/packages/7c/c9/23992ccd2b9d22798fdd0f61353183a47414e651da782ad83eb680f50833/librt-0.16.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:f9807485a908f00355820f18e91e045ffdcdc5adb68aaec40a1e2b88c5f7bba1", size = 776584, upload-time = "2026-09-29T00:54:13.837Z" },
    { url = "https://files.pythonhosted.org/packages/67/3b/e8af957f08e6e2e8e566b099e43d2748418aa565df6ee1d9d3331209fdfe/librt-0.16.0-cp314-cp314t-win32.whl", hash = "sha256:94be5cb7bca4df6201f4183e9e4fa2086c655283d20b38cd84500a69057575a7", size = 104402, upload-time = "2026-09-29T00:54:15.568Z" },
    { url = "https://files.pythonhosted.org/packages/ca/1c/946e6443d7cd32347a086043395e421e52fd603c9163d2ec970ceab8eed6/librt-0.16.0-cp314-cp314t-win_amd64.whl", hash = "sha256:d46ca272b251d033dd4527b0dec5f261a28a52bd5fa0f99c117b0a1f8588cc2d", size = 126227, upload-time = "2026-09-29T00:54:17.165Z" },
    { url = "https://files.pythonhosted.org/packages/c2/a3/bc4f9959d3c62bcbf9e5fd3470a8bbd8bf33224ed4c25d7fba173201b8ac/librt-0.16.0-cp314-cp314t-win_arm64.whl", hash = "sha256:b9d6d4b14e92d876f8026b54c20c445f36425214c1081dc76f74e40db386b82b", size = 116493, upload-time = "2026-09-29T00:54:18.567Z" },
    { url = "https://files.pythonhosted.org/packages/b6/4b/10fdb42dfab4c1533e1570e686b18e86ff4328b406361b39fb3016667638/librt-0.16.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:6fe436af2eaf630474f491af5d032cbe45f93fcff5c3b9fe4ab194a7255b20ff", size = 149829, upload-time = "2026-09-29T00:54:19.933Z" },
    { url = "https://files.pythonhosted.org/packages/8e/30/a90ca13f1d3d91af1680000a4038536907018fbd51764767287a05d28b8b/librt-0.16.0-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:8ff5d26c529336be9bd7ae04483235d77778ee7d6444a95353102b542601ce81", size = 154522, upload-time = "2026-09-29T00:54:21.306Z" },
    { url = "https://files.pythonhosted.org/packages/5c/dd/bcf364eacfa070bb1fc88d503111ae7177914197ba1fa717c748926e7930/librt-0.16.0-cp315-cp315-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:909d8e3c1faee44cb762b1c519ff8613dcc5ceae5c99987a00917b5a31fd1d6a", size = 497593, upload-time = "2026-09-29T00:54:22.798Z" },
    { url = "https://files.pythonhosted.org/packages/18/c1/2c4e81e347bdabfe8346bfc6dc37ae5e154d61c88e30848ec0606025a5e0/librt-0.16.0-cp315-cp315-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:6d4a64283ee61824b5790de882bc68e2d9d7a5143537cb7a966f7354f71646d4", size = 480459, upload-time = "2026-09-29T00:54:24.364Z" },
    { url = "https://files.pythonhosted.org/packages/ab/d7/fef2a3cb8400701be496f6e459876f650b3451f407e30cb243de571ae615/librt-0.16.0-cp315-cp315-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:5810ba811297fdf37a1531a57667cb8ace0842013ca8606bf9eb7c24cf4be154", size = 507814, upload-time = "2026-09-29T00:54:25.997Z" },
    { url = "https://files.pythonhosted.org/packages/e1/6f/53762927a32e9dc9eb1d1c1f3528da281290c86d96929a8af652f671266e/librt-0.16.0-cp315-cp315-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e56aaf8c167548dc8e5d6f3bd0f48dcdd299a23c73be3f744aab79d99e9c7f5d", size = 525114, upload-time = "2026-09-29T00:54:27.747Z" },
    { url = "https://files.pythonhosted.org/packages/6c/67/0b9d031f303c4e8c691a9a8ef9d272f13b530c11cc563b819df621b6a348/librt-0.16.0-cp315-cp315-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:8f36c58e33b304b525c6c9c5076399c6ebf1109e17b9051a05a407b091b9215b", size = 520465, upload-time = "2026-09-29T00:54:29.331Z" },
    { url = "https://files.pythonhosted.org/packages/ae/d5/2056a3a85864e882eb17a203a10ddb26fa748bc9718ec67e79059ab46cae/librt-0.16.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:242e00b3d4fa37c3d3c1ca5f5c9adb7d909ddb1eac9c41f2787320d00caa0af2", size = 537257, upload-time = "2026-09-29T00:54:30.915Z" },
    { url = "https://files.pythonhosted.org/packages/54/57/e0d79790c163cbc0909e209a6f62e30bb713b647f905a176cdc64848fd4d/librt-0.16.0-cp315-cp315-musllinux_1_2_i686.whl", hash = "sha256:0253721561787b8df8443eb347b7a6461015354e5bdd37ee38a41fef220d2bb0", size = 527442, upload-time = "2026-09-29T00:54:32.478Z" },
    { url = "https://files.pythonhosted.org/packages/aa/50/1c0c95aba7af51f4752ea34fbf2eb79b36e7cae3a72536248e8c735de735/librt-0.16.0-cp315-cp315-musllinux_1_2_ppc64le.whl", hash = "sha256:3e483a8d69ede8067db70c0e83007423b6925de6fd53afed01d66160f2e9398c", size = 548139, upload-time = "2026-09-29T00:54:34.183Z" },
    { url = "https://files.pythonhosted.org/packages/98/91/a8a43dd5138d4f55f88846b8f0c85454a4fad69952cebfcff9948f831290/librt-0.16.0-cp315-cp315-musllinux_1_2_riscv64.whl", hash = "sha256:69ba927445cfaaffb4081003ef5224c55a5c2ab67ef956f416ef744916e44121", size = 529708, upload-time = "2026-09-29T00:54:35.761Z" },
    { url = "https://files.pythonhosted.org/packages/2d/41/d5226881ab2b7c20d9d587b37bdd4a0ec8775a96d00ca87ac9f385587db4/librt-0.16.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:d6a365f2ab45a984d0e00eee0dd17f599ceab8cadab6ea07b6111c8132fc0e42", size = 567781, upload-time = "2026-09-29T00:54:37.409Z" },
    { url = "https://files.pythonhosted.org/packages/bb/bf/2345ba57a626e8c78c4ddcc724636a8df5a593fe46c1ee76bbf477e32b0d/librt-0.16.0-cp315-cp315-pyemscripten_2026_5_wasm32.whl", hash = "sha256:f01f3805f2dae4781c0c34b440e31740d082950bdaf89a6f601ad589a28af57a", size = 79177, upload-time = "2026-09-29T00:54:38.792Z" },
    { url = "https://files.pythonhosted.org/packages/1e/40/99e77936cc9207f629b077bf7cbc5e2f0827cddd7c29792f04ef881bd2c3/librt-0.16.0-cp315-cp315-win32.whl", hash = "sha256:b0e3e721c75d2e79a76d4422c79d7ba705fe1bbafec907037fe7a657a480a0e3", size = 100127, upload-time = "2026-09-29T00:54:40.251Z" },
    { url = "https://files.pythonhosted.org/packages/56/1e/801fe26bc622061b9dfd010e166d94142cb774b733217e6d98d1c0cf2638/librt-0.16.0-cp315-cp315-win_amd64.whl", hash = "sha256:bc02954b1295de798bbdb0b4e2d8a28c2117de8b5c73dcbeb27dc32572dfb971", size = 120480, upload-time = "2026-09-29T00:54:41.722Z" },
    { url = "https://files.pythonhosted.org/packages/bb/a9/d533983055bd36e112627384c2c038845d1df882540b8bcefb566475640b/librt-0.16.0-cp315-cp315-win_arm64.whl", hash = "sha256:c5db585d43449a5f54303d4b2774e45e1babd975cfe1630a3d708c0b80c3e560", size = 110915, upload-time = "2026-09-29T00:54:43.052Z" },
    { url = "https://files.pythonhosted.org/packages/55/fe/d62238fa9c653b0e0613290349467cb65711b5800e8e474f45e942a0ad95/librt-0.16.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:f06c689cb14afd9b612727553a5ec5a40febf113ca41c4413a2b0b334285884b", size = 159714, upload-time = "2026-09-29T00:54:44.497Z" },
    { url = "https://files.pythonhosted.org/packages/f3/ac/f31efe7818700be72ba4f9af8a80fa67c39808c8d26dacc55dc1f6f35172/librt-0.16.0-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:13b4e8aba90b0b1c82474e9844aa9ffe7ad3faa484350e1da64cb8188d903134", size = 162086, upload-time = "2026-09-29T00:54:45.968Z" },
    { url = "https://files.pythonhosted.org/packages/d9/16/4d7487bf86a9d7e8e18f37ba5538789233ea693637379b75701bd35ec9de/librt-0.16.0-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5a269c46ae327d8e6f8c1f85f7516cb52c0fa48127565a1105a4f4a05ff2a0b4", size = 712727, upload-time = "2026-09-29T00:54:47.486Z" },
    { url = "https://files.pythonhosted.org/packages/77/74/50cd550ccc1a517b9ed62347625c01ddf8c4afad66490312677c011458f6/librt-0.16.0-cp315-cp315t-manylinux2014_i686.manylinux_2_17_i686.manylinux_2_28_i686.whl", hash = "sha256:a33e0dae1f8592146a4764d54ce842b278732d21a84e17c3bbe6b1bc158a2248", size = 681106, upload-time = "2026-09-29T00:54:49.126Z" },
    { url = "https://files.pythonhosted.org/packages/df/5d/7293f712975ee6fdd2251411fd9ef1c62bc99c7b83ecbe62dbc999b1fab7/librt-0.16.0-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:47ada6ea32636492c61aa8ad27ae3b9404bfe7a97e3ba946d1984236cc741da0", size = 705921, upload-time = "2026-09-29T00:54:50.905Z" },
    { url = "https://files.pythonhosted.org/packages/67/f7/8aab946f11d59d1bece9ffc65d994b200c789a8ca5a95c17e17e609f912a/librt-0.16.0-cp315-cp315t-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:c43bd6e642d8a248c114327f98dd25ac5a7cb5aa168ef02f0559b91874df16b8", size = 731786, upload-time = "2026-09-29T00:54:52.584Z" },
    { url = "https://files.pythonhosted.org/packages/43/76/1c42ab31e7cb8384ebf6d3af607213c495222474f4940443ae7639ab7685/librt-0.16.0-cp315-cp315t-manylinux_2_34_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:c3d1bb7841a816ace6449bb26d3f9560dbfa20e71c568d23f0f62bf1e68f50b1", size = 744964, upload-time = "2026-09-29T00:54:54.217Z" },
    { url = "https://files.pythonhosted.org/packages/6f/2e/4b19982d933d2dfced671e840b219e4c1cd3f507df6e6dabb51bbd4e3850/librt-0.16.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:3931f7a3db322e7f44e02a280e3949326ce9579ad388ee8d691dc7c76da9fb70", size = 765305, upload-time = "2026-09-29T00:54:55.815Z" },
    { url = "https://files.pythonhosted.org/packages/b8/1b/e872583de2dcb3ac7746e7a2321aeeb168274f3952a87dc66e05ddb29faf/librt-0.16.0-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:f4462528b6000afe8f16907b5c7c2553abf1df005ba5140e6eb394541c3624c3", size = 744959, upload-time = "2026-09-29T00:54:57.532Z" },
    { url = "https://files.pythonhosted.org/packages/10/de/a18c6bcfb297af2674233e90b3c3661c3a0af0f1434a0c966d2ef708a835/librt-0.16.0-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:80039ba9b6a7d5f1a0175a4cca6bbefead87bd854c80abad1cb30afe47a830db", size = 758138, upload-time = "2026-09-29T00:54:59.484Z" },
    { url = "https://files.pythonhosted.org/packages/22/1c/0df1d732539c297bb1a093e1fe3204d2faf76a9022cf4e1d1c2fce059790/librt-0.16.0-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:7a1d272724b581bb6bc769dfdafed6da2ecc9886ba2450311de55a4ac2e1e9cd", size = 744268, upload-time = "2026-09-29T00:55:01.179Z" },
    { url = "https://files.pythonhosted.org/packages/a2/f7/ccaf31331f20c91a5bd9bd48ffc3f743f9c81bb5720cc7b2a720ca204f0a/librt-0.16.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:fbe4fb8c5445f7496d7f7f6bb0807875d09d47e6771ffa175fb2df2895fb86ba", size = 785783, upload-time = "2026-09-29T00:55:02.938Z" },
    { url = "https://files.pythonhosted.org/packages/c1/ea/7421d9e6db894cd6cd788b604b3394a163ded6b942052b6f96c23ccf08e1/librt-0.16.0-cp315-cp315t-win32.whl", hash = "sha256:375bfe6b572a8f6cfc398709356046173bf27e64c4c5edaf5f7062f051fb4bf9", size = 104355, upload-time = "2026-09-29T00:55:04.533Z" },
    { url = "https://files.pythonhosted.org/packages/85/6d/7c31a506eb847bc58aeb2402d58e17605e821f68ab5df5e66fe274a6df41/librt-0.16.0-cp315-cp315t-win_amd64.whl", hash = "sha256:bd3150023d3dc2bc70f3784e59ffa1140d56ddba3d8125b3d6f9f85221279bfc", size = 126134, upload-time = "2026-09-29T00:55:06.017Z" },
    { url = "https://files.pythonhosted.org/packages/36/69/7a5d10ac409c4da0355e054a14371871da9b5557fcc42772cd00181c6cce/librt-0.16.0-cp315-cp315t-win_arm64.whl", hash = "sha256:8ceafb70f2a4f0826f11031942e59c0728fd98da112dc346d4352bde1e486866", size = 116391, upload-time = "2026-09-29T00:55:07.484Z" },
]

[[package]]
name = "matplotlib"
version = "3.11.2"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "contourpy" },
    { name = "cycler" },
    { name = "fonttools" },
    { name = "kiwisolver" },
    { name = "numpy" },
    { name = "packaging" },
    { name = "pillow" },
    { name = "pyparsing" },
    { name = "python-dateutil" },
]
sdist = { url = "https://files.pythonhosted.org/packages/e7/c8/9aa712a0afb882649424dd8de8ad9aa6235e796e84c6052e8f6dc1598d0d/matplotlib-3.11.2.tar.gz", hash = "sha256:cec596316640f2b394b8f0daa0ea61a8eae82d017b620b9f202befb972a59ea4", size = 32660610, upload-time = "2026-09-11T19:05:31.214Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/cb/ce/1bfcc4873b121597791ad74032943b123218c0613af0b97e8dd05e916fb1/matplotlib-3.11.2-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:ef752769cd962f39ea0b6ffc82d1ea43a0012c5a6157c7a075212fa509cfcff2", size = 9476466, upload-time = "2026-09-11T19:03:19.45Z" },
    { url = "https://files.pythonhosted.org/packages/a6/c4/7f5f3601ee69baf072c0c7d3ce60c03e0618621c5a56c34a62a460e29d11/matplotlib-3.11.2-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:ef31985c4dedb5f1424e1aec6849a47dd37689cb7fa3c20b1b82187f26806261", size = 9305583, upload-time = "2026-09-11T19:03:22.39Z" },
    { url = "https://files.pythonhosted.org/packages/b8/90/2b3fd67ee273163faeda6d514be70b5596eaa0fd77b60ffc294ad0b34f5f/matplotlib-3.11.2-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:df4f7784aca81a94f254c0a2767d592ee25f407e488f5fa7203e51093fb6ca27", size = 9860353, upload-time = "2026-09-11T19:03:25.049Z" },
    { url = "https://files.pythonhosted.org/packages/f4/84/32549e7a462dc311aed2ab62e5d2538028840b5c53a8be0195c789937c3d/matplotlib-3.11.2-cp312-cp312-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1b9a7ad579856284135e401ecc918c5f8a017ee30539298862a109f51b971710", size = 10670348, upload-time = "2026-09-11T19:03:28.108Z" },
    { url = "https://files.pythonhosted.org/packages/84/39/02e21b74f7439bd643d717ea846006d46e309e6d29b632b57751265311d6/matplotlib-3.11.2-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:3aa4b8516fd26659e4363abbf317c703d9116496c5db2e9d0609a2866dd39dd2", size = 10810580, upload-time = "2026-09-11T19:03:31.402Z" },
    { url = "https://files.pythonhosted.org/packages/04/93/0d239bde12b308262265c2d98909b2f0ecad2b5deeae96241642e822e9c7/matplotlib-3.11.2-cp312-cp312-win_amd64.whl", hash = "sha256:c5c1c68ee401fc98271263410f0e5ce88285abacf7627132914e8adf3d70ff43", size = 9349409, upload-time = "2026-09-11T19:03:34.195Z" },
    { url = "https://files.pythonhosted.org/packages/49/a8/06baf901c02246c8a222b655cc4540ef9c15e1549a04e07927f9cde716c3/matplotlib-3.11.2-cp312-cp312-win_arm64.whl", hash = "sha256:643ff850d8e0f5b8319337f87ed3cb59506afb3df3cc48de777d85871233be7b", size = 9028084, upload-time = "2026-09-11T19:03:37.032Z" },
    { url = "https://files.pythonhosted.org/packages/bf/ce/fc58855a3d17f6cb8a87b6f9ccd100f65432a3a7ffed57309cbf14c78987/matplotlib-3.11.2-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:7d43ff8cebb50840648cb6429b2228621dbd709010f3117b3740abb20abf21c0", size = 9476987, upload-time = "2026-09-11T19:03:40.17Z" },
    { url = "https://files.pythonhosted.org/packages/a9/29/2a47b700545aca050e0ed73c89ba21e08407e11f5f42a567421b220de6c1/matplotlib-3.11.2-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:2a8285cea8ef4d92aa041d1c33788bcae82248503300f93f1ca2136b9049452f", size = 9306050, upload-time = "2026-09-11T19:03:43.103Z" },
    { url = "https://files.pythonhosted.org/packages/a9/df/e7c10292f348cf55178a5b3c0092a38ea68891a3945f199ae8b7b8ac9dc1/matplotlib-3.11.2-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:1944895967f87c84c9b4bad29a707b31f5b36df4a3a2339ea1f8ea3ce5105539", size = 9861060, upload-time = "2026-09-11T19:03:46.044Z" },
    { url = "https://files.pythonhosted.org/packages/e4/b9/b978de6d43d47f1d4d8e653fac32c16d8d2e5f46bbbb822e26d7cb1adece/matplotlib-3.11.2-cp313-cp313-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:af2661f6ac6bbd1d081996f54fdd9385715c625ace8cec0869055c0cfbf38981", size = 10670885, upload-time = "2026-09-11T19:03:48.942Z" },
    { url = "https://files.pythonhosted.org/packages/a3/80/d72f61bb2631ac15d17fada1f17e0f99fecba69d8376d34f17cf93b7eddd/matplotlib-3.11.2-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:7e5a90f8a707ebb6004a713b1cff091a40cc5df4c7c1cb165e5a505ebc11c292", size = 10811222, upload-time = "2026-09-11T19:03:51.665Z" },
    { url = "https://files.pythonhosted.org/packages/94/2e/6d1d33f242c705b5c6c6fb3f0fc141add51cb1abb62912e59de0835d28c4/matplotlib-3.11.2-cp313-cp313-win_amd64.whl", hash = "sha256:bc067c462a86f0e57bf52fc6e058d90171a5420007dac00c46e90153050c69a7", size = 9349539, upload-time = "2026-09-11T19:03:54.534Z" },
    { url = "https://files.pythonhosted.org/packages/bb/bb/c0aa86a7f4c0e62f1c3c0711e361f6f23f87eb9018732a5e11994bd1b7ec/matplotlib-3.11.2-cp313-cp313-win_arm64.whl", hash = "sha256:3e8576f7c47e02fd4f21f44171302d2d1d58d4471d46da3d71fe8899d19539d9", size = 9028295, upload-time = "2026-09-11T19:03:57.261Z" },
    { url = "https://files.pythonhosted.org/packages/54/b4/4facdb700bc236e4c676495ca3798d8134ab8668cbfe0f6b2e9ebf962a38/matplotlib-3.11.2-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:c9721f81275499da1feeb36a2cf8192ea086283b3bd16b7dc4c9d7aedb7396d6", size = 9478976, upload-time = "2026-09-11T19:04:00.12Z" },
    { url = "https://files.pythonhosted.org/packages/4c/a0/bba05f0a25bfeb0475c2f2a87958b31103aa6b7a5386017afb1a96212825/matplotlib-3.11.2-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:1a3040b209f3968b4e84161df7b174f07a9fad33b0f2d7e48ea3bbd3075e2863", size = 9307932, upload-time = "2026-09-11T19:04:02.976Z" },
    { url = "https://files.pythonhosted.org/packages/d4/42/81d5cba4bb39b41b0998efc880e129f2d7cdb94256ca49678fdcd9c21be5/matplotlib-3.11.2-cp314-cp314-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:bf3fe71fbfb8ec0e310e0bc8537c3405a01f38f25f9394ed2135e6202fed542b", size = 10674370, upload-time = "2026-09-11T19:04:06.912Z" },
    { url = "https://files.pythonhosted.org/packages/29/5e/52f56f93d5b20815ee0ae352f7a38eff25580edb180b4fa7df87cfeba68f/matplotlib-3.11.2-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:8c8255de28f986d935a64c9ca71c0ec2d2f41d355691f5ea684725dc91413f71", size = 10954597, upload-time = "2026-09-11T19:04:09.948Z" },
    { url = "https://files.pythonhosted.org/packages/6e/ae/f8918a1b564db49c53cd603eb3c8748c5767e4ce0fb2cf1d7c38653e4c5d/matplotlib-3.11.2-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:a8756cc73d9af9a7fe0deb54ea2e75ef73b01d9e575877e72acad5458e660943", size = 10812583, upload-time = "2026-09-11T19:04:12.887Z" },
    { url = "https://files.pythonhosted.org/packages/ea/61/4315ef0d63937fe56f451887b4a0be3b8e8b22cf1d92a8d157caac54570d/matplotlib-3.11.2-cp314-cp314-win_amd64.whl", hash = "sha256:ecea603dd2fbf8242fd31a305a8b12a4ece2de28096870c65fdd0d1e35b8d9a6", size = 9505972, upload-time = "2026-09-11T19:04:15.788Z" },
    { url = "https://files.pythonhosted.org/packages/d5/00/02398b0a1a62ef73d9af0a957fe1773363eec9a6ca7e433c72ae2790fbce/matplotlib-3.11.2-cp314-cp314-win_arm64.whl", hash = "sha256:01dc8eaaab5a9fce9ff615eca82345728f289e4715b186ee10c6d85272fc26bb", size = 9184534, upload-time = "2026-09-11T19:04:18.691Z" },
    { url = "https://files.pythonhosted.org/packages/ec/c5/1e6ca10baa7e04f113c37856aadb4adc3dbb1c55fc7da6dc830bba1292d7/matplotlib-3.11.2-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:79a258f58253dfa025af80a9e9bb228d75fced007f0e93ae7423fefbde81a74d", size = 9526415, upload-time = "2026-09-11T19:04:21.39Z" },
    { url = "https://files.pythonhosted.org/packages/e0/93/7561727af07ccc84747953c6a33eee3981cc436d04f465032e707ca0e429/matplotlib-3.11.2-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:c0b83f044ce10a98027b105b3931548719a6e8c7ef986b4362651e0b5367c8dc", size = 9361064, upload-time = "2026-09-11T19:04:24.107Z" },
    { url = "https://files.pythonhosted.org/packages/c1/40/ce270ef2a6794d94a409fe28b8dabedffc07c07f9e5dbb89e0f605bd157d/matplotlib-3.11.2-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e43b188f0a5b75447bcc197728258166aa64365770ed1caa36595a5e1ca4bbba", size = 10684626, upload-time = "2026-09-11T19:04:27.201Z" },
    { url = "https://files.pythonhosted.org/packages/45/46/396e0307dbf1c1f2d0a3654caa6dbc780dd5379f5f11257369cf8d21d9fe/matplotlib-3.11.2-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:d3304eb5a59442a8867f6920d484591c0fa09ffc29e9260be2feec3351e25869", size = 10960602, upload-time = "2026-09-11T19:04:30.254Z" },
    { url = "https://files.pythonhosted.org/packages/1c/97/4defb84695477340aa88b27c9482cc1ca4de11f36f66b6c8c0ddd685def1/matplotlib-3.11.2-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:02329432ae5c6af87cf208ee575b701d698bdf0b1a3bb28cc6d53c36e967e575", size = 10822603, upload-time = "2026-09-11T19:04:32.964Z" },
    { url = "https://files.pythonhosted.org/packages/7d/e7/eab54551c1ec6b72dcd678a078b6c6da8d4c85ec1ff0016e81fe52866304/matplotlib-3.11.2-cp314-cp314t-win_amd64.whl", hash = "sha256:f2ac30cf5eb5dff1b584627ae0b0e1186551a4f69ae3c75073911da497a29170", size = 9551206, upload-time = "2026-09-11T19:04:35.811Z" },
    { url = "https://files.pythonhosted.org/packages/4e/0e/04698032cb4d8fb1e30d8ffec5ded20f6f582b03c8c58b2385c95245f158/matplotlib-3.11.2-cp314-cp314t-win_arm64.whl", hash = "sha256:cf41ecd1b0c0b6f7177ed965a54c2afbe888715c7cf6054dc12d53bc1494002c", size = 9234977, upload-time = "2026-09-11T19:04:38.972Z" },
    { url = "https://files.pythonhosted.org/packages/44/a9/ca827c184b87364378964e36e7c0ae23651d146fdbc4000635205490cf82/matplotlib-3.11.2-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:894a9cbbecbe30ae6787d464df2e8fc7a8d475cfc68f87c3029f7c11152899b3", size = 9478997, upload-time = "2026-09-11T19:04:41.914Z" },
    { url = "https://files.pythonhosted.org/packages/48/60/01aaafc9c3159f3fae9a65bbcddaa4a6d4d72b0aeffdd636d7f6d00a5c8d/matplotlib-3.11.2-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:bbf1062991d826ed27e2144f3afa4461afbb8ff56e8f703043e191a8163b1ee9", size = 9307947, upload-time = "2026-09-11T19:04:44.834Z" },
    { url = "https://files.pythonhosted.org/packages/1e/a0/6aa72c7cd7cf4dfac652744d7a3310007cec3ce8e5ab9be607bec7096471/matplotlib-3.11.2-cp315-cp315-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:399fef672f7046ef7d6a57572b2a6f9845f3f5afcff04e7b2df7a363a9f42190", size = 10674370, upload-time = "2026-09-11T19:04:47.745Z" },
    { url = "https://files.pythonhosted.org/packages/a1/97/d7e90225ac145046787a2ee0fa4cdc7e4d5cb6772ea232130b10f8a4095a/matplotlib-3.11.2-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:cc82dde2a0d3e3ad472edce04897ad7146b8d8bfd1df8a32992eebb81af18fdc", size = 10954581, upload-time = "2026-09-11T19:04:50.712Z" },
    { url = "https://files.pythonhosted.org/packages/58/18/89cf056a9d2cae01f4b8baf01c7e809d613244fcdfa2a2acf28c1e0d79fa/matplotlib-3.11.2-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:930efb28f59fda124e39265d177bab302625297bb147d2910de725a2fc2aef54", size = 10812605, upload-time = "2026-09-11T19:04:53.552Z" },
    { url = "https://files.pythonhosted.org/packages/9d/4d/c61b9f4c34af802d4d84e58803e009013d626b5f468bafe1416131863b5b/matplotlib-3.11.2-cp315-cp315-win_amd64.whl", hash = "sha256:3da3bc0cbf7245e7db72cc6d29d12c5abef72cb73059c73b945f14e3545f3eb2", size = 9506068, upload-time = "2026-09-11T19:04:56.519Z" },
    { url = "https://files.pythonhosted.org/packages/03/7b/047f2fa8708d47430d8e7fa45e9fffb0aee5d4e300f978e087be2ee11fbc/matplotlib-3.11.2-cp315-cp315-win_arm64.whl", hash = "sha256:f25446b2981717dca9786bac841cb3fd7efb568e3e3c755dd980481c5cb9228d", size = 9184576, upload-time = "2026-09-11T19:04:59.318Z" },
    { url = "https://files.pythonhosted.org/packages/03/6e/ad9c5989950785a98642667df265a47c6637e924cb69b5dcf68c3299ae7c/matplotlib-3.11.2-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:fea03cf56568cc1cba08b470be6a0559e71c3a5b688d54b7179bb35ba23d0821", size = 9525988, upload-time = "2026-09-11T19:05:02.304Z" },
    { url = "https://files.pythonhosted.org/packages/a6/c3/25c61701fb655dd412428b15eee2591ce554cdd593e39a045a153373f428/matplotlib-3.11.2-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:254d4ddb2fa8df3b4c689c0c306063aee10521df82cfb438185e499c75fe37c1", size = 9360774, upload-time = "2026-09-11T19:05:05.092Z" },
    { url = "https://files.pythonhosted.org/packages/58/5a/4552878fce8f9d249a5e264c16f5c267c27eac08fb039fa3e207a06feff5/matplotlib-3.11.2-cp315-cp315t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e60cf3047a51edecdc4535a9196bbd6a732936b8e9f8184aabf4d16165884aaf", size = 10685892, upload-time = "2026-09-11T19:05:07.686Z" },
    { url = "https://files.pythonhosted.org/packages/af/dd/b3b19ec0124fc4aafd8a4b3bae859c562a7ff0fd8ae3b2099947f78bde19/matplotlib-3.11.2-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:eb3712dc9b464793de0a4e42a7313d50293c751f94bddaf7332a1bc71bccdda9", size = 10964946, upload-time = "2026-09-11T19:05:10.943Z" },
    { url = "https://files.pythonhosted.org/packages/7b/30/687ccce22f66a57fed85942450e88062773bcbf1a42914e70c7148ec71dc/matplotlib-3.11.2-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:75b6d88402770e181b5d06a67dda4129c31da7d05004d63a21c310ec78d1b83c", size = 10824960, upload-time = "2026-09-11T19:05:13.9Z" },
    { url = "https://files.pythonhosted.org/packages/d3/34/117fe35a8d05054b4b34d2d29287099927c24c3841d36e06d9fa2f20c1cf/matplotlib-3.11.2-cp315-cp315t-win_amd64.whl", hash = "sha256:a6939df7567114b6bac7f4c5e06c84a67f197c1b2f2e4b234d4eecb3bfec9482", size = 9551204, upload-time = "2026-09-11T19:05:16.48Z" },
    { url = "https://files.pythonhosted.org/packages/63/5a/9f440e7bec8b80d0af2a65d1165b2f4e718982dad785531f62255d9ff19b/matplotlib-3.11.2-cp315-cp315t-win_arm64.whl", hash = "sha256:d480038c83691532ed52ff3147db51fa902fc78cb2d8349993a1cdb684435bff", size = 9233946, upload-time = "2026-09-11T19:05:19.063Z" },
]

[[package]]
name = "matplotlib-inline"
version = "0.2.2"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/bd/c0/9f7c9a46090390368a4d7bcb76bb87a4a36c421e4c0792cdb53486ffac7a/matplotlib_inline-0.2.2.tar.gz", hash = "sha256:72f3fe8fce36b70d4a5b612f899090cd0401deddc4ea90e1572b9f4bfb058c79", size = 8150, upload-time = "2026-05-08T17:33:33.49Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/41/09/5b161152e2d90f7b87f781c2e1267494aef9c32498df793f73ad0a0a494a/matplotlib_inline-0.2.2-py3-none-any.whl", hash = "sha256:3c821cf1c209f59fb2d2d64abbf5b23b67bcb2210d663f9918dd851c6da1fcf6", size = 9534, upload-time = "2026-05-08T17:33:32.055Z" },
]

[[package]]
name = "mypy"
version = "1.19.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "librt", marker = "platform_python_implementation != 'PyPy'" },
    { name = "mypy-extensions" },
    { name = "pathspec" },
    { name = "typing-extensions" },
]
sdist = { url = "https://files.pythonhosted.org/packages/f5/db/4efed9504bc01309ab9c2da7e352cc223569f05478012b5d9ece38fd44d2/mypy-1.19.1.tar.gz", hash = "sha256:19d88bb05303fe63f71dd2c6270daca27cb9401c4ca8255fe50d1d920e0eb9ba", size = 3582404, upload-time = "2025-12-15T05:03:48.42Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/06/8a/19bfae96f6615aa8a0604915512e0289b1fad33d5909bf7244f02935d33a/mypy-1.19.1-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:a8174a03289288c1f6c46d55cef02379b478bfbc8e358e02047487cad44c6ca1", size = 13206053, upload-time = "2025-12-15T05:03:46.622Z" },
    { url = "https://files.pythonhosted.org/packages/a5/34/3e63879ab041602154ba2a9f99817bb0c85c4df19a23a1443c8986e4d565/mypy-1.19.1-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:ffcebe56eb09ff0c0885e750036a095e23793ba6c2e894e7e63f6d89ad51f22e", size = 12219134, upload-time = "2025-12-15T05:03:24.367Z" },
    { url = "https://files.pythonhosted.org/packages/89/cc/2db6f0e95366b630364e09845672dbee0cbf0bbe753a204b29a944967cd9/mypy-1.19.1-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:b64d987153888790bcdb03a6473d321820597ab8dd9243b27a92153c4fa50fd2", size = 12731616, upload-time = "2025-12-15T05:02:44.725Z" },
    { url = "https://files.pythonhosted.org/packages/00/be/dd56c1fd4807bc1eba1cf18b2a850d0de7bacb55e158755eb79f77c41f8e/mypy-1.19.1-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:c35d298c2c4bba75feb2195655dfea8124d855dfd7343bf8b8c055421eaf0cf8", size = 13620847, upload-time = "2025-12-15T05:03:39.633Z" },
    { url = "https://files.pythonhosted.org/packages/6d/42/332951aae42b79329f743bf1da088cd75d8d4d9acc18fbcbd84f26c1af4e/mypy-1.19.1-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:34c81968774648ab5ac09c29a375fdede03ba253f8f8287847bd480782f73a6a", size = 13834976, upload-time = "2025-12-15T05:03:08.786Z" },
    { url = "https://files.pythonhosted.org/packages/6f/63/e7493e5f90e1e085c562bb06e2eb32cae27c5057b9653348d38b47daaecc/mypy-1.19.1-cp312-cp312-win_amd64.whl", hash = "sha256:b10e7c2cd7870ba4ad9b2d8a6102eb5ffc1f16ca35e3de6bfa390c1113029d13", size = 10118104, upload-time = "2025-12-15T05:03:10.834Z" },
    { url = "https://files.pythonhosted.org/packages/de/9f/a6abae693f7a0c697dbb435aac52e958dc8da44e92e08ba88d2e42326176/mypy-1.19.1-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:e3157c7594ff2ef1634ee058aafc56a82db665c9438fd41b390f3bde1ab12250", size = 13201927, upload-time = "2025-12-15T05:02:29.138Z" },
    { url = "https://files.pythonhosted.org/packages/9a/a4/45c35ccf6e1c65afc23a069f50e2c66f46bd3798cbe0d680c12d12935caa/mypy-1.19.1-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:bdb12f69bcc02700c2b47e070238f42cb87f18c0bc1fc4cdb4fb2bc5fd7a3b8b", size = 12206730, upload-time = "2025-12-15T05:03:01.325Z" },
    { url = "https://files.pythonhosted.org/packages/05/bb/cdcf89678e26b187650512620eec8368fded4cfd99cfcb431e4cdfd19dec/mypy-1.19.1-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:f859fb09d9583a985be9a493d5cfc5515b56b08f7447759a0c5deaf68d80506e", size = 12724581, upload-time = "2025-12-15T05:03:20.087Z" },
    { url = "https://files.pythonhosted.org/packages/d1/32/dd260d52babf67bad8e6770f8e1102021877ce0edea106e72df5626bb0ec/mypy-1.19.1-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:c9a6538e0415310aad77cb94004ca6482330fece18036b5f360b62c45814c4ef", size = 13616252, upload-time = "2025-12-15T05:02:49.036Z" },
    { url = "https://files.pythonhosted.org/packages/71/d0/5e60a9d2e3bd48432ae2b454b7ef2b62a960ab51292b1eda2a95edd78198/mypy-1.19.1-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:da4869fc5e7f62a88f3fe0b5c919d1d9f7ea3cef92d3689de2823fd27e40aa75", size = 13840848, upload-time = "2025-12-15T05:02:55.95Z" },
    { url = "https://files.pythonhosted.org/packages/98/76/d32051fa65ecf6cc8c6610956473abdc9b4c43301107476ac03559507843/mypy-1.19.1-cp313-cp313-win_amd64.whl", hash = "sha256:016f2246209095e8eda7538944daa1d60e1e8134d98983b9fc1e92c1fc0cb8dd", size = 10135510, upload-time = "2025-12-15T05:02:58.438Z" },
    { url = "https://files.pythonhosted.org/packages/de/eb/b83e75f4c820c4247a58580ef86fcd35165028f191e7e1ba57128c52782d/mypy-1.19.1-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:06e6170bd5836770e8104c8fdd58e5e725cfeb309f0a6c681a811f557e97eac1", size = 13199744, upload-time = "2025-12-15T05:03:30.823Z" },
    { url = "https://files.pythonhosted.org/packages/94/28/52785ab7bfa165f87fcbb61547a93f98bb20e7f82f90f165a1f69bce7b3d/mypy-1.19.1-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:804bd67b8054a85447c8954215a906d6eff9cabeabe493fb6334b24f4bfff718", size = 12215815, upload-time = "2025-12-15T05:02:42.323Z" },
    { url = "https://files.pythonhosted.org/packages/0a/c6/bdd60774a0dbfb05122e3e925f2e9e846c009e479dcec4821dad881f5b52/mypy-1.19.1-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:21761006a7f497cb0d4de3d8ef4ca70532256688b0523eee02baf9eec895e27b", size = 12740047, upload-time = "2025-12-15T05:03:33.168Z" },
    { url = "https://files.pythonhosted.org/packages/32/2a/66ba933fe6c76bd40d1fe916a83f04fed253152f451a877520b3c4a5e41e/mypy-1.19.1-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:28902ee51f12e0f19e1e16fbe2f8f06b6637f482c459dd393efddd0ec7f82045", size = 13601998, upload-time = "2025-12-15T05:03:13.056Z" },
    { url = "https://files.pythonhosted.org/packages/e3/da/5055c63e377c5c2418760411fd6a63ee2b96cf95397259038756c042574f/mypy-1.19.1-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:481daf36a4c443332e2ae9c137dfee878fcea781a2e3f895d54bd3002a900957", size = 13807476, upload-time = "2025-12-15T05:03:17.977Z" },
    { url = "https://files.pythonhosted.org/packages/cd/09/4ebd873390a063176f06b0dbf1f7783dd87bd120eae7727fa4ae4179b685/mypy-1.19.1-cp314-cp314-win_amd64.whl", hash = "sha256:8bb5c6f6d043655e055be9b542aa5f3bdd30e4f3589163e85f93f3640060509f", size = 10281872, upload-time = "2025-12-15T05:03:05.549Z" },
    { url = "https://files.pythonhosted.org/packages/8d/f4/4ce9a05ce5ded1de3ec1c1d96cf9f9504a04e54ce0ed55cfa38619a32b8d/mypy-1.19.1-py3-none-any.whl", hash = "sha256:f1235f5ea01b7db5468d53ece6aaddf1ad0b88d9e7462b86ef96fe04995d7247", size = 2471239, upload-time = "2025-12-15T05:03:07.248Z" },
]

[[package]]
name = "mypy-extensions"
version = "1.1.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/a2/6e/371856a3fb9d31ca8dac321cda606860fa4548858c0cc45d9d1d4ca2628b/mypy_extensions-1.1.0.tar.gz", hash = "sha256:52e68efc3284861e772bbcd66823fde5ae21fd2fdb51c62a211403730b916558", size = 6343, upload-time = "2025-04-22T14:54:24.164Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/79/7b/2c79738432f5c924bef5071f933bcc9efd0473bac3b4aa584a6f7c1c8df8/mypy_extensions-1.1.0-py3-none-any.whl", hash = "sha256:1be4cccdb0f2482337c4743e60421de3a356cd97508abadd57d47403e94f5505", size = 4963, upload-time = "2025-04-22T14:54:22.983Z" },
]

[[package]]
name = "nbclient"
version = "0.11.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "jupyter-client" },
    { name = "jupyter-core" },
    { name = "nbformat" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/28/a5/b3bae4b590c0cbcada2c63a34f7580024e834a8ba213e949a2f906705787/nbclient-0.11.0.tar.gz", hash = "sha256:04a134a5b087f2c5887f228aca155db50169b8cd9334dee6942c8e927e56081a", size = 62535, upload-time = "2026-06-05T07:52:41.746Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/36/c9/94d73e5a01c5b926c3fa2496e97d7a8dc28ed5a77c0b2ed712f1a62e6694/nbclient-0.11.0-py3-none-any.whl", hash = "sha256:ef7fa0d59d6e1d41103933d8a445a18d5de860ca6b613b87b8574accdb3c2895", size = 25288, upload-time = "2026-06-05T07:52:40.115Z" },
]

[[package]]
name = "nbformat"
version = "5.11.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "fastjsonschema" },
    { name = "jsonschema" },
    { name = "jupyter-core" },
    { name = "traitlets" },
]
sdist = { url = "https://files.pythonhosted.org/packages/31/72/b3446efab8756e7df4b8ec587f8e611cb5a7249e4323db480802f1d3be04/nbformat-5.11.1.tar.gz", hash = "sha256:32d4521c68c6e7d5b29c76defaeed9f42ea733142b9b19f88277ce10390b9c4d", size = 147775, upload-time = "2026-08-17T08:10:51.942Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/1a/69/ee613f74085ca7103f79cd08d579c4f3177d1d26e5d3d9528d2d6536a707/nbformat-5.11.1-py3-none-any.whl", hash = "sha256:cc6698fa75f4fab8755ead786317815f13a6fee3b53311c0abb1a8b51d52f7ec", size = 79849, upload-time = "2026-08-17T08:10:50.18Z" },
]

[[package]]
name = "nest-asyncio2"
version = "1.7.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/5e/a6/a2775b388a14b5ea0c894bbe513c0d3e04e65e8ae583e60f5357722b8e03/nest_asyncio2-1.7.3.tar.gz", hash = "sha256:2e9a84d5d1efe6d020c72988d21aec569bac42d98af2ff6b9de24640c5d22a34", size = 15642, upload-time = "2026-09-22T17:15:06.709Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/29/dd/a8bebc78975a7466932077a0973cbab4361a32368b1d28d40683ec19333c/nest_asyncio2-1.7.3-py3-none-any.whl", hash = "sha256:2bc87bdca654e719425145f5e84eaeb0080b013fdd47d65729a7d66243f4987c", size = 8364, upload-time = "2026-09-22T17:15:05.492Z" },
]

[[package]]
name = "numpy"
version = "2.5.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/13/01/11703282db468b85f6f7b8c7f22d058de5970d5c7e60a3a8aaa313c3de36/numpy-2.5.3.tar.gz", hash = "sha256:df2d5874ff183595a4ba404edd04f6bd9b5505c1d7708573f6a6c17489a67563", size = 20791231, upload-time = "2026-09-06T16:27:47.073Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d6/50/8fdbb16af64895706a45f06a4068e29db732ec180f3c1375f14123359138/numpy-2.5.3-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:cb189f09db39283b26bfd061ec16189e14f71c6755207f72a0f7540867afe5b9", size = 16994982, upload-time = "2026-09-06T16:24:29.244Z" },
    { url = "https://files.pythonhosted.org/packages/60/39/789131c1188c078dcb3a1692e72e1e050c68b88ffe72c9ccaac9bcd7a9cd/numpy-2.5.3-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:f59a878c33d6b88122d80d239bb3b845d58708750b0cb06a09aebb9b18ec696c", size = 12009327, upload-time = "2026-09-06T16:24:32.491Z" },
    { url = "https://files.pythonhosted.org/packages/9c/59/a312e95696e5f601914dd8b6dd844692ba61670807417e24b68e337b5c70/numpy-2.5.3-cp312-cp312-macosx_14_0_arm64.whl", hash = "sha256:a72f874bc9e10e4b8f80426fb49716d5141f64442a0c8418065093ec8017fbb0", size = 5445405, upload-time = "2026-09-06T16:24:35.071Z" },
    { url = "https://files.pythonhosted.org/packages/30/d0/5623a1707ed4fe16e3909fe3cf5ee3da004ae677ad23d83bbf3adf1a6faf/numpy-2.5.3-cp312-cp312-macosx_14_0_x86_64.whl", hash = "sha256:fc36dc566135b5eceec4cf89758fcb719266a019ef07dae1754ae7c9f617ef3e", size = 6783213, upload-time = "2026-09-06T16:24:37.253Z" },
    { url = "https://files.pythonhosted.org/packages/f1/32/84146fc020ad3c25f805f70ab60da46fe3c540a21369754a7e4369754b6f/numpy-2.5.3-cp312-cp312-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:76c2c1e6bfa5c84adc6434dfbf013aa92096a7985221762c8f11fedfd20fff58", size = 15687872, upload-time = "2026-09-06T16:24:39.751Z" },
    { url = "https://files.pythonhosted.org/packages/65/af/aa78d1a88805456e212b65461354cd943197fb9acecc4c90fd12295123a3/numpy-2.5.3-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:b7e18c623bb5c95acb3b3328861272816ba199fb531921c5d6d0b675f1fde9e3", size = 16717410, upload-time = "2026-09-06T16:24:42.745Z" },
    { url = "https://files.pythonhosted.org/packages/3b/24/faa79d865e69a97ba17473b23a1b74094b2259c03e820c70297293b9ea49/numpy-2.5.3-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:4f8929ee6c96bfbd7b4ed2032e0c03af86fe1826740ab61ddabf9072d06e57ff", size = 17040975, upload-time = "2026-09-06T16:24:45.961Z" },
    { url = "https://files.pythonhosted.org/packages/62/4a/8877e629445a7176297dffcaf9c485faa96a95d81728a62521ad55bd4c0f/numpy-2.5.3-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:b5d93cf48f687479941d12b69c873ad2cc76bbd487f0091c2200636497f34034", size = 18476479, upload-time = "2026-09-06T16:24:49.35Z" },
    { url = "https://files.pythonhosted.org/packages/c8/db/35e1c2d38b04cbd5b731f9d71495e055e813197669d22b612f11748d2ff9/numpy-2.5.3-cp312-cp312-win32.whl", hash = "sha256:bf63afbe037eb5d2fe87fbcc7778e61da53ebaf21d938a4515aa73b62532a5d4", size = 6133378, upload-time = "2026-09-06T16:24:51.915Z" },
    { url = "https://files.pythonhosted.org/packages/3c/a1/accf6d4f0c80c5d9ba9735d6b1550e444180599f34dec69ca01360f717ad/numpy-2.5.3-cp312-cp312-win_amd64.whl", hash = "sha256:0a59a421a32580a009e8a1751345bf829631b990dc1794b80514ab722b435def", size = 12567828, upload-time = "2026-09-06T16:24:54.255Z" },
    { url = "https://files.pythonhosted.org/packages/22/43/1764aff32e4652526ae2f71fa8b3efd8d25c8a3d6926914454e47138ed1e/numpy-2.5.3-cp312-cp312-win_arm64.whl", hash = "sha256:ccb32e0525d29e8b0572eb84c9a57af0e7a4e615726927506f55063c62414034", size = 10485432, upload-time = "2026-09-06T16:24:57.278Z" },
    { url = "https://files.pythonhosted.org/packages/79/e5/8fb89cd46d14e35699d13bf943a5f5f441ecee8667120a1f6105ab89e349/numpy-2.5.3-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:66a78fe4556c60aceda5916f9eacd638b18e9e681016ec302dcb4682d6d4d034", size = 16991061, upload-time = "2026-09-06T16:25:00.411Z" },
    { url = "https://files.pythonhosted.org/packages/2f/06/9dc9e48b5e5e941c8b10350c5ff2d721da42a20517d911d15544246775ff/numpy-2.5.3-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:92f30e89b8ee0ecf363033576c422b2f58fed6a80bed0aa48dff6d14c654663e", size = 12003676, upload-time = "2026-09-06T16:25:03.475Z" },
    { url = "https://files.pythonhosted.org/packages/ab/2a/98282aa5b8f58b1157d440bb6282eed47e3632a5de53a714fbab17e659fe/numpy-2.5.3-cp313-cp313-macosx_14_0_arm64.whl", hash = "sha256:f9a2353b37a1a9e78fd82b27ad7e2a32a2d036604d18f02b05e3136c62ca3b09", size = 5439695, upload-time = "2026-09-06T16:25:05.978Z" },
    { url = "https://files.pythonhosted.org/packages/a1/f9/b6533d777be9d6ffd29dc1be0867e563e6e8cc9a220ff1b716adc317f060/numpy-2.5.3-cp313-cp313-macosx_14_0_x86_64.whl", hash = "sha256:ccbc4665079665c3cf3bab4db9f6b095370cd6437d66be549b6c2a1fd19e1958", size = 6779395, upload-time = "2026-09-06T16:25:08.599Z" },
    { url = "https://files.pythonhosted.org/packages/73/85/735720d04ec197c5dcfacdfc9922667c7f1f5f496a279b7ba4d7c74c4cc7/numpy-2.5.3-cp313-cp313-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:c76d5dde9f445058f83d0c02af00557a4db91de9a9a57c0df87d1535001d654b", size = 15681750, upload-time = "2026-09-06T16:25:11.173Z" },
    { url = "https://files.pythonhosted.org/packages/3a/1b/3b16a9bc514a440a7a0883684111dcb1ef1aee960af2ca95da8fc775f124/numpy-2.5.3-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:a5fa86b80fd24bcd1aff83ad23be44ea323de3f787be8f8b15d4a65621e25321", size = 16708577, upload-time = "2026-09-06T16:25:14.171Z" },
    { url = "https://files.pythonhosted.org/packages/69/c4/386f397831b07328b639c96c5b62719346cf4baf07c68d927239752b1534/numpy-2.5.3-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:bd4cb9ad3c7889b9b3fe0a9a9fb5d2ed26f9879bff2608d9f01aed147a20d231", size = 17042047, upload-time = "2026-09-06T16:25:17.582Z" },
    { url = "https://files.pythonhosted.org/packages/5f/3e/a700ecbf36e85ae8328fd3b0e12eeddc22ed6358a64cb2bd913e0d195d65/numpy-2.5.3-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:1302b90c0e52281681b2975adfe8a860cb7b12216a27b4b0b4207c44bf7bccf0", size = 18465724, upload-time = "2026-09-06T16:25:20.949Z" },
    { url = "https://files.pythonhosted.org/packages/41/ee/38e785e88a4045f6ad1d1f2808dcdfafdca48c760260c0587bf171e29fc9/numpy-2.5.3-cp313-cp313-win32.whl", hash = "sha256:1c80eabb4035ecf4ca9cd49cde8a9fdd69a729e63e6474887d1523ade7aa277f", size = 6129003, upload-time = "2026-09-06T16:25:23.664Z" },
    { url = "https://files.pythonhosted.org/packages/f3/ec/100f2b1794ede74a9b3d7ec6b9736927f56713414c1dfe19ab6c383494bf/numpy-2.5.3-cp313-cp313-win_amd64.whl", hash = "sha256:71cad2b2a7451ab79d8f5e71b453485b6775963d5cf794179144a7463fe6e8ec", size = 12560965, upload-time = "2026-09-06T16:25:26.602Z" },
    { url = "https://files.pythonhosted.org/packages/80/b1/7dc825ca94c12acebbce4c37caa5e198695eb31424bc579679f32b1bb49d/numpy-2.5.3-cp313-cp313-win_arm64.whl", hash = "sha256:8e4dd766076855b5ff7ea52fa5f07ce26286726e0f8bff446b7739d02e6ea204", size = 10482343, upload-time = "2026-09-06T16:25:29.772Z" },
    { url = "https://files.pythonhosted.org/packages/70/78/cf416f15dc29375a229d9dfebf8db6e313f291580b39fa1a568b6052bb07/numpy-2.5.3-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:350ba9783ce969cf9f7ce6e6a9a58e1a6e2a19ca025b7ee448c4db727706212a", size = 16998686, upload-time = "2026-09-06T16:25:33.171Z" },
    { url = "https://files.pythonhosted.org/packages/9e/59/abcc2d8def4fd60eec7d87f92d27c13448ffd9ab14339bcc63a0d7a2fdea/numpy-2.5.3-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:012e66aca395d795496446e52aeeb5866312a5d4d3f27da270e5a0b43f70dc5c", size = 12013862, upload-time = "2026-09-06T16:25:36.748Z" },
    { url = "https://files.pythonhosted.org/packages/94/75/4640d2d6e4b64a049e48425a82728a41ef4adb61332d2cba68055774878b/numpy-2.5.3-cp314-cp314-macosx_14_0_arm64.whl", hash = "sha256:adc1ada2662f8a5f960b8a10d9986897e7499ef07e06d4cfe7197f8cce923c07", size = 5449793, upload-time = "2026-09-06T16:25:39.476Z" },
    { url = "https://files.pythonhosted.org/packages/96/cd/625b57ae33d4ca560f32cc0b47b4a5922146d9beb998ddf773900d440a73/numpy-2.5.3-cp314-cp314-macosx_14_0_x86_64.whl", hash = "sha256:54a115e5a73b8fc44f0cebef486365a1894b5c9760685d4558b72b7c3eb846e0", size = 6785176, upload-time = "2026-09-06T16:25:42.069Z" },
    { url = "https://files.pythonhosted.org/packages/9c/72/12918652e7912ef9751e8694c88820fcd1908e0618cb23f5f3caa6004b7b/numpy-2.5.3-cp314-cp314-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:be5a8381859b6da607c84f4f7d6847725f1cf1853ef8a2c9e115b7d58bef47dc", size = 15703377, upload-time = "2026-09-06T16:25:45.135Z" },
    { url = "https://files.pythonhosted.org/packages/45/8f/9beacf79ca7c650688ad0baa80931adb988fe6e6e5d5903c23cc3dbd70eb/numpy-2.5.3-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:b0521d0f4aebb6e06189451025fa17a913287b13c03d5fe05c017333b654ea5b", size = 16711928, upload-time = "2026-09-06T16:25:48.461Z" },
    { url = "https://files.pythonhosted.org/packages/09/8d/41d0a56e1ac4c87495c897a211b1368691b7237aadabec8b3b8f3a74d48f/numpy-2.5.3-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:9deb49575e5b0b94ed72c8a64ec4d033381adc27e9060ae842971f697ba96104", size = 17059507, upload-time = "2026-09-06T16:25:51.873Z" },
    { url = "https://files.pythonhosted.org/packages/08/1e/0dfbc5cc251d54e2af790f254d24ec38637fa97ec7d5d11de7ffed787098/numpy-2.5.3-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:b00eefbcf0f292945c4b4dec2ae845389ef5bcdcd596e6e4328051db5b5ba694", size = 18471002, upload-time = "2026-09-06T16:25:55.233Z" },
    { url = "https://files.pythonhosted.org/packages/b5/2c/dfa40f6991f8185c8c30ffd023dfcbb11888e823cfab9557b920f3bb7bed/numpy-2.5.3-cp314-cp314-win32.whl", hash = "sha256:c2381f82999704f818e2c987a865050e285ec3621262c66d40f5a96c8f899f8e", size = 6180485, upload-time = "2026-09-06T16:25:58.157Z" },
    { url = "https://files.pythonhosted.org/packages/a4/73/d2c08231e4fde7e415501fd02c715d96e98599b2d8384445933944152984/numpy-2.5.3-cp314-cp314-win_amd64.whl", hash = "sha256:2c25dfa72943e4336ddb6b0ee4277b47a0c85bede0807530ec68103bf58e2c10", size = 12698179, upload-time = "2026-09-06T16:26:00.789Z" },
    { url = "https://files.pythonhosted.org/packages/5c/e9/dcdcc9b95cf5f49815055573aee1b11cfbf5299f38a180e437ded050810f/numpy-2.5.3-cp314-cp314-win_arm64.whl", hash = "sha256:15aa985ac73a8db02db7663381aa109510449d3819d37206caed27b33a65a8a6", size = 10769383, upload-time = "2026-09-06T16:26:04.011Z" },
    { url = "https://files.pythonhosted.org/packages/49/c4/af8bc08a7ef4e1529a7c0cf24969accce316b783999802089a581ec99272/numpy-2.5.3-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ac7bb1c52d445bd4f8f7f97fefe6abc3a084dc4d63df50d79b17fa2b78e89297", size = 12132668, upload-time = "2026-09-06T16:26:07.138Z" },
    { url = "https://files.pythonhosted.org/packages/c5/ae/0f15eb56d4ec5e13c1f7ff04ff407f997d1acbadb45d3e1f2e2645a8f43c/numpy-2.5.3-cp314-cp314t-macosx_14_0_arm64.whl", hash = "sha256:e6ab667ba76450084eb64013762c438ea76d9d29cc676dcd6c2e9892ba37f841", size = 5568580, upload-time = "2026-09-06T16:26:09.828Z" },
    { url = "https://files.pythonhosted.org/packages/23/fb/c72a8f25d4b6e96c354e7ab45ace3b27dc11e5d6a13b6c7d0cd6b08bf112/numpy-2.5.3-cp314-cp314t-macosx_14_0_x86_64.whl", hash = "sha256:f7fabeb6cea87d65f3b926de33d03fb016cfdc29314c90974383b5582ae72891", size = 6882634, upload-time = "2026-09-06T16:26:12.524Z" },
    { url = "https://files.pythonhosted.org/packages/07/a9/968c90ed2ab15060c338e8137f1215b5a60756ae07328e0a60d1c6734df4/numpy-2.5.3-cp314-cp314t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1fb6f8fb9ff0b3a69f52c66ce397b0246583e9f28616231b0e32ca49259a5fa6", size = 15748923, upload-time = "2026-09-06T16:26:15.092Z" },
    { url = "https://files.pythonhosted.org/packages/59/08/9df04103947b95e3b6b1f2ed1a70521f325647a31b82da6a2aae3a485508/numpy-2.5.3-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:93e1f5447e2b1e479d7bd74701e84746b86450cff1fc368b132d195e2b8f8211", size = 16746748, upload-time = "2026-09-06T16:26:18.43Z" },
    { url = "https://files.pythonhosted.org/packages/41/a0/14c8d5fe5b53a334aabb653deb391c0fef49558f491880ea300ed6785224/numpy-2.5.3-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:c00abe94c1a69d75d827dcf1c025b25c8a45d230b3bcd77a9020883a1b047653", size = 17111561, upload-time = "2026-09-06T16:26:22.113Z" },
    { url = "https://files.pythonhosted.org/packages/c4/a6/d7e96e42f01522e154c32489640f16dfc4f6181d165d05fc3bec8c2c4999/numpy-2.5.3-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:536f963710a4e63934d80ac0dc4f478804a83e9a84b6828018f25d09953ada33", size = 18513945, upload-time = "2026-09-06T16:26:25.401Z" },
    { url = "https://files.pythonhosted.org/packages/25/39/3453afb7119d0449ef11c886874120ff180e2c337760e0e2d88f70f1a945/numpy-2.5.3-cp314-cp314t-win32.whl", hash = "sha256:4c8a6d2ebce6305fd82fbefca827775437147052a976ee7c94b36a0c1b52ac6c", size = 6335421, upload-time = "2026-09-06T16:26:28.175Z" },
    { url = "https://files.pythonhosted.org/packages/99/01/22815d2b19a1a746b1d45205cffebb3fe511a18acb75fba6c88491fc9894/numpy-2.5.3-cp314-cp314t-win_amd64.whl", hash = "sha256:9a37475425b431b4d060f23b4f52cd2f3aef6bc7c654bd760adf0040eec9d435", size = 12896420, upload-time = "2026-09-06T16:26:31.265Z" },
    { url = "https://files.pythonhosted.org/packages/fa/ee/a7cbba67eeaff038dc29ca8b98a88396c8b0cc9c89d4924f4a27a5c9150b/numpy-2.5.3-cp314-cp314t-win_arm64.whl", hash = "sha256:2d8240cb4c16fd831074aa2b2cf9fc54664d826341d61c372245b96a74a49a9a", size = 10857177, upload-time = "2026-09-06T16:26:34.167Z" },
    { url = "https://files.pythonhosted.org/packages/45/56/78194492883ff5eec90423fe56a3a44b154da047d88a6307f629713c584f/numpy-2.5.3-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:a6391fafaba97500887132cd582abc6e19452b1ac775a47caa7b24490e152058", size = 16996531, upload-time = "2026-09-06T16:26:37.287Z" },
    { url = "https://files.pythonhosted.org/packages/11/39/dd55c0af90bbab564b09ae3b0aa60ec5c02b900fa4f1ba23440525c8b32d/numpy-2.5.3-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:09d5a423c71ad5feb5625844ad58050e35df43871004b52ac9c0ad44a56775be", size = 12012569, upload-time = "2026-09-06T16:26:40.707Z" },
    { url = "https://files.pythonhosted.org/packages/b6/51/04f67d32e4862b281b1cb84ceeaed3421189a84fb6fb51a391cd6d5009f7/numpy-2.5.3-cp315-cp315-macosx_14_0_arm64.whl", hash = "sha256:f9579f383d1bf9df80081e72760e84960a7fd4f88cf0c9e535a8597c9bb646f5", size = 5448498, upload-time = "2026-09-06T16:26:43.435Z" },
    { url = "https://files.pythonhosted.org/packages/a3/c9/25b4dc0dd1344ec26c7319e84fd4e9809d2b5628f4e12decd618036e5178/numpy-2.5.3-cp315-cp315-macosx_14_0_x86_64.whl", hash = "sha256:86bff898a431c0fb71f7610b75726e75a54d47b37edc9d537f48de63bb3c0b90", size = 6783026, upload-time = "2026-09-06T16:26:46.374Z" },
    { url = "https://files.pythonhosted.org/packages/fc/c7/29285be1e5232a6e7ee3268a33c85843f5a8ee93350c6465cddd66ebbf76/numpy-2.5.3-cp315-cp315-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1f3ed25271581281f2fccb1adcedfcde4c07362eec69189b50baf6f90e3ae159", size = 15697322, upload-time = "2026-09-06T16:26:49.415Z" },
    { url = "https://files.pythonhosted.org/packages/55/49/bbad5335fb4996a16881f853ff3e0ba582f01720e55c89b1c06b8fc42a90/numpy-2.5.3-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ffdc76bfcae6b255dff75202c5e7feaf95b40246bc0a17944facc1fecf9f79ab", size = 16708995, upload-time = "2026-09-06T16:26:53.127Z" },
    { url = "https://files.pythonhosted.org/packages/ef/e9/1df35483760b04a65ea44669f89dc64f30e5aca098b48ceb8b1310b0e0fe/numpy-2.5.3-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:116f96cadd935c6122e9228d676fe7ede19e741f5c8bb1c3cddbe0c51ccebea2", size = 17052508, upload-time = "2026-09-06T16:26:56.464Z" },
    { url = "https://files.pythonhosted.org/packages/b8/99/66e54da8265cc8be8a7382bf96edce17aaa2837d6f484432025932a3caa5/numpy-2.5.3-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:09ffa5d903faeaa5c4dd05009cf81c8bab9f2cb37c548b8d39b65b4cfa7c97f7", size = 18468224, upload-time = "2026-09-06T16:26:59.966Z" },
    { url = "https://files.pythonhosted.org/packages/01/bc/b5e90a91c115168d793dfd2ad9c69c438c2fe7a13a437e770bc5b078e732/numpy-2.5.3-cp315-cp315-win32.whl", hash = "sha256:e01c918ac3d48e18a927cf7b14a26a3e29ff2bdf2eacb976da0aecd6a43ed034", size = 6179919, upload-time = "2026-09-06T16:27:03.166Z" },
    { url = "https://files.pythonhosted.org/packages/37/ea/780748fd3985109075514ef8fc64cd25f943e40dde13a6d59141eb268fc8/numpy-2.5.3-cp315-cp315-win_amd64.whl", hash = "sha256:e931e4f499e0dc7ef29d269a8e5b35dd722e5d14be07df6240166ea7c6532fae", size = 12697656, upload-time = "2026-09-06T16:27:06.153Z" },
    { url = "https://files.pythonhosted.org/packages/b3/16/407be69a2a87c8cab64d95975a8977a426a29e138f07e276ec258f0fe4e5/numpy-2.5.3-cp315-cp315-win_arm64.whl", hash = "sha256:26e15e4aecd8617dfbaecb37d223e365d7b39411fba20454be2670a96aa74cb5", size = 10767601, upload-time = "2026-09-06T16:27:09.297Z" },
    { url = "https://files.pythonhosted.org/packages/44/bf/a97ffb01e41d50a32a9177aef942a4d0e389a3daf451d04e5f38ef6afb87/numpy-2.5.3-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:6cef4bb1706dfec49243c05d921eefb4e190d41e2528b30d8035ea1f36b4c24a", size = 17090092, upload-time = "2026-09-06T16:27:12.907Z" },
    { url = "https://files.pythonhosted.org/packages/d1/24/136c02f2c2af9a067a84d0c3aa10c99012c0476fa5066732fa4a4202557d/numpy-2.5.3-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:d1c89973648c85069c5046ad460f7b8a00218b29a2e42359ac8cc63e9ab94832", size = 12129429, upload-time = "2026-09-06T16:27:16.089Z" },
    { url = "https://files.pythonhosted.org/packages/fe/6c/b47582d6597789bf946d5efbeb6b9e56fd8bcbd5efc6fbf51dbe1ea31eb3/numpy-2.5.3-cp315-cp315t-macosx_14_0_arm64.whl", hash = "sha256:214045a5bf00113a146ab9ee9730c44501af6723cdf1f6830932f7b5ef2e7af0", size = 5565452, upload-time = "2026-09-06T16:27:19.868Z" },
    { url = "https://files.pythonhosted.org/packages/be/b4/ef3cc6da73774202d4deae16bb321fd8298a4e0561e3539f8c4be237d916/numpy-2.5.3-cp315-cp315t-macosx_14_0_x86_64.whl", hash = "sha256:8617bbfae4486cf99c9f899966699428d19da931d06ca94ad3da986c76e15997", size = 6876736, upload-time = "2026-09-06T16:27:22.232Z" },
    { url = "https://files.pythonhosted.org/packages/9e/24/e3813329498596cb842703dcacac1741612ed9fb9c4e6a3e0c7e2ebbc597/numpy-2.5.3-cp315-cp315t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:595d020938c84e320bcf40ad71089e108eac0d377cd018e14a8c094f39e98d85", size = 15745777, upload-time = "2026-09-06T16:27:25.181Z" },
    { url = "https://files.pythonhosted.org/packages/4a/9e/4e7a07fd0776dc2210cdacf2010be8665194d094defc10c419d7dea794cc/numpy-2.5.3-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:6f24021b9f22bc6301c37b196974a92c1c18dccedb6fef3dd252e95f2d6adbe4", size = 16746949, upload-time = "2026-09-06T16:27:28.576Z" },
    { url = "https://files.pythonhosted.org/packages/91/db/01674c0e20335057813a00c2ebd546ed25bff9ed7914f9bced00f8c55d94/numpy-2.5.3-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:71b39d9f935b6ec0f8753e3e2afb51e3efba6f2e05b68b32a40754d24bcd4a3c", size = 17108994, upload-time = "2026-09-06T16:27:31.946Z" },
    { url = "https://files.pythonhosted.org/packages/45/7a/584c5e71f8d378e57cac0b033891ed65c683ef90573ba4854e8c28203db0/numpy-2.5.3-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:6b05c171afb3aa07adbd20abc00aea86fe375beb0fdb9ef780ec5b7f63bab1c0", size = 18512266, upload-time = "2026-09-06T16:27:35.196Z" },
    { url = "https://files.pythonhosted.org/packages/a1/d2/4e1014173aa3c55e6a756e0e567290743a6ab33a288460374d7ef6bcd239/numpy-2.5.3-cp315-cp315t-win32.whl", hash = "sha256:f54660b0eb6b0b9f36e7fe1cdfdff472028dd0d14acd9b9b65098efbad059469", size = 6330292, upload-time = "2026-09-06T16:27:38.149Z" },
    { url = "https://files.pythonhosted.org/packages/6c/b0/ff5658a58199b7bcaad87bf260eef6713d9d42cca4e028f935b4fc5fbac6/numpy-2.5.3-cp315-cp315t-win_amd64.whl", hash = "sha256:1aad64d99730d013cfc6debafed22783b4fc5a7f4b8bc744d2d8cf7dcc880551", size = 12884918, upload-time = "2026-09-06T16:27:40.965Z" },
    { url = "https://files.pythonhosted.org/packages/fb/0b/b12a2df5d1b774bd9007a6fdff9381145b6223d37f11afc9c37ab0efd9a1/numpy-2.5.3-cp315-cp315t-win_arm64.whl", hash = "sha256:befa1ae5bd6030b3f512b43ff3fa5290bbed6b84411a44244b14adf835f5b89d", size = 10850807, upload-time = "2026-09-06T16:27:43.868Z" },
]

[[package]]
name = "packaging"
version = "26.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/7d/fa/3944b40b07da9ce895c0e6303a5ab7d53da063554f534556b134a54d6093/packaging-26.3.tar.gz", hash = "sha256:94edc256424af38762eb31306eed28beb9f0efc50a8837492c9d6fd6004aed79", size = 313412, upload-time = "2026-08-04T18:15:28.737Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/63/34/ba1c580383c9eada3711951fef0795c80b829a078d72188184bcab9dd527/packaging-26.3-py3-none-any.whl", hash = "sha256:d7193f7c8e4e93f444fde0262bf90af30e16fa0ad0ad44cb553c87339b23cd1c", size = 129956, upload-time = "2026-08-04T18:15:27.159Z" },
]

[[package]]
name = "parso"
version = "0.8.7"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/30/4b/90c937815137d43ce71ba043cd3566221e9df6b9c805f24b5d138c9d40a7/parso-0.8.7.tar.gz", hash = "sha256:eaaac4c9fdd5e9e8852dc778d2d7405897ec510f2a298071453e5e3a07914bb1", size = 401824, upload-time = "2026-05-01T23:13:02.138Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/99/5d/8268b644392ee874ee82a635cd0df1773de230bde356c38de28e298392cc/parso-0.8.7-py2.py3-none-any.whl", hash = "sha256:a8926eb2a1b915486941fdbd31e86a4baf88fe8c210f25f2f35ecec5b574ca1c", size = 107025, upload-time = "2026-05-01T23:12:58.867Z" },
]

[[package]]
name = "pathspec"
version = "1.1.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/5a/82/42f767fc1c1143d6fd36efb827202a2d997a375e160a71eb2888a925aac1/pathspec-1.1.1.tar.gz", hash = "sha256:17db5ecd524104a120e173814c90367a96a98d07c45b2e10c2f3919fff91bf5a", size = 135180, upload-time = "2026-04-27T01:46:08.907Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/f1/d9/7fb5aa316bc299258e68c73ba3bddbc499654a07f151cba08f6153988714/pathspec-1.1.1-py3-none-any.whl", hash = "sha256:a00ce642f577bf7f473932318056212bc4f8bfdf53128c78bbd5af0b9b20b189", size = 57328, upload-time = "2026-04-27T01:46:07.06Z" },
]

[[package]]
name = "pexpect"
version = "4.9.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "ptyprocess" },
]
sdist = { url = "https://files.pythonhosted.org/packages/42/92/cc564bf6381ff43ce1f4d06852fc19a2f11d180f23dc32d9588bee2f149d/pexpect-4.9.0.tar.gz", hash = "sha256:ee7d41123f3c9911050ea2c2dac107568dc43b2d3b0c7557a33212c398ead30f", size = 166450, upload-time = "2023-11-25T09:07:26.339Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9e/c3/059298687310d527a58bb01f3b1965787ee3b40dce76752eda8b44e9a2c5/pexpect-4.9.0-py2.py3-none-any.whl", hash = "sha256:7236d1e080e4936be2dc3e326cec0af72acf9212a7e1d060210e70a47e253523", size = 63772, upload-time = "2023-11-25T06:56:14.81Z" },
]

[[package]]
name = "pillow"
version = "13.0.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/ce/a4/9cc30690a394a8305e8be4c9036aa16d0dfddadd09079860b582f562496d/pillow-13.0.0.tar.gz", hash = "sha256:cdcd1ba258178f7356d74170c9a81ba4eab6a5d55748bc402a5a2a6fe6be3510", size = 47058631, upload-time = "2026-10-16T22:18:09.718Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/7a/b8/58d79332229482eb0d27c82973850808c19d37e5bdc14443d3417bd373f5/pillow-13.0.0-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:67c8d44ad89fa7eb88de5d6ef6199b1e03dd24974f85a67639fc8badb801fe79", size = 5568643, upload-time = "2026-10-16T22:15:44.474Z" },
    { url = "https://files.pythonhosted.org/packages/39/4b/f2ed53d83aa44ac19599ac0a54897f867fafb95f406980d1e24083f8cbe3/pillow-13.0.0-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:fc481f742ccda20e9ed760b8f978dff50f2a4e9bc253ac167fb0a05b0783ef52", size = 4852329, upload-time = "2026-10-16T22:15:46.284Z" },
    { url = "https://files.pythonhosted.org/packages/3b/bb/9e30e8ed18c20800ee327a12107d5249ad8dc444867b3adfcc21654e3c71/pillow-13.0.0-cp312-cp312-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:8bf295fe459343bc6093c8e5e0df60bfa189e0fcb775a22e2c2488fdeccc6c0d", size = 6519309, upload-time = "2026-10-16T22:15:48.14Z" },
    { url = "https://files.pythonhosted.org/packages/e6/99/fdf65cc539e266ab93546c261bdf98411fe165c6e4e13f9dbf597097192b/pillow-13.0.0-cp312-cp312-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:42d63be3af4f9b951b199b0a9d23365d37ab14687e6d77b74940432c8515c4ca", size = 7144542, upload-time = "2026-10-16T22:15:50.093Z" },
    { url = "https://files.pythonhosted.org/packages/26/9b/f38b7c4d8f599537e2d1a6d546cec9beef7536ff8f5c49a3f9c78179d8ac/pillow-13.0.0-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:4bd024d567eca931b668978d672dba914d4b8e2628e2c3073a2ad178de8a2620", size = 6618042, upload-time = "2026-10-16T22:15:52.054Z" },
    { url = "https://files.pythonhosted.org/packages/a8/7c/45ee28531f89ee4582967d8a17f7a26d71ca64cd902b93c269590cd60a00/pillow-13.0.0-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:23edf4ec4b6f4f240e8df6e4985e9ee2ced86474632433e55fb1e2548744bf40", size = 7228137, upload-time = "2026-10-16T22:15:54.009Z" },
    { url = "https://files.pythonhosted.org/packages/01/bc/9c2a969cb1b70201d04fa17fd5aedf02a732870b8da86bceaaa30b0ca385/pillow-13.0.0-cp312-cp312-win32.whl", hash = "sha256:02464da86f561f410e13b061ec37c3068a9cb557a095494157742d07b3c24a27", size = 6515423, upload-time = "2026-10-16T22:15:56.25Z" },
    { url = "https://files.pythonhosted.org/packages/ff/cd/73a79ecdc822076002eb24b5e1e4a530b0bb5310fcb6d239abbec877110b/pillow-13.0.0-cp312-cp312-win_amd64.whl", hash = "sha256:ff3fe9eb621fbb9db4c4be33ab946f6bac5f98ab50ca8d3260503653656c961b", size = 7272166, upload-time = "2026-10-16T22:15:58.597Z" },
    { url = "https://files.pythonhosted.org/packages/4a/a3/be5a1236efd085b3984e4305da8f179ae9dab80c991d2ad78f2bd5c4c843/pillow-13.0.0-cp312-cp312-win_arm64.whl", hash = "sha256:c3bc8ee0271387e0b1e3ad0ff893645990a656e79bf9c42f4f734a3642b11d51", size = 2698943, upload-time = "2026-10-16T22:16:00.637Z" },
    { url = "https://files.pythonhosted.org/packages/82/e2/9132d38df320e8099e2642d9fa538f18a7dfebf68a875a31725dc2a115aa/pillow-13.0.0-cp313-cp313-ios_13_0_arm64_iphoneos.whl", hash = "sha256:e98b4f91f99b24b1da72e10621ba181f7281922384a7403094debb4199de6c00", size = 4190620, upload-time = "2026-10-16T22:16:02.527Z" },
    { url = "https://files.pythonhosted.org/packages/cb/be/436dac0996876f65ef1916ffb711c5ef4af2ebc57414b6f16642e07f6b47/pillow-13.0.0-cp313-cp313-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:34fb3db1149c879343861831728c243c432d4a5afc8f1878ca7612ef8de2a033", size = 4290286, upload-time = "2026-10-16T22:16:04.861Z" },
    { url = "https://files.pythonhosted.org/packages/60/16/7c1007162e4169ea0d5bec47e2e0b2174f56c50cf5b8c02a1dc23e41037e/pillow-13.0.0-cp313-cp313-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:2d50500a4a3bc6469adcdb319cf05d688b08ca3bf0f22a05339f3b25b433a599", size = 3723169, upload-time = "2026-10-16T22:16:06.956Z" },
    { url = "https://files.pythonhosted.org/packages/08/bc/578ab2eaa04705a8978bd9be0fe15c3d43a8fc95097c4f7e39540e79e4fa/pillow-13.0.0-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:ef5fe6b7db3f501c56000ba8fe7c7e1a35ca1d45824fbeb95a67daa85cff4dbe", size = 5568469, upload-time = "2026-10-16T22:16:08.664Z" },
    { url = "https://files.pythonhosted.org/packages/98/c8/ccede3dcc4f274b80fb49199eed1ef34ba05566c8b71976b9d1f111da2e3/pillow-13.0.0-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:f11a3c1358bb3c68012a7b1f41b223c3db9f7bfde90b481df028cfe1c3363313", size = 4852187, upload-time = "2026-10-16T22:16:10.693Z" },
    { url = "https://files.pythonhosted.org/packages/fb/3c/cd0770e96d20bfd990db024bcbd43897ff3e88da1f4782cf90ea231b1d4f/pillow-13.0.0-cp313-cp313-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:19b66ca0a4d25cc0200b381ce824c7ea090db61427315e73cfb05dbf1b35c369", size = 6515908, upload-time = "2026-10-16T22:16:12.896Z" },
    { url = "https://files.pythonhosted.org/packages/ef/fe/f5cdaa2d1c4086e757430f368c271a58ee29cfe7378e7ae7b9d964015c25/pillow-13.0.0-cp313-cp313-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:5f56499c1a74d2b862beb0c33b8016f99d095858455df9d21583bbbc1c15b582", size = 7142544, upload-time = "2026-10-16T22:16:14.844Z" },
    { url = "https://files.pythonhosted.org/packages/fb/b5/a54f6d44adbcd23737c8c12953f42be107e4cca64e247c0ca3a5b563061c/pillow-13.0.0-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:a2a14cd73d5e6c927f644b0110ee81f59c4ef506259ec9183904747f2caacc81", size = 6613097, upload-time = "2026-10-16T22:16:16.893Z" },
    { url = "https://files.pythonhosted.org/packages/e6/b4/9e6c1207c21b2e91db0d15c16d30f3701ce5add1bd4da0e787761e66cb6e/pillow-13.0.0-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:08b826a9bf1265c76de04a42061d61ea6b109418b7826f28ff1ecdfaa26c5502", size = 7224846, upload-time = "2026-10-16T22:16:19.195Z" },
    { url = "https://files.pythonhosted.org/packages/78/9f/d3c3cb0518f3dd1eee0ef501535f53d15597a53c5c4118d178086143397a/pillow-13.0.0-cp313-cp313-win32.whl", hash = "sha256:12b0fa15879fe5a9d9eebe66e4e2d74128a773b1a4448010c9c714f45e04b9d8", size = 6516013, upload-time = "2026-10-16T22:16:21.389Z" },
    { url = "https://files.pythonhosted.org/packages/d7/ed/1b16fb66a37e1b9e41370b93b2c614c7da761a5b2a41dc333f7af4639962/pillow-13.0.0-cp313-cp313-win_amd64.whl", hash = "sha256:9dda0788a9932776a75d8bcc020076edc308ce2508b51f6739a45e3158b3fc42", size = 7284777, upload-time = "2026-10-16T22:16:23.393Z" },
    { url = "https://files.pythonhosted.org/packages/87/7d/8d02eba9f7ecc87f8e90f731e032cc4773802f2a843763afd0c66a535ff4/pillow-13.0.0-cp313-cp313-win_arm64.whl", hash = "sha256:40a266371ece581e5de13b6635ef78d7487824af80561b6ca27694a88c19bc0f", size = 2698826, upload-time = "2026-10-16T22:16:25.382Z" },
    { url = "https://files.pythonhosted.org/packages/8e/45/fbad9c7f5e2f1745c373a434d46072bc84eddfefaa28b852425ac957fda6/pillow-13.0.0-cp314-cp314-ios_13_0_arm64_iphoneos.whl", hash = "sha256:44629d4498c9cb6b2051806155f22141df0d8a929c56134b166655232dfb2f8c", size = 4190721, upload-time = "2026-10-16T22:16:27.524Z" },
    { url = "https://files.pythonhosted.org/packages/a2/bf/2074902a259a90692c5dbf132885d21671644cbbd3f690047516243a55db/pillow-13.0.0-cp314-cp314-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:bf97ba1b5542050e9b0c74e632323b6d8136cc99d64e193abebee22fe6013c76", size = 4290236, upload-time = "2026-10-16T22:16:29.562Z" },
    { url = "https://files.pythonhosted.org/packages/ff/a5/3d1bb93b8ea38d15d21356c1b8e9f50971ac592aaa248f7fb71739094c0e/pillow-13.0.0-cp314-cp314-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:aa694c49787040943570d61c9b8fc01271bd2a2cfdd55f0d896f8aecdce1a981", size = 3723093, upload-time = "2026-10-16T22:16:31.249Z" },
    { url = "https://files.pythonhosted.org/packages/84/a1/be060135d85187b25fa8b2573786c0e45c62ae27527fff5257675eb97f4a/pillow-13.0.0-cp314-cp314-macosx_10_15_x86_64.whl", hash = "sha256:49c12af515073e9bf511e4ef736743bf70d531a643668722279314b937742ba4", size = 5572253, upload-time = "2026-10-16T22:16:33.103Z" },
    { url = "https://files.pythonhosted.org/packages/b5/f4/0bf6f1ac9ba7ee2ffe9914aeb410a1035a0c1a3c42f122388d7fc950bc4b/pillow-13.0.0-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:d9b0a2bee3f3e03e9f29057aedb807dbf1e1d96ee1b9d0f422d9db6c8583271d", size = 4852269, upload-time = "2026-10-16T22:16:35.102Z" },
    { url = "https://files.pythonhosted.org/packages/83/16/b603274617b3e6728da3a0133d4fba1ea8d7fbe0c4ea5fef9cbffa398b8b/pillow-13.0.0-cp314-cp314-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:5933fcea5a5ba64c686f55c886a115cbfd92f2900460784a1e79909fdbafd7b6", size = 6516058, upload-time = "2026-10-16T22:16:37.228Z" },
    { url = "https://files.pythonhosted.org/packages/1d/f2/1371707ce438ba9a43f9d24089828494ec6f9396e28cd7903aa704dd6306/pillow-13.0.0-cp314-cp314-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e91c2b1cbeae768c98752e67e717e283d68dae45717b41f2d91eaee648e37b7d", size = 7142574, upload-time = "2026-10-16T22:16:39.172Z" },
    { url = "https://files.pythonhosted.org/packages/b9/a9/62cf68587f910bc87c5951bcb6e9430c7643a65076adf5f18b4bf350e2bd/pillow-13.0.0-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:7f6299e494e46253d40c34653cac369412f44ca53b5f85d848d3f95b1ed0546c", size = 6614295, upload-time = "2026-10-16T22:16:41.117Z" },
    { url = "https://files.pythonhosted.org/packages/6c/c9/9e9b48178649730299be0bafbf5f810a5b6977538f5a92d47e4ba5f5d608/pillow-13.0.0-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:f9bd7d260d986f3553518c5d723544346fa48031f8aef3265d786aeb59845bc0", size = 7224841, upload-time = "2026-10-16T22:16:43.118Z" },
    { url = "https://files.pythonhosted.org/packages/8f/48/c44e91384b1b6c072a714a63d00608acc16a6a968735e478e4be4384e5ac/pillow-13.0.0-cp314-cp314-win32.whl", hash = "sha256:2e31c4e68cffd7b1f116127626813b82fcba19edf6b940a7b0c266d6484d0055", size = 6508694, upload-time = "2026-10-16T22:16:45.883Z" },
    { url = "https://files.pythonhosted.org/packages/50/e2/7ad17747517e4c813dca78257d6bb593466f8231baf1384bc98d92745edb/pillow-13.0.0-cp314-cp314-win_amd64.whl", hash = "sha256:f7cbb7a64e7ec664775195e4f81923bc8a93d9451b963f844e59118f63147a7a", size = 7281830, upload-time = "2026-10-16T22:16:47.725Z" },
    { url = "https://files.pythonhosted.org/packages/41/9f/e5b51f2ce8ef4563215334035403ce61a244f93a2e65c24a940131618f87/pillow-13.0.0-cp314-cp314-win_arm64.whl", hash = "sha256:a6aaa7871aebca081eb5c45f83e845bbd9712ae99fa9286dbfdcee835e63f4b4", size = 2695468, upload-time = "2026-10-16T22:16:49.515Z" },
    { url = "https://files.pythonhosted.org/packages/97/73/a53502f731f6c84805a4ce87a8881e86d07a65aee64728b900d112dc703e/pillow-13.0.0-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:7b999816b5850a35ada08443e6e03945f1f6488144a83afe2d37b240a552aafa", size = 5578196, upload-time = "2026-10-16T22:16:51.291Z" },
    { url = "https://files.pythonhosted.org/packages/21/50/7e949959a56b5559c78ef172b70fc6025706acb289f3f648a15329e4fa6f/pillow-13.0.0-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:67871a13cf47275201553b536c025da777f997fa562a19eb798af4ad4b97c18f", size = 4857276, upload-time = "2026-10-16T22:16:53.399Z" },
    { url = "https://files.pythonhosted.org/packages/c9/52/43ded0ac08e77e39d17bd6d894162572201b5e8fdc4a022b14c55a1960a4/pillow-13.0.0-cp314-cp314t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e8ca8f69b7c77fa96dad99f8638c1fc4f1c0bed4acaa1baf7a3c31bdb80a0ab1", size = 6607008, upload-time = "2026-10-16T22:16:55.525Z" },
    { url = "https://files.pythonhosted.org/packages/0d/2e/4a57ed216d5bf877387cba4d44c02aa87abe51ad2e06404aa6b597c4da39/pillow-13.0.0-cp314-cp314t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:6bce6a29c3898191f4c9998e4d4e8f69790caeabde46e54da4bc235ce5bde683", size = 7224281, upload-time = "2026-10-16T22:16:57.738Z" },
    { url = "https://files.pythonhosted.org/packages/5c/3d/2929b248e135752d63aaeabf53f6de797e905b7b6263f9c1e2adade20aba/pillow-13.0.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:816752a5ef76a80484c8c441c85593b7ea9304f6231fc5776ad1fbff7e773058", size = 6695600, upload-time = "2026-10-16T22:16:59.842Z" },
    { url = "https://files.pythonhosted.org/packages/bc/33/fb0da992cf084ed1ee6ee05e96b6191e35c351eb707ca2df874feb24ce47/pillow-13.0.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:5bdb38ba220b61b4ec31dd1046dea6b016d3c6850a23f43ed8b58332b2fc668e", size = 7300589, upload-time = "2026-10-16T22:17:01.686Z" },
    { url = "https://files.pythonhosted.org/packages/bb/af/c30dd9ef6a3dce84ecb1b2393cac629047a32e66279056c6cb46c3ffd65c/pillow-13.0.0-cp314-cp314t-win32.whl", hash = "sha256:06903aac074d00c988e77a1fc435286dc498506d4ca8d6f69df9babddf4ecc15", size = 6517204, upload-time = "2026-10-16T22:17:03.722Z" },
    { url = "https://files.pythonhosted.org/packages/85/d5/ef3a8ae7609c8ab26570abf18194882534b480d245a9148b895a2262c004/pillow-13.0.0-cp314-cp314t-win_amd64.whl", hash = "sha256:9a635068d9793c7f0d929f39f18b58f1bd86c236e8e7b64167b86af9232ebca0", size = 7286695, upload-time = "2026-10-16T22:17:05.543Z" },
    { url = "https://files.pythonhosted.org/packages/84/3c/0861db0c69a03689ebe3e7599d35668a414deb5aaafd8255215e4e62e3d3/pillow-13.0.0-cp314-cp314t-win_arm64.whl", hash = "sha256:0d1a9cf7bc6917538b20f8d06b9ab2147e542f68849e96fc58eb66bdf6acc692", size = 2698098, upload-time = "2026-10-16T22:17:07.674Z" },
    { url = "https://files.pythonhosted.org/packages/6e/eb/e86a41962a3a31ad495a3d6a912d9002b01bba4a6fa71c28703abdca7f69/pillow-13.0.0-cp315-cp315-ios_13_0_arm64_iphoneos.whl", hash = "sha256:7d5e097eabd5d4915c27ac9f6e9325bb1e01a7c94d7348b5c4451d3fc30e8521", size = 4191213, upload-time = "2026-10-16T22:17:09.449Z" },
    { url = "https://files.pythonhosted.org/packages/dd/04/7e7445e706afec84ef06dc25b2c77f9cecff242c23730c62928ad1089d4a/pillow-13.0.0-cp315-cp315-ios_13_0_arm64_iphonesimulator.whl", hash = "sha256:51ebb529fc5e8abdd55302f6c3f8943037348ec2384329a3e55677f69ae2fdfc", size = 4290650, upload-time = "2026-10-16T22:17:11.196Z" },
    { url = "https://files.pythonhosted.org/packages/46/85/d534089068ac40c0f61f650389a296c812eab745a8a733f81feec39ae955/pillow-13.0.0-cp315-cp315-ios_13_0_x86_64_iphonesimulator.whl", hash = "sha256:c87a04e7f152ee4db5dbe15f0bfa3fe628a1aeedbe66b81c43b87f52c813f9ac", size = 3723078, upload-time = "2026-10-16T22:17:12.772Z" },
    { url = "https://files.pythonhosted.org/packages/ce/2b/00b5c3b401df538b5dbe311d3899730fae5ba1e21cb8b80a128887ac6747/pillow-13.0.0-cp315-cp315-macosx_10_15_x86_64.whl", hash = "sha256:20722cd5375533ad754053363a80b8fb30c79d37930a6f7228030e237ce3bd5d", size = 5572292, upload-time = "2026-10-16T22:17:14.539Z" },
    { url = "https://files.pythonhosted.org/packages/72/f5/a6b0610f946e9b54ae888ba7ad29d6e2f8d9b11f69e212d70416b7186c09/pillow-13.0.0-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:04a63720f79e22fd54d897c233a68314c50ca0603360f54ce2bd5db8f0f43782", size = 4852222, upload-time = "2026-10-16T22:17:16.521Z" },
    { url = "https://files.pythonhosted.org/packages/1e/d0/c0ff25bb0427ec70f32aac995453321fc3c4494a46c7292ff02d9d260b04/pillow-13.0.0-cp315-cp315-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:4f8db54177035a2b5f717f94475b74907e12a96dc74f6d487f3966b0a4694071", size = 6527349, upload-time = "2026-10-16T22:17:18.534Z" },
    { url = "https://files.pythonhosted.org/packages/85/11/e46fa0bcc0fc117f1eacc206b3d51f04d583fab328b4b740672d0438d83f/pillow-13.0.0-cp315-cp315-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:8f36aa77f74b14a2103622b196402c71330e4e7cf4122ee45c854e9a01e0eecf", size = 7152873, upload-time = "2026-10-16T22:17:20.415Z" },
    { url = "https://files.pythonhosted.org/packages/7c/53/2bdeca705f3a58679fa9201233193c86a30238340ca29b3a152c3fcc719b/pillow-13.0.0-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:149a1c323ba366f90b48e6f1a6db6582eb50512df374588de56fc909abc0f0f3", size = 6626871, upload-time = "2026-10-16T22:17:22.361Z" },
    { url = "https://files.pythonhosted.org/packages/14/de/3829030f209722ade3753bb456b805a0e7f885cf885b483407365c82e9ca/pillow-13.0.0-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:e892354a424b1e82a78ba16785822bdd40de06f19446a3d4a28047df1a4f8932", size = 7236439, upload-time = "2026-10-16T22:17:24.352Z" },
    { url = "https://files.pythonhosted.org/packages/44/b1/67fc37388382bc036a74f04da5bb6fcbf90ec3ac1f45893e06176c373fd3/pillow-13.0.0-cp315-cp315-win32.whl", hash = "sha256:8e459b613cf31f8980f584387b4fe47bf08e076e288d61aa8eba1f7fd4ddbb81", size = 6508688, upload-time = "2026-10-16T22:17:26.314Z" },
    { url = "https://files.pythonhosted.org/packages/44/05/fdb6a79aee10861165526b41b7b440e36ee1ff58613b2fbefe3acbf06d4f/pillow-13.0.0-cp315-cp315-win_amd64.whl", hash = "sha256:d4737f50d23ddd11d6685faacbb9252887dde0bc7997127757247983d74399d6", size = 7281107, upload-time = "2026-10-16T22:17:28.198Z" },
    { url = "https://files.pythonhosted.org/packages/e6/9c/6c6f7dc2a566467baf121394e83de25ac287cffe34cc030726beb4be0224/pillow-13.0.0-cp315-cp315-win_arm64.whl", hash = "sha256:2310e2adfc13c6d457d7d0f2ffdd5c56a74a317650cf765887df8d515a647ac0", size = 2695513, upload-time = "2026-10-16T22:17:30.013Z" },
    { url = "https://files.pythonhosted.org/packages/23/16/e9120defdb8bff693b582d035312acc6f530cdc2bc5238a87f410efccd82/pillow-13.0.0-cp315-cp315t-macosx_10_15_x86_64.whl", hash = "sha256:21c32061a5512dc13f87cc7303e120e4d77c2f70df89a35af0e3ce246e5ac57f", size = 5578129, upload-time = "2026-10-16T22:17:31.642Z" },
    { url = "https://files.pythonhosted.org/packages/47/22/76faf2bb2448f48a84cf894c1e2bb1090d7d2b1aa521ece131cb2f05d631/pillow-13.0.0-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:1c774b9c0ba0d0b356f71530677b39028878a2cae5a93e0a13779cfd17120f88", size = 4857428, upload-time = "2026-10-16T22:17:33.43Z" },
    { url = "https://files.pythonhosted.org/packages/b3/64/0861ea4e03c50b14af9ed9dd8b9f388ab42f445c623a9fcbab19aef7aa55/pillow-13.0.0-cp315-cp315t-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:20822140c9a2ba9c5e42df342b0a892ab2e102fc0e3db967a133bb9ce3f898bb", size = 6612582, upload-time = "2026-10-16T22:17:35.415Z" },
    { url = "https://files.pythonhosted.org/packages/5c/20/cd1e9b3f60a9f3d5ebe46da36955c26004092a501f7f2c42f9fcc26611bc/pillow-13.0.0-cp315-cp315t-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ffea6b2986a797c84b6d1d27d4f43e0b83c73fc16281a930891cd237cf0d08fe", size = 7230176, upload-time = "2026-10-16T22:17:37.362Z" },
    { url = "https://files.pythonhosted.org/packages/b6/ef/ffb0a2fc85690714fb7ac662956949645d57f15bf4426f520da361e7b6e3/pillow-13.0.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:05cd2cd39055d0b9650060e4513ef4a9a0aea870083950bd046a0d6490f93a22", size = 6703640, upload-time = "2026-10-16T22:17:39.313Z" },
    { url = "https://files.pythonhosted.org/packages/e0/c2/6402ee3ccb3363aeed8fdb3f9fe56703ac5377a539f0b81b53999d7e121f/pillow-13.0.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:c6fd031333dedcad7ce3e03d244093f43504f209e86925ebdb2b868fa4037630", size = 7309231, upload-time = "2026-10-16T22:17:41.021Z" },
    { url = "https://files.pythonhosted.org/packages/fc/96/d6b82e8b8c06ad143b66b12e0b31051e4bf489b4fabca1f390a14fe1ebde/pillow-13.0.0-cp315-cp315t-win32.whl", hash = "sha256:c50c80e3591e5cf9a8dfa6007d4f10732f02e32263850999286e56ccd650cfb2", size = 6517200, upload-time = "2026-10-16T22:17:42.886Z" },
    { url = "https://files.pythonhosted.org/packages/60/d4/0062e6005e9b270b165015aafd343364ac378ec5a685431ea42baad33357/pillow-13.0.0-cp315-cp315t-win_amd64.whl", hash = "sha256:adb3c2124c68e480f4632d06cb7caa3b48a51678475f483b4edb1c6dee29ea43", size = 7287488, upload-time = "2026-10-16T22:17:45.56Z" },
    { url = "https://files.pythonhosted.org/packages/e4/81/b8eb349746be7bce47dd95337c6634e84910af91b59aaa9159c034c614fa/pillow-13.0.0-cp315-cp315t-win_arm64.whl", hash = "sha256:4a25756244bdcce3b50580baadf320fa48297f0eeb8e114ba64139a40d4d0fc8", size = 2698073, upload-time = "2026-10-16T22:17:47.556Z" },
    { url = "https://files.pythonhosted.org/packages/60/da/f6d644e631c5b370c5d0b899f3ccadd2780aab070b29a110527cf4e1fd2c/pillow-13.0.0-pp312-pypy312_pp80-macosx_10_15_x86_64.whl", hash = "sha256:8619685cad8efc4c38c66d3b36aad854523297c43d748b3b6f0cc03c90ba3463", size = 5523188, upload-time = "2026-10-16T22:17:59.334Z" },
    { url = "https://files.pythonhosted.org/packages/e4/b0/2594f202d743a35d4fe80682bfd96f277e5ca7aecb27cf64ef5bfc1d000b/pillow-13.0.0-pp312-pypy312_pp80-macosx_11_0_arm64.whl", hash = "sha256:7e91e97a929232cdb828889ee6ad0e48d7f40f4ec38818f4e4a8968b2b1af22e", size = 4806808, upload-time = "2026-10-16T22:18:01.188Z" },
    { url = "https://files.pythonhosted.org/packages/8e/ed/d504165ef79af6fafe25c76726cf30f544cc236002f7ed054f1d51adc4ff/pillow-13.0.0-pp312-pypy312_pp80-manylinux_2_27_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:93ff9c9c3663ce23aaa5d0b6b6abac55359e2a0c06c7e30f3771829af816be63", size = 5464358, upload-time = "2026-10-16T22:18:02.779Z" },
    { url = "https://files.pythonhosted.org/packages/7b/fe/a10aba5503ca13e9e009b8bd0a1a4ce5584bdce246245fd6f3a83701369c/pillow-13.0.0-pp312-pypy312_pp80-manylinux_2_27_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:e65dd6e75de67b2362a4fa3e16aa627595f65054dc4ec73d64680c84d592fa61", size = 6043514, upload-time = "2026-10-16T22:18:04.538Z" },
    { url = "https://files.pythonhosted.org/packages/c0/37/66b12dc476041fe523bca29c9d58fbf1ea92a4eaf73acfb9e993948f1191/pillow-13.0.0-pp312-pypy312_pp80-win_amd64.whl", hash = "sha256:567f20f1c75897d7663830da6ea8af719e03d712b1d9ee7f813319f9ece42e5a", size = 7366030, upload-time = "2026-10-16T22:18:06.638Z" },
]

[[package]]
name = "platformdirs"
version = "4.12.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/17/c8/721b3855fe457da514fe249247d404b9b39c5d16532278f70ebaa6acf18b/platformdirs-4.12.2.tar.gz", hash = "sha256:eab5f70271a490ef74618bb314fbb86e3c7e82fa3b9c922c2ea0e0a1a155d329", size = 59353, upload-time = "2026-09-29T18:27:56.009Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d0/89/446044f33aba0348d35e433f56d12206d010a5281a1df54054d4cfb82388/platformdirs-4.12.2-py3-none-any.whl", hash = "sha256:29dbf06d96c500bc6bdbce75fb0a14d63279c93b1842f97e72a135b33e856983", size = 32457, upload-time = "2026-09-29T18:27:54.43Z" },
]

[[package]]
name = "pluggy"
version = "1.6.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f9/e2/3e91f31a7d2b083fe6ef3fa267035b518369d9511ffab804f839851d2779/pluggy-1.6.0.tar.gz", hash = "sha256:7dcc130b76258d33b90f61b658791dede3486c3e6bfb003ee5c9bfb396dd22f3", size = 69412, upload-time = "2025-05-15T12:30:07.975Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/54/20/4d324d65cc6d9205fabedc306948156824eb9f0ee1633355a8f7ec5c66bf/pluggy-1.6.0-py3-none-any.whl", hash = "sha256:e920276dd6813095e9377c0bc5566d94c932c33b27a3e3945d8389c374dd4746", size = 20538, upload-time = "2025-05-15T12:30:06.134Z" },
]

[[package]]
name = "prompt-toolkit"
version = "3.0.53"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "wcwidth" },
]
sdist = { url = "https://files.pythonhosted.org/packages/7d/ea/39b988c938f75cb75d7045b5c69f8bfed47ee2152c8837fb403de29d6fb8/prompt_toolkit-3.0.53.tar.gz", hash = "sha256:9ec8a0ad96d5c56148b3f914aa79c1564c3fde5d2e6b876e7bc327e353cf8fa6", size = 435492, upload-time = "2026-07-26T20:56:14.758Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/54/6f/84908cad2d6aa5144abcf7b42709fe4fdb459bc640ec7ac5786e7693dabc/prompt_toolkit-3.0.53-py3-none-any.whl", hash = "sha256:01c0891d7f9237d5e339f7d3e42cdae80b7534abb1c7c0e3352efba6231492f2", size = 392288, upload-time = "2026-07-26T20:56:12.512Z" },
]

[[package]]
name = "psutil"
version = "7.2.2"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/aa/c6/d1ddf4abb55e93cebc4f2ed8b5d6dbad109ecb8d63748dd2b20ab5e57ebe/psutil-7.2.2.tar.gz", hash = "sha256:0746f5f8d406af344fd547f1c8daa5f5c33dbc293bb8d6a16d80b4bb88f59372", size = 493740, upload-time = "2026-01-28T18:14:54.428Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/51/08/510cbdb69c25a96f4ae523f733cdc963ae654904e8db864c07585ef99875/psutil-7.2.2-cp313-cp313t-macosx_10_13_x86_64.whl", hash = "sha256:2edccc433cbfa046b980b0df0171cd25bcaeb3a68fe9022db0979e7aa74a826b", size = 130595, upload-time = "2026-01-28T18:14:57.293Z" },
    { url = "https://files.pythonhosted.org/packages/d6/f5/97baea3fe7a5a9af7436301f85490905379b1c6f2dd51fe3ecf24b4c5fbf/psutil-7.2.2-cp313-cp313t-macosx_11_0_arm64.whl", hash = "sha256:e78c8603dcd9a04c7364f1a3e670cea95d51ee865e4efb3556a3a63adef958ea", size = 131082, upload-time = "2026-01-28T18:14:59.732Z" },
    { url = "https://files.pythonhosted.org/packages/37/d6/246513fbf9fa174af531f28412297dd05241d97a75911ac8febefa1a53c6/psutil-7.2.2-cp313-cp313t-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:1a571f2330c966c62aeda00dd24620425d4b0cc86881c89861fbc04549e5dc63", size = 181476, upload-time = "2026-01-28T18:15:01.884Z" },
    { url = "https://files.pythonhosted.org/packages/b8/b5/9182c9af3836cca61696dabe4fd1304e17bc56cb62f17439e1154f225dd3/psutil-7.2.2-cp313-cp313t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:917e891983ca3c1887b4ef36447b1e0873e70c933afc831c6b6da078ba474312", size = 184062, upload-time = "2026-01-28T18:15:04.436Z" },
    { url = "https://files.pythonhosted.org/packages/16/ba/0756dca669f5a9300d0cbcbfae9a4c30e446dfc7440ffe43ded5724bfd93/psutil-7.2.2-cp313-cp313t-win_amd64.whl", hash = "sha256:ab486563df44c17f5173621c7b198955bd6b613fb87c71c161f827d3fb149a9b", size = 139893, upload-time = "2026-01-28T18:15:06.378Z" },
    { url = "https://files.pythonhosted.org/packages/1c/61/8fa0e26f33623b49949346de05ec1ddaad02ed8ba64af45f40a147dbfa97/psutil-7.2.2-cp313-cp313t-win_arm64.whl", hash = "sha256:ae0aefdd8796a7737eccea863f80f81e468a1e4cf14d926bd9b6f5f2d5f90ca9", size = 135589, upload-time = "2026-01-28T18:15:08.03Z" },
    { url = "https://files.pythonhosted.org/packages/81/69/ef179ab5ca24f32acc1dac0c247fd6a13b501fd5534dbae0e05a1c48b66d/psutil-7.2.2-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:eed63d3b4d62449571547b60578c5b2c4bcccc5387148db46e0c2313dad0ee00", size = 130664, upload-time = "2026-01-28T18:15:09.469Z" },
    { url = "https://files.pythonhosted.org/packages/7b/64/665248b557a236d3fa9efc378d60d95ef56dd0a490c2cd37dafc7660d4a9/psutil-7.2.2-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:7b6d09433a10592ce39b13d7be5a54fbac1d1228ed29abc880fb23df7cb694c9", size = 131087, upload-time = "2026-01-28T18:15:11.724Z" },
    { url = "https://files.pythonhosted.org/packages/d5/2e/e6782744700d6759ebce3043dcfa661fb61e2fb752b91cdeae9af12c2178/psutil-7.2.2-cp314-cp314t-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:1fa4ecf83bcdf6e6c8f4449aff98eefb5d0604bf88cb883d7da3d8d2d909546a", size = 182383, upload-time = "2026-01-28T18:15:13.445Z" },
    { url = "https://files.pythonhosted.org/packages/57/49/0a41cefd10cb7505cdc04dab3eacf24c0c2cb158a998b8c7b1d27ee2c1f5/psutil-7.2.2-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:e452c464a02e7dc7822a05d25db4cde564444a67e58539a00f929c51eddda0cf", size = 185210, upload-time = "2026-01-28T18:15:16.002Z" },
    { url = "https://files.pythonhosted.org/packages/dd/2c/ff9bfb544f283ba5f83ba725a3c5fec6d6b10b8f27ac1dc641c473dc390d/psutil-7.2.2-cp314-cp314t-win_amd64.whl", hash = "sha256:c7663d4e37f13e884d13994247449e9f8f574bc4655d509c3b95e9ec9e2b9dc1", size = 141228, upload-time = "2026-01-28T18:15:18.385Z" },
    { url = "https://files.pythonhosted.org/packages/f2/fc/f8d9c31db14fcec13748d373e668bc3bed94d9077dbc17fb0eebc073233c/psutil-7.2.2-cp314-cp314t-win_arm64.whl", hash = "sha256:11fe5a4f613759764e79c65cf11ebdf26e33d6dd34336f8a337aa2996d71c841", size = 136284, upload-time = "2026-01-28T18:15:19.912Z" },
    { url = "https://files.pythonhosted.org/packages/e7/36/5ee6e05c9bd427237b11b3937ad82bb8ad2752d72c6969314590dd0c2f6e/psutil-7.2.2-cp36-abi3-macosx_10_9_x86_64.whl", hash = "sha256:ed0cace939114f62738d808fdcecd4c869222507e266e574799e9c0faa17d486", size = 129090, upload-time = "2026-01-28T18:15:22.168Z" },
    { url = "https://files.pythonhosted.org/packages/80/c4/f5af4c1ca8c1eeb2e92ccca14ce8effdeec651d5ab6053c589b074eda6e1/psutil-7.2.2-cp36-abi3-macosx_11_0_arm64.whl", hash = "sha256:1a7b04c10f32cc88ab39cbf606e117fd74721c831c98a27dc04578deb0c16979", size = 129859, upload-time = "2026-01-28T18:15:23.795Z" },
    { url = "https://files.pythonhosted.org/packages/b5/70/5d8df3b09e25bce090399cf48e452d25c935ab72dad19406c77f4e828045/psutil-7.2.2-cp36-abi3-manylinux2010_x86_64.manylinux_2_12_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:076a2d2f923fd4821644f5ba89f059523da90dc9014e85f8e45a5774ca5bc6f9", size = 155560, upload-time = "2026-01-28T18:15:25.976Z" },
    { url = "https://files.pythonhosted.org/packages/63/65/37648c0c158dc222aba51c089eb3bdfa238e621674dc42d48706e639204f/psutil-7.2.2-cp36-abi3-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:b0726cecd84f9474419d67252add4ac0cd9811b04d61123054b9fb6f57df6e9e", size = 156997, upload-time = "2026-01-28T18:15:27.794Z" },
    { url = "https://files.pythonhosted.org/packages/8e/13/125093eadae863ce03c6ffdbae9929430d116a246ef69866dad94da3bfbc/psutil-7.2.2-cp36-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:fd04ef36b4a6d599bbdb225dd1d3f51e00105f6d48a28f006da7f9822f2606d8", size = 148972, upload-time = "2026-01-28T18:15:29.342Z" },
    { url = "https://files.pythonhosted.org/packages/04/78/0acd37ca84ce3ddffaa92ef0f571e073faa6d8ff1f0559ab1272188ea2be/psutil-7.2.2-cp36-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:b58fabe35e80b264a4e3bb23e6b96f9e45a3df7fb7eed419ac0e5947c61e47cc", size = 148266, upload-time = "2026-01-28T18:15:31.597Z" },
    { url = "https://files.pythonhosted.org/packages/b4/90/e2159492b5426be0c1fef7acba807a03511f97c5f86b3caeda6ad92351a7/psutil-7.2.2-cp37-abi3-win_amd64.whl", hash = "sha256:eb7e81434c8d223ec4a219b5fc1c47d0417b12be7ea866e24fb5ad6e84b3d988", size = 137737, upload-time = "2026-01-28T18:15:33.849Z" },
    { url = "https://files.pythonhosted.org/packages/8c/c7/7bb2e321574b10df20cbde462a94e2b71d05f9bbda251ef27d104668306a/psutil-7.2.2-cp37-abi3-win_arm64.whl", hash = "sha256:8c233660f575a5a89e6d4cb65d9f938126312bca76d8fe087b947b3a1aaac9ee", size = 134617, upload-time = "2026-01-28T18:15:36.514Z" },
]

[[package]]
name = "ptyprocess"
version = "0.7.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/20/e5/16ff212c1e452235a90aeb09066144d0c5a6a8c0834397e03f5224495c4e/ptyprocess-0.7.0.tar.gz", hash = "sha256:5c5d0a3b48ceee0b48485e0c26037c0acd7d29765ca3fbb5cb3831d347423220", size = 70762, upload-time = "2020-12-28T15:15:30.155Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/22/a6/858897256d0deac81a172289110f31629fc4cee19b6f01283303e18c8db3/ptyprocess-0.7.0-py2.py3-none-any.whl", hash = "sha256:4b41f3967fce3af57cc7e94b888626c18bf37a083e3651ca8feeb66d492fef35", size = 13993, upload-time = "2020-12-28T15:15:28.35Z" },
]

[[package]]
name = "pure-eval"
version = "0.2.4"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/da/9f/abfd2959e9261dd5217ca8551d4de211ca6ab26fe9b72cf44731ff6c4442/pure_eval-0.2.4.tar.gz", hash = "sha256:260c2774686e651b79f8b8e7fc9d80b3599ea6a66334b47d5f4abb69fc2c0ea1", size = 20563, upload-time = "2026-09-10T21:41:22.836Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/6d/18/83376915176eb058cb86470eb7396388a13350b09a8f233a79303bbcbc5b/pure_eval-0.2.4-py3-none-any.whl", hash = "sha256:96cae060a313cfaad51bb761278bfb0e62dc0248d9315a81173752dc546cd37a", size = 11893, upload-time = "2026-09-10T21:41:21.532Z" },
]

[[package]]
name = "pycparser"
version = "3.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/1b/7d/92392ff7815c21062bea51aa7b87d45576f649f16458d78b7cf94b9ab2e6/pycparser-3.0.tar.gz", hash = "sha256:600f49d217304a5902ac3c37e1281c9fe94e4d0489de643a9504c5cdfdfc6b29", size = 103492, upload-time = "2026-01-21T14:26:51.89Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/0c/c3/44f3fbbfa403ea2a7c779186dc20772604442dde72947e7d01069cbe98e3/pycparser-3.0-py3-none-any.whl", hash = "sha256:b727414169a36b7d524c1c3e31839a521725078d7b2ff038656844266160a992", size = 48172, upload-time = "2026-01-21T14:26:50.693Z" },
]

[[package]]
name = "pygments"
version = "2.21.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/49/2e/ced460408999b33da6b31b0021b0f37d329e202d4169aeb164493778f25b/pygments-2.21.0.tar.gz", hash = "sha256:610ca751c9bc2492b38eb9a38a7fbc93edbbb2d7182edaf34e66ae493dee5c8c", size = 5005329, upload-time = "2026-08-17T08:02:48.824Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/71/46/17f022dd3e953bf20a04a028a21ec746d942f8d2af30fa0f124fa0e6a684/pygments-2.21.0-py3-none-any.whl", hash = "sha256:2363c69b61c4a97c838da3b130dcd6468f4848992b21a82f2a63ec34377137d9", size = 1250147, upload-time = "2026-08-17T08:02:44.912Z" },
]

[[package]]
name = "pyparsing"
version = "3.3.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/e4/11/b213bebff182584360cb8d17c72c1677fec5c5c228de439e63bcf8ab1c8f/pyparsing-3.3.3.tar.gz", hash = "sha256:928ae7e20211f3b6f3915a72f06a0cfd29ab9d24279dd6346b6b1a7146397d36", size = 1050487, upload-time = "2026-09-20T20:59:05.609Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/38/bb/d215ee7c73b61497b28a5503f9f53523f294fcc936762b7caf90e0c1c2b5/pyparsing-3.3.3-py3-none-any.whl", hash = "sha256:ece8c00a69cf01b45d0b1dedabb469c90d8caf996d4fda40f147627a122849a4", size = 126420, upload-time = "2026-09-20T20:59:04.025Z" },
]

[[package]]
name = "pytest"
version = "9.1.1"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "colorama", marker = "sys_platform == 'win32'" },
    { name = "iniconfig" },
    { name = "packaging" },
    { name = "pluggy" },
    { name = "pygments" },
]
sdist = { url = "https://files.pythonhosted.org/packages/e4/47/b9efed96c114afcfa3c9d3fe98a76a1d14c74a9e266d397cf6eb64be5e01/pytest-9.1.1.tar.gz", hash = "sha256:1088fbde8f2b49d95a549a195707afa7a76a3ce9bcadc26b6d71f0ffda5fe313", size = 1636369, upload-time = "2026-06-19T10:58:32.857Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/24/25/1de2678b631f5a49215c6c96fff41ba892b0a34df68d6d80292b1b48aa7f/pytest-9.1.1-py3-none-any.whl", hash = "sha256:37a86b45efb9a47a61a36449063e8e18d0cab3161329fc099eb21783169c4f0c", size = 386536, upload-time = "2026-06-19T10:58:31.347Z" },
]

[[package]]
name = "pytest-cov"
version = "7.1.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "coverage" },
    { name = "pluggy" },
    { name = "pytest" },
]
sdist = { url = "https://files.pythonhosted.org/packages/b1/51/a849f96e117386044471c8ec2bd6cfebacda285da9525c9106aeb28da671/pytest_cov-7.1.0.tar.gz", hash = "sha256:30674f2b5f6351aa09702a9c8c364f6a01c27aae0c1366ae8016160d1efc56b2", size = 55592, upload-time = "2026-03-21T20:11:16.284Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/9d/7a/d968e294073affff457b041c2be9868a40c1c71f4a35fcc1e45e5493067b/pytest_cov-7.1.0-py3-none-any.whl", hash = "sha256:a0461110b7865f9a271aa1b51e516c9a95de9d696734a2f71e3e78f46e1d4678", size = 22876, upload-time = "2026-03-21T20:11:14.438Z" },
]

[[package]]
name = "python-dateutil"
version = "2.9.0.post0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "six" },
]
sdist = { url = "https://files.pythonhosted.org/packages/66/c0/0c8b6ad9f17a802ee498c46e004a0eb49bc148f2fd230864601a86dcf6db/python-dateutil-2.9.0.post0.tar.gz", hash = "sha256:37dd54208da7e1cd875388217d5e00ebd4179249f90fb72437e91a35459a0ad3", size = 342432, upload-time = "2024-03-01T18:36:20.211Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ec/57/56b9bcc3c9c6a792fcbaf139543cee77261f3651ca9da0c93f5c1221264b/python_dateutil-2.9.0.post0-py2.py3-none-any.whl", hash = "sha256:a8b2bc7bffae282281c8140a97d3aa9c14da0b136dfe83f850eea9a5f7470427", size = 229892, upload-time = "2024-03-01T18:36:18.57Z" },
]

[[package]]
name = "pyyaml"
version = "6.0.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/05/8e/961c0007c59b8dd7729d542c61a4d537767a59645b82a0b521206e1e25c2/pyyaml-6.0.3.tar.gz", hash = "sha256:d76623373421df22fb4cf8817020cbb7ef15c725b9d5e45f17e189bfc384190f", size = 130960, upload-time = "2025-09-25T21:33:16.546Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/d1/33/422b98d2195232ca1826284a76852ad5a86fe23e31b009c9886b2d0fb8b2/pyyaml-6.0.3-cp312-cp312-macosx_10_13_x86_64.whl", hash = "sha256:7f047e29dcae44602496db43be01ad42fc6f1cc0d8cd6c83d342306c32270196", size = 182063, upload-time = "2025-09-25T21:32:11.445Z" },
    { url = "https://files.pythonhosted.org/packages/89/a0/6cf41a19a1f2f3feab0e9c0b74134aa2ce6849093d5517a0c550fe37a648/pyyaml-6.0.3-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:fc09d0aa354569bc501d4e787133afc08552722d3ab34836a80547331bb5d4a0", size = 173973, upload-time = "2025-09-25T21:32:12.492Z" },
    { url = "https://files.pythonhosted.org/packages/ed/23/7a778b6bd0b9a8039df8b1b1d80e2e2ad78aa04171592c8a5c43a56a6af4/pyyaml-6.0.3-cp312-cp312-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:9149cad251584d5fb4981be1ecde53a1ca46c891a79788c0df828d2f166bda28", size = 775116, upload-time = "2025-09-25T21:32:13.652Z" },
    { url = "https://files.pythonhosted.org/packages/65/30/d7353c338e12baef4ecc1b09e877c1970bd3382789c159b4f89d6a70dc09/pyyaml-6.0.3-cp312-cp312-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:5fdec68f91a0c6739b380c83b951e2c72ac0197ace422360e6d5a959d8d97b2c", size = 844011, upload-time = "2025-09-25T21:32:15.21Z" },
    { url = "https://files.pythonhosted.org/packages/8b/9d/b3589d3877982d4f2329302ef98a8026e7f4443c765c46cfecc8858c6b4b/pyyaml-6.0.3-cp312-cp312-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:ba1cc08a7ccde2d2ec775841541641e4548226580ab850948cbfda66a1befcdc", size = 807870, upload-time = "2025-09-25T21:32:16.431Z" },
    { url = "https://files.pythonhosted.org/packages/05/c0/b3be26a015601b822b97d9149ff8cb5ead58c66f981e04fedf4e762f4bd4/pyyaml-6.0.3-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:8dc52c23056b9ddd46818a57b78404882310fb473d63f17b07d5c40421e47f8e", size = 761089, upload-time = "2025-09-25T21:32:17.56Z" },
    { url = "https://files.pythonhosted.org/packages/be/8e/98435a21d1d4b46590d5459a22d88128103f8da4c2d4cb8f14f2a96504e1/pyyaml-6.0.3-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:41715c910c881bc081f1e8872880d3c650acf13dfa8214bad49ed4cede7c34ea", size = 790181, upload-time = "2025-09-25T21:32:18.834Z" },
    { url = "https://files.pythonhosted.org/packages/74/93/7baea19427dcfbe1e5a372d81473250b379f04b1bd3c4c5ff825e2327202/pyyaml-6.0.3-cp312-cp312-win32.whl", hash = "sha256:96b533f0e99f6579b3d4d4995707cf36df9100d67e0c8303a0c55b27b5f99bc5", size = 137658, upload-time = "2025-09-25T21:32:20.209Z" },
    { url = "https://files.pythonhosted.org/packages/86/bf/899e81e4cce32febab4fb42bb97dcdf66bc135272882d1987881a4b519e9/pyyaml-6.0.3-cp312-cp312-win_amd64.whl", hash = "sha256:5fcd34e47f6e0b794d17de1b4ff496c00986e1c83f7ab2fb8fcfe9616ff7477b", size = 154003, upload-time = "2025-09-25T21:32:21.167Z" },
    { url = "https://files.pythonhosted.org/packages/1a/08/67bd04656199bbb51dbed1439b7f27601dfb576fb864099c7ef0c3e55531/pyyaml-6.0.3-cp312-cp312-win_arm64.whl", hash = "sha256:64386e5e707d03a7e172c0701abfb7e10f0fb753ee1d773128192742712a98fd", size = 140344, upload-time = "2025-09-25T21:32:22.617Z" },
    { url = "https://files.pythonhosted.org/packages/d1/11/0fd08f8192109f7169db964b5707a2f1e8b745d4e239b784a5a1dd80d1db/pyyaml-6.0.3-cp313-cp313-macosx_10_13_x86_64.whl", hash = "sha256:8da9669d359f02c0b91ccc01cac4a67f16afec0dac22c2ad09f46bee0697eba8", size = 181669, upload-time = "2025-09-25T21:32:23.673Z" },
    { url = "https://files.pythonhosted.org/packages/b1/16/95309993f1d3748cd644e02e38b75d50cbc0d9561d21f390a76242ce073f/pyyaml-6.0.3-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:2283a07e2c21a2aa78d9c4442724ec1eb15f5e42a723b99cb3d822d48f5f7ad1", size = 173252, upload-time = "2025-09-25T21:32:25.149Z" },
    { url = "https://files.pythonhosted.org/packages/50/31/b20f376d3f810b9b2371e72ef5adb33879b25edb7a6d072cb7ca0c486398/pyyaml-6.0.3-cp313-cp313-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:ee2922902c45ae8ccada2c5b501ab86c36525b883eff4255313a253a3160861c", size = 767081, upload-time = "2025-09-25T21:32:26.575Z" },
    { url = "https://files.pythonhosted.org/packages/49/1e/a55ca81e949270d5d4432fbbd19dfea5321eda7c41a849d443dc92fd1ff7/pyyaml-6.0.3-cp313-cp313-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:a33284e20b78bd4a18c8c2282d549d10bc8408a2a7ff57653c0cf0b9be0afce5", size = 841159, upload-time = "2025-09-25T21:32:27.727Z" },
    { url = "https://files.pythonhosted.org/packages/74/27/e5b8f34d02d9995b80abcef563ea1f8b56d20134d8f4e5e81733b1feceb2/pyyaml-6.0.3-cp313-cp313-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:0f29edc409a6392443abf94b9cf89ce99889a1dd5376d94316ae5145dfedd5d6", size = 801626, upload-time = "2025-09-25T21:32:28.878Z" },
    { url = "https://files.pythonhosted.org/packages/f9/11/ba845c23988798f40e52ba45f34849aa8a1f2d4af4b798588010792ebad6/pyyaml-6.0.3-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:f7057c9a337546edc7973c0d3ba84ddcdf0daa14533c2065749c9075001090e6", size = 753613, upload-time = "2025-09-25T21:32:30.178Z" },
    { url = "https://files.pythonhosted.org/packages/3d/e0/7966e1a7bfc0a45bf0a7fb6b98ea03fc9b8d84fa7f2229e9659680b69ee3/pyyaml-6.0.3-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:eda16858a3cab07b80edaf74336ece1f986ba330fdb8ee0d6c0d68fe82bc96be", size = 794115, upload-time = "2025-09-25T21:32:31.353Z" },
    { url = "https://files.pythonhosted.org/packages/de/94/980b50a6531b3019e45ddeada0626d45fa85cbe22300844a7983285bed3b/pyyaml-6.0.3-cp313-cp313-win32.whl", hash = "sha256:d0eae10f8159e8fdad514efdc92d74fd8d682c933a6dd088030f3834bc8e6b26", size = 137427, upload-time = "2025-09-25T21:32:32.58Z" },
    { url = "https://files.pythonhosted.org/packages/97/c9/39d5b874e8b28845e4ec2202b5da735d0199dbe5b8fb85f91398814a9a46/pyyaml-6.0.3-cp313-cp313-win_amd64.whl", hash = "sha256:79005a0d97d5ddabfeeea4cf676af11e647e41d81c9a7722a193022accdb6b7c", size = 154090, upload-time = "2025-09-25T21:32:33.659Z" },
    { url = "https://files.pythonhosted.org/packages/73/e8/2bdf3ca2090f68bb3d75b44da7bbc71843b19c9f2b9cb9b0f4ab7a5a4329/pyyaml-6.0.3-cp313-cp313-win_arm64.whl", hash = "sha256:5498cd1645aa724a7c71c8f378eb29ebe23da2fc0d7a08071d89469bf1d2defb", size = 140246, upload-time = "2025-09-25T21:32:34.663Z" },
    { url = "https://files.pythonhosted.org/packages/9d/8c/f4bd7f6465179953d3ac9bc44ac1a8a3e6122cf8ada906b4f96c60172d43/pyyaml-6.0.3-cp314-cp314-macosx_10_13_x86_64.whl", hash = "sha256:8d1fab6bb153a416f9aeb4b8763bc0f22a5586065f86f7664fc23339fc1c1fac", size = 181814, upload-time = "2025-09-25T21:32:35.712Z" },
    { url = "https://files.pythonhosted.org/packages/bd/9c/4d95bb87eb2063d20db7b60faa3840c1b18025517ae857371c4dd55a6b3a/pyyaml-6.0.3-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:34d5fcd24b8445fadc33f9cf348c1047101756fd760b4dacb5c3e99755703310", size = 173809, upload-time = "2025-09-25T21:32:36.789Z" },
    { url = "https://files.pythonhosted.org/packages/92/b5/47e807c2623074914e29dabd16cbbdd4bf5e9b2db9f8090fa64411fc5382/pyyaml-6.0.3-cp314-cp314-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:501a031947e3a9025ed4405a168e6ef5ae3126c59f90ce0cd6f2bfc477be31b7", size = 766454, upload-time = "2025-09-25T21:32:37.966Z" },
    { url = "https://files.pythonhosted.org/packages/02/9e/e5e9b168be58564121efb3de6859c452fccde0ab093d8438905899a3a483/pyyaml-6.0.3-cp314-cp314-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:b3bc83488de33889877a0f2543ade9f70c67d66d9ebb4ac959502e12de895788", size = 836355, upload-time = "2025-09-25T21:32:39.178Z" },
    { url = "https://files.pythonhosted.org/packages/88/f9/16491d7ed2a919954993e48aa941b200f38040928474c9e85ea9e64222c3/pyyaml-6.0.3-cp314-cp314-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:c458b6d084f9b935061bc36216e8a69a7e293a2f1e68bf956dcd9e6cbcd143f5", size = 794175, upload-time = "2025-09-25T21:32:40.865Z" },
    { url = "https://files.pythonhosted.org/packages/dd/3f/5989debef34dc6397317802b527dbbafb2b4760878a53d4166579111411e/pyyaml-6.0.3-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:7c6610def4f163542a622a73fb39f534f8c101d690126992300bf3207eab9764", size = 755228, upload-time = "2025-09-25T21:32:42.084Z" },
    { url = "https://files.pythonhosted.org/packages/d7/ce/af88a49043cd2e265be63d083fc75b27b6ed062f5f9fd6cdc223ad62f03e/pyyaml-6.0.3-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:5190d403f121660ce8d1d2c1bb2ef1bd05b5f68533fc5c2ea899bd15f4399b35", size = 789194, upload-time = "2025-09-25T21:32:43.362Z" },
    { url = "https://files.pythonhosted.org/packages/23/20/bb6982b26a40bb43951265ba29d4c246ef0ff59c9fdcdf0ed04e0687de4d/pyyaml-6.0.3-cp314-cp314-win_amd64.whl", hash = "sha256:4a2e8cebe2ff6ab7d1050ecd59c25d4c8bd7e6f400f5f82b96557ac0abafd0ac", size = 156429, upload-time = "2025-09-25T21:32:57.844Z" },
    { url = "https://files.pythonhosted.org/packages/f4/f4/a4541072bb9422c8a883ab55255f918fa378ecf083f5b85e87fc2b4eda1b/pyyaml-6.0.3-cp314-cp314-win_arm64.whl", hash = "sha256:93dda82c9c22deb0a405ea4dc5f2d0cda384168e466364dec6255b293923b2f3", size = 143912, upload-time = "2025-09-25T21:32:59.247Z" },
    { url = "https://files.pythonhosted.org/packages/7c/f9/07dd09ae774e4616edf6cda684ee78f97777bdd15847253637a6f052a62f/pyyaml-6.0.3-cp314-cp314t-macosx_10_13_x86_64.whl", hash = "sha256:02893d100e99e03eda1c8fd5c441d8c60103fd175728e23e431db1b589cf5ab3", size = 189108, upload-time = "2025-09-25T21:32:44.377Z" },
    { url = "https://files.pythonhosted.org/packages/4e/78/8d08c9fb7ce09ad8c38ad533c1191cf27f7ae1effe5bb9400a46d9437fcf/pyyaml-6.0.3-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:c1ff362665ae507275af2853520967820d9124984e0f7466736aea23d8611fba", size = 183641, upload-time = "2025-09-25T21:32:45.407Z" },
    { url = "https://files.pythonhosted.org/packages/7b/5b/3babb19104a46945cf816d047db2788bcaf8c94527a805610b0289a01c6b/pyyaml-6.0.3-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:6adc77889b628398debc7b65c073bcb99c4a0237b248cacaf3fe8a557563ef6c", size = 831901, upload-time = "2025-09-25T21:32:48.83Z" },
    { url = "https://files.pythonhosted.org/packages/8b/cc/dff0684d8dc44da4d22a13f35f073d558c268780ce3c6ba1b87055bb0b87/pyyaml-6.0.3-cp314-cp314t-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:a80cb027f6b349846a3bf6d73b5e95e782175e52f22108cfa17876aaeff93702", size = 861132, upload-time = "2025-09-25T21:32:50.149Z" },
    { url = "https://files.pythonhosted.org/packages/b1/5e/f77dc6b9036943e285ba76b49e118d9ea929885becb0a29ba8a7c75e29fe/pyyaml-6.0.3-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:00c4bdeba853cc34e7dd471f16b4114f4162dc03e6b7afcc2128711f0eca823c", size = 839261, upload-time = "2025-09-25T21:32:51.808Z" },
    { url = "https://files.pythonhosted.org/packages/ce/88/a9db1376aa2a228197c58b37302f284b5617f56a5d959fd1763fb1675ce6/pyyaml-6.0.3-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:66e1674c3ef6f541c35191caae2d429b967b99e02040f5ba928632d9a7f0f065", size = 805272, upload-time = "2025-09-25T21:32:52.941Z" },
    { url = "https://files.pythonhosted.org/packages/da/92/1446574745d74df0c92e6aa4a7b0b3130706a4142b2d1a5869f2eaa423c6/pyyaml-6.0.3-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:16249ee61e95f858e83976573de0f5b2893b3677ba71c9dd36b9cf8be9ac6d65", size = 829923, upload-time = "2025-09-25T21:32:54.537Z" },
    { url = "https://files.pythonhosted.org/packages/f0/7a/1c7270340330e575b92f397352af856a8c06f230aa3e76f86b39d01b416a/pyyaml-6.0.3-cp314-cp314t-win_amd64.whl", hash = "sha256:4ad1906908f2f5ae4e5a8ddfce73c320c2a1429ec52eafd27138b7f1cbe341c9", size = 174062, upload-time = "2025-09-25T21:32:55.767Z" },
    { url = "https://files.pythonhosted.org/packages/f1/12/de94a39c2ef588c7e6455cfbe7343d3b2dc9d6b6b2f40c4c6565744c873d/pyyaml-6.0.3-cp314-cp314t-win_arm64.whl", hash = "sha256:ebc55a14a21cb14062aa4162f906cd962b28e2e9ea38f9b4391244cd8de4ae0b", size = 149341, upload-time = "2025-09-25T21:32:56.828Z" },
]

[[package]]
name = "pyzmq"
version = "27.2.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "cffi", marker = "implementation_name == 'pypy'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/e7/8d/5b3d5631c2f4b4b8862f64cd0c9eb777b5710eeb5125b4be8dd0a200a4c0/pyzmq-27.2.0.tar.gz", hash = "sha256:54d4259d1bfae24ecdb5ca79f7acc2eac6c286a02d6a0ae617797cb45f0726d3", size = 292316, upload-time = "2026-08-20T19:08:21.19Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/57/8a/153532fa53db30e116118164f3af269a1f3966b3e2ba32c89b12fe864bd8/pyzmq-27.2.0-cp312-abi3-macosx_10_15_universal2.whl", hash = "sha256:591c8de5851c5ea372194469fe97587b97c3b641e9a70f31bb3474acbfde0241", size = 1431074, upload-time = "2026-08-20T19:06:40.601Z" },
    { url = "https://files.pythonhosted.org/packages/c8/ef/c08b91248bb90a9efa81fa00ba81b69c157c74d0c5efbb2c319d91babb62/pyzmq-27.2.0-cp312-abi3-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:00e73942ef12cecbc7951c4a9104bb8ffaed742abb13af2da6833d90dd368cef", size = 973915, upload-time = "2026-08-20T19:06:42.037Z" },
    { url = "https://files.pythonhosted.org/packages/b4/78/a3a3a86c2b00fadb92ece1ca4f8f028d62b2ce9ac3526097239ab2d6fba9/pyzmq-27.2.0-cp312-abi3-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:1f8079d0521fe94bbb401fe9407578b28f3701627c8be2c9f7e0c5b77dcb0109", size = 697722, upload-time = "2026-08-20T19:06:43.325Z" },
    { url = "https://files.pythonhosted.org/packages/62/2c/d5828306f795e8d34676d266823b74e2101e0ad3760d12083de3e02abbb2/pyzmq-27.2.0-cp312-abi3-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:dea74fd65f1fc5f7fe167916a473ebe6ed6174e5e5d9de11ea6583661be6cf43", size = 872258, upload-time = "2026-08-20T19:06:44.627Z" },
    { url = "https://files.pythonhosted.org/packages/09/52/51253b78fd8739293e283407eeecb14215c02c71b6519af21f6eed8e69cd/pyzmq-27.2.0-cp312-abi3-manylinux_2_38_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:dcc99ca132b667a4ed750afd42db4ea73288f18425a9b2e3c0af095665c491f5", size = 739591, upload-time = "2026-08-20T19:06:46.214Z" },
    { url = "https://files.pythonhosted.org/packages/e6/3e/142c85b67a4c9678629b0cf6d5125b29663d75be69bfaa57a3cac344d780/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:b8d5f66e4a8246cf77f7b8f7902af64f00553368fa0373c89d99b78f0ad79394", size = 1689031, upload-time = "2026-08-20T19:06:47.612Z" },
    { url = "https://files.pythonhosted.org/packages/0e/ee/0776fb0f98ed1eb74d77240087fef0ab045b6ad15cb09555c6c5134c98ad/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_i686.whl", hash = "sha256:d1526b42a2e725b84ed226f37becedc250c6347594e5ed304e4e9aff68c9aec3", size = 2059547, upload-time = "2026-08-20T19:06:49.064Z" },
    { url = "https://files.pythonhosted.org/packages/aa/0e/ec77f691a4aebe29ab6329f996fb0e0270c876a3016086e3ca6ef733bcae/pyzmq-27.2.0-cp312-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:f707bcf2c1d007d14d70531d4dd7b41060881c73efa845580bf6faaf9ea24d42", size = 1910457, upload-time = "2026-08-20T19:06:50.783Z" },
    { url = "https://files.pythonhosted.org/packages/30/97/1f5530ff4fc271b4597048371d5af972c2baab51be132ba15874e0327a6a/pyzmq-27.2.0-cp312-abi3-win32.whl", hash = "sha256:fdaaa4ea3242f6ad298eb5177eb042aea5c73c30e76d20caee7b15af20d24ec2", size = 563450, upload-time = "2026-08-20T19:06:52.307Z" },
    { url = "https://files.pythonhosted.org/packages/02/8b/b83f7780dad22e0878e4c7bd9158ebd24ed12bc3d5e3a471cd0576f77ded/pyzmq-27.2.0-cp312-abi3-win_amd64.whl", hash = "sha256:2c218c6ab8bc447ba62054b581fd30209689d199c6ecb253f79615ca74a38e12", size = 628633, upload-time = "2026-08-20T19:06:53.809Z" },
    { url = "https://files.pythonhosted.org/packages/52/aa/3918b5ac7f9987bd9c421b065074fd7409ded88f856f2c704a24341877ec/pyzmq-27.2.0-cp312-abi3-win_arm64.whl", hash = "sha256:348d6fd3e4b81ae4580622ea8c2ea60224e84b2ac1b3be4482e6edc7de06e7a3", size = 556006, upload-time = "2026-08-20T19:06:55.242Z" },
    { url = "https://files.pythonhosted.org/packages/83/5e/d0541596b48c5a19f85dcbea83d6673d8e91681cdf853eb194c31fc9766e/pyzmq-27.2.0-cp313-cp313-android_24_arm64_v8a.whl", hash = "sha256:c551b9e2f86dc625fcb1a032c0d68042678caf96a8dd7c28796766b673bd5b52", size = 1127193, upload-time = "2026-08-20T19:06:56.545Z" },
    { url = "https://files.pythonhosted.org/packages/50/9f/8c7411bb283982d46e6d56dca6a095678c87eb0398daead12776d9881ac2/pyzmq-27.2.0-cp313-cp313-android_24_x86_64.whl", hash = "sha256:288cc790da0e3064a14a38ddc56ba169dada8c8af4cb86518db2bcbd380eedbb", size = 1166833, upload-time = "2026-08-20T19:06:58.011Z" },
    { url = "https://files.pythonhosted.org/packages/f9/84/a849161ff88b2de9b991cc8ab332218824741122fdc4fdf222a5b822ac8c/pyzmq-27.2.0-cp314-cp314-android_24_arm64_v8a.whl", hash = "sha256:3d45189c0c3c99f817b7fefff0d32eeef684cf33e1e3c0fc4281515357c54702", size = 1134452, upload-time = "2026-08-20T19:06:59.898Z" },
    { url = "https://files.pythonhosted.org/packages/3c/34/ff4aaff0cfba2a4d7ad1a16ffedc52c6deb89fcf673d455085446b23f215/pyzmq-27.2.0-cp314-cp314-android_24_x86_64.whl", hash = "sha256:d61910b52be5b2cd8b248dbcbe3a1b0275556a7d99fb613fc43323b546e273b8", size = 1167520, upload-time = "2026-08-20T19:07:01.283Z" },
    { url = "https://files.pythonhosted.org/packages/b6/07/42111e9dc1041d78b4443d6eb1b82b027f1a58178dc8a38385effbc72ad5/pyzmq-27.2.0-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:3ab6eb88590e510ab16715c32dbba12000da9bee989fdadd9ee19a234c492eb7", size = 1466289, upload-time = "2026-08-20T19:07:02.738Z" },
    { url = "https://files.pythonhosted.org/packages/4b/b4/def7a478458da78665840564161772e7e938600c32a89f28e8b221b54d2d/pyzmq-27.2.0-cp314-cp314t-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:1ecbdd131b9669f62d3a45afee5527c7ae9f141e4301267f21714c90bd21725f", size = 975868, upload-time = "2026-08-20T19:07:04.155Z" },
    { url = "https://files.pythonhosted.org/packages/38/d5/e3e85f7fea37153097aaff49db9e33093909cc2a7b22c1ac4ebe546600fc/pyzmq-27.2.0-cp314-cp314t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:3146385b94a760236c5eceff468a66a296a716ca98a2e0f9217b1518118466b1", size = 706054, upload-time = "2026-08-20T19:07:05.623Z" },
    { url = "https://files.pythonhosted.org/packages/1c/ef/3b7d9449b223183222bf517245e1e53d5f1ab8c10be8b45f6a301b2f994a/pyzmq-27.2.0-cp314-cp314t-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:9846e881620dd62566ca76a53e384c3f37490faf4b9240aebc7498810dfca853", size = 878984, upload-time = "2026-08-20T19:07:07.153Z" },
    { url = "https://files.pythonhosted.org/packages/be/a5/8b49dbd494f6dcfda69dc4cade322a4b02706ef4e3d30cc366d4e369899f/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:d9527e3dbaef1edaeeb2446fa7379446814a43ade8adc7c4a5ebe69437815ddd", size = 1697489, upload-time = "2026-08-20T19:07:08.945Z" },
    { url = "https://files.pythonhosted.org/packages/da/5a/4bb8280901130c26ea25f0cbb4a6d39d94250860c6b3dbd912f1cf48fca7/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:56b48fa9d478a3af7254f397697a62f5ad3e1bb677e200b2701f0c290d97e5af", size = 2064236, upload-time = "2026-08-20T19:07:10.384Z" },
    { url = "https://files.pythonhosted.org/packages/de/38/f433af66922554adb2b5f79e897018c8e19a90b9eaeb49c4814f8355ebe4/pyzmq-27.2.0-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:bf0b6e4ce1bb089751c504c5493d6b0557eabd02dd21b76e9086cf964234b103", size = 1917424, upload-time = "2026-08-20T19:07:11.909Z" },
    { url = "https://files.pythonhosted.org/packages/36/81/ea1c1ae3f801d96ba2c269e056761ebcfe023476e651d3af2a7817962051/pyzmq-27.2.0-cp314-cp314t-win32.whl", hash = "sha256:fba8afcf265c6e9fbe1594cb045d4765c6c9a7d607653a8196067ef23566b843", size = 591103, upload-time = "2026-08-20T19:07:13.451Z" },
    { url = "https://files.pythonhosted.org/packages/8a/04/149a627707e780fa9f2c1ede3590c14fa6b18b5576d15744342622299a50/pyzmq-27.2.0-cp314-cp314t-win_amd64.whl", hash = "sha256:d1bc1d380a91d954ed5fc9f12915dba014eed0978d2de05ee7ca688bdaac144a", size = 670215, upload-time = "2026-08-20T19:07:15.069Z" },
    { url = "https://files.pythonhosted.org/packages/30/ba/f9c3c1536c41ef3dbf765ea04218990e2056e558f98184ecd883767fc501/pyzmq-27.2.0-cp314-cp314t-win_arm64.whl", hash = "sha256:c7cfb75caa83f5153c687e9d2107f64b5ef0ef0d6edd260d3ff920baaaa69101", size = 582252, upload-time = "2026-08-20T19:07:16.582Z" },
    { url = "https://files.pythonhosted.org/packages/fa/00/78fe097a304a408275747ce43f20428789130b059c5649956277c20f30cf/pyzmq-27.2.0-cp315-cp315-android_24_arm64_v8a.whl", hash = "sha256:c5129a8fe43ecc49b99eb75616603d483a3c2fcaef504988fafe8ea392aea98b", size = 1134295, upload-time = "2026-08-20T19:07:17.94Z" },
    { url = "https://files.pythonhosted.org/packages/f2/83/1c36270658d2ee56e23a3f9ef5fbcb94cbd2f9fe966a6641f2f38e697162/pyzmq-27.2.0-cp315-cp315-android_24_x86_64.whl", hash = "sha256:baa2ce3485145653194d6c8c5beedd1e9f0bf46a0919c9fa2fe2204fc35b74d9", size = 1167492, upload-time = "2026-08-20T19:07:19.476Z" },
    { url = "https://files.pythonhosted.org/packages/58/b2/f0ae223438d7faa991f6feefdc823815f11cc604f898738376b59fd96515/pyzmq-27.2.0-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:e1ed46048d1920cabc96d952a0d5cfe4127ad8db572c335aae4e3c57b9278d7f", size = 1465992, upload-time = "2026-08-20T19:07:20.941Z" },
    { url = "https://files.pythonhosted.org/packages/59/46/fb56f3f37a6a0937b0e1d2885e808b5eedc171320bac85573cfae78fa9bc/pyzmq-27.2.0-cp315-cp315t-manylinux2014_i686.manylinux_2_17_i686.whl", hash = "sha256:e0fa0bc6b1a184aee59b32efcd1b7f0e6d5b8f9387799e4c16a4cb66a86747d6", size = 976118, upload-time = "2026-08-20T19:07:22.577Z" },
    { url = "https://files.pythonhosted.org/packages/21/82/a2c9bfd7c4d34eea1278493cd041bc000d41acb4463c89ceaad29dc813b6/pyzmq-27.2.0-cp315-cp315t-manylinux_2_26_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:0f4bd6743e8bf854c3bfce892dd6578a514aabf128e37a4b2eafcf01856f7e44", size = 705968, upload-time = "2026-08-20T19:07:24.019Z" },
    { url = "https://files.pythonhosted.org/packages/d6/12/b906b269116b6591dc15c0acc5d04c043957c8a531d336999731f4b1d899/pyzmq-27.2.0-cp315-cp315t-manylinux_2_26_x86_64.manylinux_2_28_x86_64.whl", hash = "sha256:95369ed6626afcfe2ac89832fb1b917c077fbeb905fbbe5d918349ce0222b89b", size = 879011, upload-time = "2026-08-20T19:07:25.428Z" },
    { url = "https://files.pythonhosted.org/packages/12/13/f96359534bfb77651c15f1fbfc4bfdd7ec3489d23f434706d39598dd0dcd/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:40124779c3a56ad5d91902df1ff89159cb414b6c1a0ee697abcc66cf5e6db62d", size = 1697496, upload-time = "2026-08-20T19:07:26.821Z" },
    { url = "https://files.pythonhosted.org/packages/21/b4/2c007ae5f2fe5eca86cbfbc874ed86b5135f2f7812615dfd78606d3c93f6/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:ec8a318dfc27c7d946651b3d9e8025d5734f30c168a822195601827207bac09b", size = 2064347, upload-time = "2026-08-20T19:07:28.315Z" },
    { url = "https://files.pythonhosted.org/packages/9b/88/767af3a6630c15215f3a66700ec79598a375edd1fdc9d75a3ad522178c01/pyzmq-27.2.0-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:88c0fac061bac269076edeb3a209acefc96cd6167c239daf1c2b404ac48d7012", size = 1917360, upload-time = "2026-08-20T19:07:29.693Z" },
    { url = "https://files.pythonhosted.org/packages/35/c1/80dd2d20d6e57bc68e1dce1e84bf3e76c9577c1bf728199985c8b4ea0fd1/pyzmq-27.2.0-cp315-cp315t-win32.whl", hash = "sha256:ac126d48cf18aa955daabef43bf0009ff76ad4deee437d09ecf15388214b5beb", size = 591073, upload-time = "2026-08-20T19:07:31.341Z" },
    { url = "https://files.pythonhosted.org/packages/f8/b5/33b781666f3f52ae834bc9c8e38f4f0483a826c5a91cccc993292007bf10/pyzmq-27.2.0-cp315-cp315t-win_amd64.whl", hash = "sha256:edce90a1e588ec63adbf612cc0ad582de4169cd216c7ae53c15f42a2ee902f35", size = 670701, upload-time = "2026-08-20T19:07:32.895Z" },
    { url = "https://files.pythonhosted.org/packages/6e/97/bc4f0edefb992df4fdebcf9f0cc40f631cd4ed277e1ed59ef2cd99a5c8c5/pyzmq-27.2.0-cp315-cp315t-win_arm64.whl", hash = "sha256:a843094b4d3d633bc3623e47a2ff50742d6af02bc1f7606aa2e67e971e21878d", size = 581985, upload-time = "2026-08-20T19:07:34.19Z" },
]

[[package]]
name = "referencing"
version = "0.37.0"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "attrs" },
    { name = "rpds-py" },
    { name = "typing-extensions", marker = "python_full_version < '3.13'" },
]
sdist = { url = "https://files.pythonhosted.org/packages/22/f5/df4e9027acead3ecc63e50fe1e36aca1523e1719559c499951bb4b53188f/referencing-0.37.0.tar.gz", hash = "sha256:44aefc3142c5b842538163acb373e24cce6632bd54bdb01b21ad5863489f50d8", size = 78036, upload-time = "2025-10-13T15:30:48.871Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/2c/58/ca301544e1fa93ed4f80d724bf5b194f6e4b945841c5bfd555878eea9fcb/referencing-0.37.0-py3-none-any.whl", hash = "sha256:381329a9f99628c9069361716891d34ad94af76e461dcb0335825aecc7692231", size = 26766, upload-time = "2025-10-13T15:30:47.625Z" },
]

[[package]]
name = "rpds-py"
version = "2026.6.3"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/aa/2a/9618a122aeb2a169a28b03889a2995fe297588964333d4a7d67bdf46e147/rpds_py-2026.6.3.tar.gz", hash = "sha256:1cebd1337c242e4ec2293e541f712b2da849b29f48f0c293684b71c0632625d4", size = 64051, upload-time = "2026-06-30T07:17:53.009Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/5c/be/2e8974163072e7bab7df1a5acd54c4498e75e35d6d18b864d3a9d5dadc92/rpds_py-2026.6.3-cp312-cp312-macosx_10_12_x86_64.whl", hash = "sha256:a0811d33247c3d6128a3001d763f2aa056bb3425204335400ac54f89eec3a0d0", size = 343691, upload-time = "2026-06-30T07:15:14.96Z" },
    { url = "https://files.pythonhosted.org/packages/a4/73/319dfa745dd668efe89309141ded489126461fcecd2b8f3a3cda185129b6/rpds_py-2026.6.3-cp312-cp312-macosx_11_0_arm64.whl", hash = "sha256:538949e262e46caa31ac01bdb3c1e8f642622922cacbabbae6a8445d9dc33eaf", size = 338542, upload-time = "2026-06-30T07:15:16.267Z" },
    { url = "https://files.pythonhosted.org/packages/21/63/4239893be1c4d09b709b1a8f6be4188f0870084ff547f46606b8a75f1b03/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:55927d532399c2c646100ff7feb48eaa940ad70f42cd68e1328f3ded9f81ca24", size = 368180, upload-time = "2026-06-30T07:15:17.62Z" },
    { url = "https://files.pythonhosted.org/packages/1c/ca/9c5de382225234ceb37b1844ebdb140db12b2a278bb9efe2fcd19f6c82ce/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:f56f1695bc5c0871cbc33dc0130fcf503aab0c57dcc5a6700a4f49eba4f2652e", size = 375067, upload-time = "2026-06-30T07:15:18.952Z" },
    { url = "https://files.pythonhosted.org/packages/87/dc/863f69d1bf04ade34b7fe0d59b9fdf6f0135fe2d7cbca74f1d665589559d/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:270b293dae9058fc9fcedab50f13cebf46fb8ed1d1d54e0521a9da5d6b211975", size = 490509, upload-time = "2026-06-30T07:15:20.434Z" },
    { url = "https://files.pythonhosted.org/packages/ce/ef/eac16a12048b45ec7c7fa94f2be3438a5f26bf9cc8580b18a1cfd609b7f6/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:127565fead0a10943b282957bd5447804ff3160ad79f2ad2635e6d249e380680", size = 382754, upload-time = "2026-06-30T07:15:21.831Z" },
    { url = "https://files.pythonhosted.org/packages/04/8f/d2f3f532616be4d06c316ef119683e832bd3d41e112bf3a88f4151c95b17/rpds_py-2026.6.3-cp312-cp312-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:ecabd69db66de867690f9797f2f8fa27ba501bbc24540cbdbdc649cd15888ba6", size = 366189, upload-time = "2026-06-30T07:15:23.371Z" },
    { url = "https://files.pythonhosted.org/packages/e3/29/41a7b0e98a4b44cd676ab7598419623373eb43b20be68c084935c1a8cf88/rpds_py-2026.6.3-cp312-cp312-manylinux_2_31_riscv64.whl", hash = "sha256:58eadac9cd119677b60e1cf8ac4052f35949d71b8a9e5556efccbe82533cf22a", size = 377750, upload-time = "2026-06-30T07:15:24.659Z" },
    { url = "https://files.pythonhosted.org/packages/2e/05/ecda0bec46f9a1565090bcdc941d023f6a25aff85fda28f89f8d19878152/rpds_py-2026.6.3-cp312-cp312-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:7491ee23305ac3eb59e492b6945881f5cd77a6f731061a3f25b77fd40f9e99a4", size = 395576, upload-time = "2026-06-30T07:15:25.987Z" },
    { url = "https://files.pythonhosted.org/packages/68/a8/6ed52f03ee6cb854ce78785cc9a9a672eb880e83fd7224d471f667d151f1/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_aarch64.whl", hash = "sha256:2c99f7e8ccb3dd6e3e4bfeac657a7b208c9bac8075f4b078c02d7404c34107fa", size = 543807, upload-time = "2026-06-30T07:15:27.356Z" },
    { url = "https://files.pythonhosted.org/packages/8f/d6/156c0d3eea27ba09b92562ba2364ba124c0a061b199e17eac637cd25a5e2/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_i686.whl", hash = "sha256:62698275682bf121181861295c9181e789030a2d516071f5b8f3c23c170cd0fc", size = 611187, upload-time = "2026-06-30T07:15:28.931Z" },
    { url = "https://files.pythonhosted.org/packages/f1/31/774212ed989c62f7f310220089f9b0a3fb8f40f5443d1727abd5d9f52bc9/rpds_py-2026.6.3-cp312-cp312-musllinux_1_2_x86_64.whl", hash = "sha256:a214c993455f99a89aaeadc9b21241900037adc9d97203e374d75513c5911822", size = 573030, upload-time = "2026-06-30T07:15:30.553Z" },
    { url = "https://files.pythonhosted.org/packages/c9/50/22f73127a41f1ce4f87fe39aadfb9a126345801c274aa93ae88456249327/rpds_py-2026.6.3-cp312-cp312-win32.whl", hash = "sha256:501f9f04a588d6a09179368c57071301445191767c64e4b52a6aa9871f1ef5ed", size = 202185, upload-time = "2026-06-30T07:15:32.027Z" },
    { url = "https://files.pythonhosted.org/packages/04/3a/f0ee4d4dde9d3b69dedf1b5f74e7a40017046d55052d173e418c6a94f960/rpds_py-2026.6.3-cp312-cp312-win_amd64.whl", hash = "sha256:2c958bf94822e9290a40aaf2a822d4bc5c88099093e3948ad6c571eca9272e5f", size = 220394, upload-time = "2026-06-30T07:15:33.359Z" },
    { url = "https://files.pythonhosted.org/packages/f3/83/3382fe37f809b59f02aac04dbc4e765b480b46ee0227ed516e3bdc4d3dfc/rpds_py-2026.6.3-cp312-cp312-win_arm64.whl", hash = "sha256:22bffe6042b9bcb0822bcd1955ec00e245daf17b4344e4ed8e9551b976b63e96", size = 215753, upload-time = "2026-06-30T07:15:34.778Z" },
    { url = "https://files.pythonhosted.org/packages/a4/9e/b818ee580026ec578138e961027a68820c40afeb1ec8f6819b54fb99e196/rpds_py-2026.6.3-cp313-cp313-macosx_10_12_x86_64.whl", hash = "sha256:3cfe765c1da0072636ca06628261e0ea05688e160d5c8a03e0217c3854037223", size = 343012, upload-time = "2026-06-30T07:15:36.005Z" },
    { url = "https://files.pythonhosted.org/packages/f3/6b/686d9dc4359a8f163cfbbf89ee0b4e586431de22fe8248edb63a8cf50d49/rpds_py-2026.6.3-cp313-cp313-macosx_11_0_arm64.whl", hash = "sha256:f4d78253f6996be4901669ad25319f842f740eccf4d58e3c7f3dd39e6dde1d8f", size = 338203, upload-time = "2026-06-30T07:15:37.462Z" },
    { url = "https://files.pythonhosted.org/packages/9e/9b/069aa329940f8207615e091f5eedbbd40e1e15eac68a0790fd05ccdf796c/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:54f45a148e28767bf343d33a684693c70e451c6f4c0e9904709a723fafbdfc1f", size = 367984, upload-time = "2026-06-30T07:15:39.008Z" },
    { url = "https://files.pythonhosted.org/packages/14/db/34c203e4becff3703e4d3bc121842c00b8689197f398161203a880052f4e/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:842e7b070435622248c7a2c44ae53fa1440e073cc3023bc919fed570884097a7", size = 374815, upload-time = "2026-06-30T07:15:40.253Z" },
    { url = "https://files.pythonhosted.org/packages/ee/7d/8071067d2cc453d916ad836e828c943f575e8a44612537759002a1e07381/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:8020133a74bd81b4572dd8e4be028a6b1ebcd70e6726edc3918008c08bee6ee6", size = 490545, upload-time = "2026-06-30T07:15:41.729Z" },
    { url = "https://files.pythonhosted.org/packages/a3/42/da06c5aa8f0484ff07f270787434204d9f4535e2f8c3b51ed402267e63c3/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:cdc7e35386f3847df728fbcb5e887e2d79c19e2fa1eba9e51b6621d23e3243af", size = 382828, upload-time = "2026-06-30T07:15:43.327Z" },
    { url = "https://files.pythonhosted.org/packages/57/d7/fe978efc2ae50abe48eb7464668ea99f53c010c60aeebb7b35ad27f23661/rpds_py-2026.6.3-cp313-cp313-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:acac386b453c2516111b50985d60ce46e7fadb5ea71ae7b25f4c946935bf27cf", size = 365678, upload-time = "2026-06-30T07:15:44.992Z" },
    { url = "https://files.pythonhosted.org/packages/69/9d/1d8922e1990b2a6eb532b6ff53d3e73d2b3bbffc84116c75826bee73dfc6/rpds_py-2026.6.3-cp313-cp313-manylinux_2_31_riscv64.whl", hash = "sha256:425560c6fa0415f27261727bb20bd097568485e5eb0c121f1949417d1c516885", size = 377811, upload-time = "2026-06-30T07:15:46.523Z" },
    { url = "https://files.pythonhosted.org/packages/b1/3d/198dceafb4fb034a6a47347e1b0735d34e0bd4a50be4e898d408ee66cb14/rpds_py-2026.6.3-cp313-cp313-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:a550fb4950a06dde3beb4721f5ad4b25bf4513784665b0a8522c792e2bd822a4", size = 395382, upload-time = "2026-06-30T07:15:47.955Z" },
    { url = "https://files.pythonhosted.org/packages/1f/f1/13968e49655d40b6b19d8b9140296bbc6f1d86b3f0f6c346cf9f1adddf4b/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_aarch64.whl", hash = "sha256:4f4bca01b63096f606e095734dd56e74e175f94cfbf24ff3d63281cec61f7bb7", size = 543832, upload-time = "2026-06-30T07:15:49.33Z" },
    { url = "https://files.pythonhosted.org/packages/ac/ab/289bcb1b90bd3e40a2900c561fa0e2087345ecbb094f0b870f2345142b7c/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_i686.whl", hash = "sha256:ccffae9a092a00deb7efd545fe5e2c33c33b88e7c054337e9a74c179347d0b7d", size = 611011, upload-time = "2026-06-30T07:15:50.847Z" },
    { url = "https://files.pythonhosted.org/packages/1e/16/5043105e679436ccfbc8e5e0dd2d663ed18a8b8113515fd06a5e5d77c83e/rpds_py-2026.6.3-cp313-cp313-musllinux_1_2_x86_64.whl", hash = "sha256:1cf01971c4f2c5553b772a542e4aaf191789cd331bc2cd4ff0e6e65ba49e1e97", size = 572431, upload-time = "2026-06-30T07:15:52.394Z" },
    { url = "https://files.pythonhosted.org/packages/85/ed/adab103321c0a6565d5ae1c2998349bc3ee175b82ccc5ae8fc04cc413075/rpds_py-2026.6.3-cp313-cp313-win32.whl", hash = "sha256:8c3d1e9c15b9d51ca0391e13da1a25a0a4df3c58a37c9dc368e0736cf7f69df0", size = 201710, upload-time = "2026-06-30T07:15:53.894Z" },
    { url = "https://files.pythonhosted.org/packages/7b/ed/a03b09668e74e5dabbf2e211f6468e1820c0552f7b0500082da31841bf7b/rpds_py-2026.6.3-cp313-cp313-win_amd64.whl", hash = "sha256:9250a9a0a6fd4648b3f868da8d91a4c52b5811a62df58e753d50ae4454a36f80", size = 219454, upload-time = "2026-06-30T07:15:55.25Z" },
    { url = "https://files.pythonhosted.org/packages/27/17/b8642c12930b71bc2b25831f6708ccf0f75abcd11883932ec9ce54ba3a78/rpds_py-2026.6.3-cp313-cp313-win_arm64.whl", hash = "sha256:900a67df3fd1660b035a4761c4ce73c382ea6b35f90f9863c36c6fd8bf8b09bb", size = 215063, upload-time = "2026-06-30T07:15:56.573Z" },
    { url = "https://files.pythonhosted.org/packages/b6/36/7fbe9dcdaf857fb3f63c2a2284b62492d95f5e8334e947e5fb6e7f68c9be/rpds_py-2026.6.3-cp314-cp314-macosx_10_12_x86_64.whl", hash = "sha256:931908d9fc855d8f74783377822be318edb6dcb19e47169dc038f9a1bf60b06e", size = 344510, upload-time = "2026-06-30T07:15:57.921Z" },
    { url = "https://files.pythonhosted.org/packages/ba/54/f785cc3d3f60839ca57a5af4927a9f347b07b2799c373fc20f7949f87c7e/rpds_py-2026.6.3-cp314-cp314-macosx_11_0_arm64.whl", hash = "sha256:d7469697dce35be237db177d42e2a2ee26e6dcc5fc052078a6fefabd288c6edd", size = 339495, upload-time = "2026-06-30T07:15:59.238Z" },
    { url = "https://files.pythonhosted.org/packages/63/ef/d4cdaf309e6b095b43597103cf8c0b951d6cca2acce68c474f75ec12e0c7/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:bcfbcf66006befb9fd2aeaa9e01feaf881b4dc330a02ba07d2322b1c11be7b5d", size = 369454, upload-time = "2026-06-30T07:16:01.021Z" },
    { url = "https://files.pythonhosted.org/packages/96/4a/9559a68b7ee15db09d7981212e8c2e219d2a1d6d4faa0391d813c3496a36/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:847927daf4cffbd4e90e42bc890069897101edd015f956cb8721b3473372edda", size = 374583, upload-time = "2026-06-30T07:16:02.287Z" },
    { url = "https://files.pythonhosted.org/packages/ef/75/8964aa7d2c6e8ac43eba8eb6e6b0fdda1f46d39f2fc3e6aa9f2cb17f485d/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:aca6c1ef08a82bfe327cc156da694660f599923e2e6665b6d81c9c2d0ac9ffc8", size = 492919, upload-time = "2026-06-30T07:16:03.723Z" },
    { url = "https://files.pythonhosted.org/packages/8f/97/6908094ac804115e65aedfd90f1b5fee4eebebd3f6c4cfc5419939267565/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:ae50181a047c871561212bb97f7932a2d45fb53e947bd9b57ebad85b529cbc53", size = 383725, upload-time = "2026-06-30T07:16:05.305Z" },
    { url = "https://files.pythonhosted.org/packages/d1/9c/0d1fdc2e7aba23e290d603bc494e97bd205bae262ce33c6b32a69768ed5e/rpds_py-2026.6.3-cp314-cp314-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:dc319e5a1de4b6913aac94bf6a2f9e847371e0a140a43dd4991db1a09bc2d504", size = 367255, upload-time = "2026-06-30T07:16:07.086Z" },
    { url = "https://files.pythonhosted.org/packages/c4/fe/f0209ca4a9ed074bc8acb44dfd0e81c3122e94c9689f5645b7973a866719/rpds_py-2026.6.3-cp314-cp314-manylinux_2_31_riscv64.whl", hash = "sha256:e4316bf32babbed84e691e352faf967ce2f0f024174a8643c37c94a1080374fc", size = 379060, upload-time = "2026-06-30T07:16:08.525Z" },
    { url = "https://files.pythonhosted.org/packages/c6/8d/f1cc54c616b9d8897de8738aac148d20afca93f68187475fe194d09a71b9/rpds_py-2026.6.3-cp314-cp314-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:8c6e5a2f750cc71c3e3b11d71661f21d6f9bc6cebc6564b1466417a1ec03ec77", size = 395960, upload-time = "2026-06-30T07:16:09.989Z" },
    { url = "https://files.pythonhosted.org/packages/fb/04/aafff00f73aeca2945f734f1d483c64ab8f472d0864ab02377fd8e89c3b2/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_aarch64.whl", hash = "sha256:4470ce197d4090875cf6affbf1f853338387428df97c4fb7b7106317b8214698", size = 545356, upload-time = "2026-06-30T07:16:11.816Z" },
    { url = "https://files.pythonhosted.org/packages/fd/cc/e229663b9e4ddac5a4acbe9085dd80a71af2a5d356b8b39d6bff233f24b0/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_i686.whl", hash = "sha256:ea964164cc9afa72d4d9b23cc28dafae93693c0a53e0b42acbff15b22c3f9ddd", size = 612319, upload-time = "2026-06-30T07:16:13.586Z" },
    { url = "https://files.pythonhosted.org/packages/e3/7a/8a0e6d3e6cd066af108b71b43122c3fe158dd9eb86acac626593a2582eb1/rpds_py-2026.6.3-cp314-cp314-musllinux_1_2_x86_64.whl", hash = "sha256:639c8929aa0afe81be836b04de888460d6bed38b9c54cfc18da8f6bfabf5af5d", size = 573508, upload-time = "2026-06-30T07:16:15.23Z" },
    { url = "https://files.pythonhosted.org/packages/87/03/2a69ab618a789cf6cf85c86bb844c62d090e700ab1a2aa676b3741b6c516/rpds_py-2026.6.3-cp314-cp314-win32.whl", hash = "sha256:882076c00c0a608b131187055ddc5ae29f2e7eaf870d6168980420d58528a5c8", size = 202504, upload-time = "2026-06-30T07:16:16.893Z" },
    { url = "https://files.pythonhosted.org/packages/85/62/a3892ba945f4e24c78f352e5de3c7620d8479f73f211406a97263d13c7d2/rpds_py-2026.6.3-cp314-cp314-win_amd64.whl", hash = "sha256:0be972be84cfcaf46c8c6edf690ca0f154ac17babf1f6a955a51579b34ad2dc5", size = 220380, upload-time = "2026-06-30T07:16:18.108Z" },
    { url = "https://files.pythonhosted.org/packages/3d/e7/c2bd44dc831931815ad11ebb5f430b5a0a4d3caa9de837107876c30c3432/rpds_py-2026.6.3-cp314-cp314-win_arm64.whl", hash = "sha256:2a9c6f195058cb45335e8cc3802745c603d716eb96bc9625950c1aac71c0c703", size = 215976, upload-time = "2026-06-30T07:16:19.654Z" },
    { url = "https://files.pythonhosted.org/packages/79/9c/fff7b74bce9a091ec9a012a03f9ff5f69364eaf9451060dfc4486da2ffdd/rpds_py-2026.6.3-cp314-cp314t-macosx_10_12_x86_64.whl", hash = "sha256:f90938e92afda60266da758ee7d363447f7f0138c9559f9e1811629580582d90", size = 346840, upload-time = "2026-06-30T07:16:21.268Z" },
    { url = "https://files.pythonhosted.org/packages/e9/44/77bcb1168b33704908295533d27f10eb811e9e3e193e8993dc99572211d3/rpds_py-2026.6.3-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:ec829541c45bca16e61c7ae50c20501f213605beb75d1aba91a6ee37fbbb56a4", size = 340282, upload-time = "2026-06-30T07:16:22.875Z" },
    { url = "https://files.pythonhosted.org/packages/87/3c/7a9081c7c9e645b39efe19e4ffbeccd80add246327cd9b888aecffd72317/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:afd70d95892096cdb26f15a00c45907b17817577aa8d1c76b2dcc2788391f9e9", size = 370403, upload-time = "2026-06-30T07:16:24.415Z" },
    { url = "https://files.pythonhosted.org/packages/f7/69/af47021eb7dad6ff3396cb001c08f0f3c4d06c20253f75be6421a59fe6b7/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:29dfa0533a5d4c94d4dfa1b694fcb56c9c63aad8330ffdd816fd225d0a7a162f", size = 376055, upload-time = "2026-06-30T07:16:26.111Z" },
    { url = "https://files.pythonhosted.org/packages/81/fc/a3bcf517084396a6dd258c592567a3c011ba4557f2fde23dceaf26e74f2e/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:af05d726809bff6b141be124d4c7ce998f9c9c7f30edb1f46c07aa103d540b41", size = 494419, upload-time = "2026-06-30T07:16:27.596Z" },
    { url = "https://files.pythonhosted.org/packages/c9/eb/13d529d1788135425c7bf207f8463458ca5d92e43f3f701365b83e9dffc1/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:9826217f048f620d9a712672818bf231442c1b35d96b227a07eabd11b4bb6945", size = 384848, upload-time = "2026-06-30T07:16:29.183Z" },
    { url = "https://files.pythonhosted.org/packages/8e/f4/b7ac49f30013aba8f7b9566b1dd07e81de95e708c1374b7bacc5b9bc5c9c/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:536bceea4fa4acf7e1c61da2b5786304367c816c8895be71b8f537c480b0ea1f", size = 371369, upload-time = "2026-06-30T07:16:30.912Z" },
    { url = "https://files.pythonhosted.org/packages/31/86/6260bafa622f788b07ddec0e52d810305c8b9b0b8c27f58a2ab04bf62b4f/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_31_riscv64.whl", hash = "sha256:bc0011654b91cc4fb2ae701bec0a0ba1e552c0714247fa7af6c59e0ccfa3a4e1", size = 379673, upload-time = "2026-06-30T07:16:32.486Z" },
    { url = "https://files.pythonhosted.org/packages/19/c3/03f1ee79a047b48daeca157c89a18509cde22b6b951d642b9b0af1be660a/rpds_py-2026.6.3-cp314-cp314t-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:539d75de9e0d536c84ff18dfeb805398e58227001ce09231a26a08b9aed1ee0e", size = 397500, upload-time = "2026-06-30T07:16:34.471Z" },
    { url = "https://files.pythonhosted.org/packages/f0/95/8ed0cd8c377dca12aea498f119fe639fc474d1461545c39d2b5872eb1c0f/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:166cf54d9f44fc6ceb53c7860258dde44a81406646de79f8ed3234fca3b6e538", size = 545978, upload-time = "2026-06-30T07:16:36.45Z" },
    { url = "https://files.pythonhosted.org/packages/d3/f2/0eb57f0eaa83f8fc152a7e03de968ab77e1f00732bebc892b190c6eebde7/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_i686.whl", hash = "sha256:d34c20167764fbcf927194d532dd7e0c56772f0a5f943fa5ef9e9afbba8fb9db", size = 613350, upload-time = "2026-06-30T07:16:38.213Z" },
    { url = "https://files.pythonhosted.org/packages/5b/de/e0674bdbc3ef7634989b3f854c3f34bc1f587d36e5bfdc5c378d57034619/rpds_py-2026.6.3-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:ea7bb13b7c9a29791f87a0387ba7d3ad3a6d783d827e4d3f27b40a0ff44495e2", size = 576486, upload-time = "2026-06-30T07:16:39.797Z" },
    { url = "https://files.pythonhosted.org/packages/f2/f6/21101359743cd136ada781e8210a85769578422ba460672eea0e29739200/rpds_py-2026.6.3-cp314-cp314t-win32.whl", hash = "sha256:6de4744d05bd1aa1be4ed7ea1189e3979196808008113bbbf899a460966b925e", size = 201068, upload-time = "2026-06-30T07:16:41.316Z" },
    { url = "https://files.pythonhosted.org/packages/a6/b2/9574d4d44f7760c2aa32d92a0a4f41698e33f5b204a0bf5c9758f52c79d5/rpds_py-2026.6.3-cp314-cp314t-win_amd64.whl", hash = "sha256:c7b9a2f8f4d8e90af72571d3d495deebdd7e3c75451f5b41719aee166e940fc2", size = 220600, upload-time = "2026-06-30T07:16:43.091Z" },
    { url = "https://files.pythonhosted.org/packages/08/ae/f23a2697e6ee6340a578b0f136be6483657bef0c6f9497b752bb5c0964bb/rpds_py-2026.6.3-cp315-cp315-macosx_10_12_x86_64.whl", hash = "sha256:e059c5dde6452b44424bd1834557556c226b57781dee1227af23518459722b13", size = 344726, upload-time = "2026-06-30T07:16:44.5Z" },
    { url = "https://files.pythonhosted.org/packages/c3/63/e7b3a1a5358dd32c930a1062d8e15b67fd6e8922e81df9e91706d66ee5c8/rpds_py-2026.6.3-cp315-cp315-macosx_11_0_arm64.whl", hash = "sha256:2f7c26fbc5acd2522b95d4177fe4710ffd8e9b20529e703ffbf8db4d93903f05", size = 339587, upload-time = "2026-06-30T07:16:46.255Z" },
    { url = "https://files.pythonhosted.org/packages/ec/64/10a85681916ca55fffb91b0a211f84e34297c109243484dd6394660a8a7c/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:a3086b538543802f84c843911242db20447de00d8752dd0efc936dbcf02218ba", size = 369585, upload-time = "2026-06-30T07:16:48.101Z" },
    { url = "https://files.pythonhosted.org/packages/76/c2/baf95c7c38823e12ba34407c5f5767a89e5cf2233895e56f608167ae9493/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:8f2e5c5ee828d42cb11760761c0af6507927bec42d0ad5458f97c9203b054617", size = 375479, upload-time = "2026-06-30T07:16:49.93Z" },
    { url = "https://files.pythonhosted.org/packages/6a/94/0aad06c72d65101e11d33528d438cda99a39ce0da99466e156158f2541d3/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:ed0c1e5d10cdc7135537988c74a0188da68e2f3c30813ba3744ab1e42e0480f9", size = 492418, upload-time = "2026-06-30T07:16:51.641Z" },
    { url = "https://files.pythonhosted.org/packages/b5/17/de3f5a479a1f056535d7489819639d8cd591ea6281d700390b43b1abd745/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:8c2642a7603ec0b16ed77da4555db3b4b472341904873788327c0b0d7b95f1bb", size = 384123, upload-time = "2026-06-30T07:16:53.622Z" },
    { url = "https://files.pythonhosted.org/packages/46/7d/bf09bd1b145bb2671c03e1e6d1ab8651858d90d8c7dfeadd85a37a934fd8/rpds_py-2026.6.3-cp315-cp315-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:8e4320744c1ffdd95a603def63344bfab2d33edeab301c5007e7de9f9f5b3885", size = 367351, upload-time = "2026-06-30T07:16:55.241Z" },
    { url = "https://files.pythonhosted.org/packages/a3/ea/1bb734f314b8be319149ddee80b18bd41372bdcfbdf88d28131c0cd37719/rpds_py-2026.6.3-cp315-cp315-manylinux_2_31_riscv64.whl", hash = "sha256:a9f4645593036b81bbdb36b9c8e0ea0d1c3fee968c4d59db0344c14087ef143a", size = 378827, upload-time = "2026-06-30T07:16:56.841Z" },
    { url = "https://files.pythonhosted.org/packages/4b/93/d9611e5b25e26df9a3649813ed66193ace9347a7c7fc4ab7cf70e94851c0/rpds_py-2026.6.3-cp315-cp315-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:e55d236be29255554da47abe5c577637db7c24a02b8b46f0ca9524c855801868", size = 395966, upload-time = "2026-06-30T07:16:58.557Z" },
    { url = "https://files.pythonhosted.org/packages/c3/cb/99d77e16e5534ae1d90629bbe419ba6ee170833a6a85e3aa1cc41726fbbc/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_aarch64.whl", hash = "sha256:24e9c5386e16669b674a69c156c8eeefcb578f3b3397b713b08e6d60f3c7b187", size = 545680, upload-time = "2026-06-30T07:17:00.164Z" },
    { url = "https://files.pythonhosted.org/packages/59/15/11a29755f790cef7a2f755e8e14f4f0c33f39489e1893a632a2eee59672b/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_i686.whl", hash = "sha256:c60924535c75f1566b6eb75b5c31a48a43fef04fa2d0d201acbad8a9969c6107", size = 611853, upload-time = "2026-06-30T07:17:01.962Z" },
    { url = "https://files.pythonhosted.org/packages/68/86/0c27547e21644da938fb530f7e1a8148dd24d02db07e7a5f2567a17ce710/rpds_py-2026.6.3-cp315-cp315-musllinux_1_2_x86_64.whl", hash = "sha256:38a2fea2787428f811719ceb9114cb78964a3138838320c29ac39526c79c16ba", size = 573715, upload-time = "2026-06-30T07:17:03.693Z" },
    { url = "https://files.pythonhosted.org/packages/29/71/4d8fcf700931815594bce892255bbd973b94efaf0fc1932b0590df18d886/rpds_py-2026.6.3-cp315-cp315-win32.whl", hash = "sha256:d483fe17f01ad64b7bf7cc38fcefff1ca9fb83f8c2b2542b68f97ffe0611b369", size = 202864, upload-time = "2026-06-30T07:17:05.746Z" },
    { url = "https://files.pythonhosted.org/packages/eb/62/b577562de0edbb55b2be85ce5fd09c33e386b9b13eee09833af4240fd5c4/rpds_py-2026.6.3-cp315-cp315-win_amd64.whl", hash = "sha256:67e3a721ffc5d8d2210d3671872298c4a84e4b8035cfe42ffd7cde35d772b146", size = 220430, upload-time = "2026-06-30T07:17:07.471Z" },
    { url = "https://files.pythonhosted.org/packages/c8/95/d6d0b2509825141eef60669a5739eec88dbc6a48053d6c92993a5704defe/rpds_py-2026.6.3-cp315-cp315-win_arm64.whl", hash = "sha256:6e84adbcf4bf841aed8116a8264b9f50b4cb3e7bd89b516122e616ac56ca269e", size = 215877, upload-time = "2026-06-30T07:17:09.008Z" },
    { url = "https://files.pythonhosted.org/packages/b7/bf/f3ea278f0afd615c1d0f19cb69043a41526e2bb600c2b536eb192218eb27/rpds_py-2026.6.3-cp315-cp315t-macosx_10_12_x86_64.whl", hash = "sha256:ae6dd8f10bd17aad820876d24caec9efdafd80a318d16c0a48edb5e136902c6b", size = 346933, upload-time = "2026-06-30T07:17:10.762Z" },
    { url = "https://files.pythonhosted.org/packages/9d/29/9907bdf1c5346763cf10b7f6852aad86652168c259def904cbe0082c5864/rpds_py-2026.6.3-cp315-cp315t-macosx_11_0_arm64.whl", hash = "sha256:bdbd97738551fca3917c1bd7188bec1920bb520104f28e7e1007f9ceb17b7690", size = 340274, upload-time = "2026-06-30T07:17:12.266Z" },
    { url = "https://files.pythonhosted.org/packages/6f/2c/8e03767b5778ef25cebf74a7a91a2c3806f8eced4c92cb7406bbe060756d/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:8b95977e7211527ab0ba576e286d023389fbeeb32a6b7b771665d333c60e5342", size = 370763, upload-time = "2026-06-30T07:17:14.107Z" },
    { url = "https://files.pythonhosted.org/packages/2e/e1/df2a7e1ba2efd796af26194250b8d42c821b46592311595162af9ef0528d/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:d15fde0e6fb0d88a60d221204873743e5d9f0b7d29165e62cd86d0413ad74ba6", size = 376467, upload-time = "2026-06-30T07:17:15.76Z" },
    { url = "https://files.pythonhosted.org/packages/6b/de/8a0814d1946af29cb068fb259aa8622f856df1d0bab58429448726b537f5/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:a136d453475ac0fcbda502ef1e6504bd28d6d904700915d278deeab0d00fe140", size = 496689, upload-time = "2026-06-30T07:17:17.308Z" },
    { url = "https://files.pythonhosted.org/packages/df/f3/f19e0c852ba13694f5a79f3b719331051573cb5693feacf8a88ffffc3a71/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:f826877d462181e5eb1c26a0026b8d0cab05d99844ecb6d8bf3627a2ca0c0442", size = 385340, upload-time = "2026-06-30T07:17:18.928Z" },
    { url = "https://files.pythonhosted.org/packages/e2/ae/7ec3a9d2d4351f99e37bcb06b6b6f954512646bfdbf9742e1de727865daf/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:79486287de1730dbaff3dbd124d0ca4d2ef7f9d29bf2544f1f93c09b5bcbbd12", size = 372179, upload-time = "2026-06-30T07:17:20.539Z" },
    { url = "https://files.pythonhosted.org/packages/d3/ac/9cee911dff2aaa9a5a8354f6610bf2e6a616de9197c5fff4f54f82585f1e/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_31_riscv64.whl", hash = "sha256:808345f53cb952433ca2816f1604ff3515608a81784954f38d4452acfe8e61d5", size = 379993, upload-time = "2026-06-30T07:17:22.212Z" },
    { url = "https://files.pythonhosted.org/packages/83/6b/7c2a07ba88d1e9a936612f7a5d067467ed03d971d5a06f7d309dff044a7e/rpds_py-2026.6.3-cp315-cp315t-manylinux_2_5_i686.manylinux1_i686.whl", hash = "sha256:1967debc37f64f2c4dc90a7f563aec558b471966e12adcac4e1c4240496b6ebf", size = 398909, upload-time = "2026-06-30T07:17:23.66Z" },
    { url = "https://files.pythonhosted.org/packages/97/0b/776ffcb66783637b0031f6d58d6fb55913c8b5abf00aeecd46bf933fb477/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:f0840b5b17057f7fd918b76183a4b5a0635f43e14eb2ce60dce1d4ee4707ea00", size = 546584, upload-time = "2026-06-30T07:17:25.264Z" },
    { url = "https://files.pythonhosted.org/packages/55/33/ba3bc04d7092bd553c9b2b195624992d2cc4f3de1f380b7b93cbee67bd79/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_i686.whl", hash = "sha256:faa679d19a6696fd54259ad321251ad77a13e70e03dd834daa762a44fb6196ef", size = 614357, upload-time = "2026-06-30T07:17:26.888Z" },
    { url = "https://files.pythonhosted.org/packages/8b/71/14edf065f04630b1a8472f7653cad03f6c478bcf95ea0e6aed55451e33ea/rpds_py-2026.6.3-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:23a439f31ccbeff1574e24889128821d1f7917470e830cf6544dced1c662262a", size = 576533, upload-time = "2026-06-30T07:17:28.546Z" },
    { url = "https://files.pythonhosted.org/packages/ba/76/65002b08596c389105720a8c0d22298b8dc25a4baf89b2ce431343c8b1de/rpds_py-2026.6.3-cp315-cp315t-win32.whl", hash = "sha256:913ca42ccad3f8cc6e292b587ae8ae49c8c823e5dce51a736252fc7c7cdfa577", size = 201204, upload-time = "2026-06-30T07:17:30.193Z" },
    { url = "https://files.pythonhosted.org/packages/8c/97/d855d6b3c322d1f27e26f5241c42016b56cf01377ea8ed348285f54652f0/rpds_py-2026.6.3-cp315-cp315t-win_amd64.whl", hash = "sha256:ae3d4fe8c0b9213624fdce7279d70e3b148b682ca20719ebd193a23ebfa47324", size = 220719, upload-time = "2026-06-30T07:17:31.788Z" },
]

[[package]]
name = "ruff"
version = "0.16.10"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/c4/49/23802c45f093eb14bde54b141d2b2f058edfa63a06db7beed047308cc08f/ruff-0.16.10.tar.gz", hash = "sha256:eff4728c4eaae93f0955cd264d24b2ab348e74bf59986ccf282ba6dc16b3b017", size = 4958724, upload-time = "2026-10-01T18:03:21.697Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/2f/21/ebce22e1d90cdb2cd691026b9c6e9bec6499f0b396089481755b5d49efff/ruff-0.16.10-py3-none-linux_armv6l.whl", hash = "sha256:488b0fe3f3574210e5cf80d9f59b9e3ab17a127a8155de3f307b392589cfb511", size = 10095557, upload-time = "2026-10-01T18:02:36.072Z" },
    { url = "https://files.pythonhosted.org/packages/cb/98/a54de85876a8b2612bfa0d84c7b9abfb39c6a3354aee7800b09c1649b9e3/ruff-0.16.10-py3-none-macosx_10_12_x86_64.whl", hash = "sha256:e748ff95c934c4e978783b8e687bc174e7bd84e8ad24e3243e1ecfcda5e0282d", size = 10340577, upload-time = "2026-10-01T18:02:39.258Z" },
    { url = "https://files.pythonhosted.org/packages/9f/16/1a5a4a2657effe4806110f2b907313802f1367fcdbb29e8122766e407fab/ruff-0.16.10-py3-none-macosx_11_0_arm64.whl", hash = "sha256:3031a4a2e8e7b8a46f70be45f198c35a11ece509a94b80334d8d397a33c67550", size = 9774282, upload-time = "2026-10-01T18:02:41.79Z" },
    { url = "https://files.pythonhosted.org/packages/6e/fb/470085af734da396e68cd80fb0a3e7c109a459716ae59588c0f6fab8a17d/ruff-0.16.10-py3-none-manylinux_2_17_aarch64.manylinux2014_aarch64.whl", hash = "sha256:494401c86df4c4c25f69b9419605d944467ee98c42fb6ad405ef4fa40b8fb67d", size = 9920895, upload-time = "2026-10-01T18:02:44.458Z" },
    { url = "https://files.pythonhosted.org/packages/57/de/f10cffe4f88a37ea6615ec460f01bf76f0bc1477737a35d9ee61a630a78b/ruff-0.16.10-py3-none-manylinux_2_17_armv7l.manylinux2014_armv7l.whl", hash = "sha256:d203abc0ff2b773ee33d00ab8df0bb67046fbc7c07b119332f08b9b345cf8221", size = 9902707, upload-time = "2026-10-01T18:02:47.041Z" },
    { url = "https://files.pythonhosted.org/packages/ff/44/3fdcedf83ae60ef837dd239170e480dce606a9142cfa2db911afdf855fd9/ruff-0.16.10-py3-none-manylinux_2_17_i686.manylinux2014_i686.whl", hash = "sha256:bd83d1235a5258d318477bc5b576303974cbdef5df0c01a1bff14efcc23bd12a", size = 10619287, upload-time = "2026-10-01T18:02:49.485Z" },
    { url = "https://files.pythonhosted.org/packages/c1/62/02e76a5574002153618eafbb70e159468addc72a5d2c488e65cbb4639d2d/ruff-0.16.10-py3-none-manylinux_2_17_ppc64le.manylinux2014_ppc64le.whl", hash = "sha256:bc2610fb269fa56dd8a68669ae470fa6272902668c0fc2ebc3aa112b2633d5b8", size = 11339942, upload-time = "2026-10-01T18:02:52.008Z" },
    { url = "https://files.pythonhosted.org/packages/6b/c4/cde27d47ad8d4126c587e608c67c46e7feac11763f606d261a1bc8a489e6/ruff-0.16.10-py3-none-manylinux_2_17_s390x.manylinux2014_s390x.whl", hash = "sha256:3e70175e29cc94c26ea296c80e470180b744b7419026898e58f520c6ab32578e", size = 10934316, upload-time = "2026-10-01T18:02:54.811Z" },
    { url = "https://files.pythonhosted.org/packages/e4/03/17234145f302a645a123e8c3bb2411ecf4669fbc350de3b0d803230a1729/ruff-0.16.10-py3-none-manylinux_2_17_x86_64.manylinux2014_x86_64.whl", hash = "sha256:f33f43a864a8483eebd160e713336c8bab02c934feaff0a33cf5ccb41546d09a", size = 10387968, upload-time = "2026-10-01T18:02:57.497Z" },
    { url = "https://files.pythonhosted.org/packages/71/29/2493af60240ee7644b38a4b821f5f9c3b5a4fa3178770fe1d0c685217395/ruff-0.16.10-py3-none-manylinux_2_31_riscv64.whl", hash = "sha256:1dfc6f0088149fb6a362c1c446bcbb3fd2157b3852fe2fa68409276eab9ad9b3", size = 10537906, upload-time = "2026-10-01T18:03:00.006Z" },
    { url = "https://files.pythonhosted.org/packages/2e/9a/f56b28f3b143bb9e518c34fb89ab191b626bca8b70dbf8af0d2e2d473572/ruff-0.16.10-py3-none-musllinux_1_2_aarch64.whl", hash = "sha256:6553498afc35f580f036030795810b9e6bcea31604b0fd9e8d352795473042e3", size = 10012938, upload-time = "2026-10-01T18:03:03.006Z" },
    { url = "https://files.pythonhosted.org/packages/c2/c4/fca37362848ea4d4d80712df13632e645e7c7cfb1bdedf140699ac7a090b/ruff-0.16.10-py3-none-musllinux_1_2_armv7l.whl", hash = "sha256:a3b8471dea115d37f123882be852bed13403746d3a76c11de4a19ec5f9ff5a03", size = 9897945, upload-time = "2026-10-01T18:03:05.818Z" },
    { url = "https://files.pythonhosted.org/packages/7d/c7/e0bc57664d6e0c61fd22f620af260fe9662d7e1ddb320ea7f160e76ef165/ruff-0.16.10-py3-none-musllinux_1_2_i686.whl", hash = "sha256:92e59a70bcbd9d3a5483656da906ec28edfdacfce00afd99edb8b4e9d15644be", size = 10333134, upload-time = "2026-10-01T18:03:08.25Z" },
    { url = "https://files.pythonhosted.org/packages/21/aa/5c9f3b68737c0e4a33a1db5dfab44f7b786d96ca91a7233112ddab1e6dc2/ruff-0.16.10-py3-none-musllinux_1_2_x86_64.whl", hash = "sha256:7ae7375f803b5520dc9f546bed7e3a0acb70b91812e9bb4b19927de22f25b77d", size = 10741702, upload-time = "2026-10-01T18:03:10.775Z" },
    { url = "https://files.pythonhosted.org/packages/78/fa/0f9c2020dc316c53d983be011720b8157cc052b97e3f4dfa7db6d0f880a6/ruff-0.16.10-py3-none-win32.whl", hash = "sha256:2a12e01cb9156c10c466f63b46eaae5ecea28dfbd21b5836353ae498e7d1349a", size = 10139176, upload-time = "2026-10-01T18:03:13.267Z" },
    { url = "https://files.pythonhosted.org/packages/99/29/cfb0df9448d4d4ad48c2de029ada9ebd71baa6da983a6c77ee6c6cd0fe82/ruff-0.16.10-py3-none-win_amd64.whl", hash = "sha256:97f2015c92aa97105b0eab19eb5d224884399281cfc5da86a92db4ab5e7fb2ca", size = 10584734, upload-time = "2026-10-01T18:03:16.006Z" },
    { url = "https://files.pythonhosted.org/packages/fc/05/c16957eb287c3fc062e032619a25868d93d408a844b725bcf514f7a378ff/ruff-0.16.10-py3-none-win_arm64.whl", hash = "sha256:25a65fe998c4e6861ec079ada5826a2fc605e6cbccbe9dcd7fac1f54e791621b", size = 10366440, upload-time = "2026-10-01T18:03:19.04Z" },
]

[[package]]
name = "six"
version = "1.17.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/94/e7/b2c673351809dca68a0e064b6af791aa332cf192da575fd474ed7d6f16a2/six-1.17.0.tar.gz", hash = "sha256:ff70335d468e7eb6ec65b95b99d3a2836546063f63acc5171de367e834932a81", size = 34031, upload-time = "2024-12-04T17:35:28.174Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/b7/ce/149a00dd41f10bc29e5921b496af8b574d8413afcd5e30dfa0ed46c2cc5e/six-1.17.0-py2.py3-none-any.whl", hash = "sha256:4721f391ed90541fddacab5acf947aa0d3dc7d27b2e1e8eda2be8970586c3274", size = 11050, upload-time = "2024-12-04T17:35:26.475Z" },
]

[[package]]
name = "stack-data"
version = "0.6.3"
source = { registry = "https://pypi.org/simple" }
dependencies = [
    { name = "asttokens" },
    { name = "executing" },
    { name = "pure-eval" },
]
sdist = { url = "https://files.pythonhosted.org/packages/28/e3/55dcc2cfbc3ca9c29519eb6884dd1415ecb53b0e934862d3559ddcb7e20b/stack_data-0.6.3.tar.gz", hash = "sha256:836a778de4fec4dcd1dcd89ed8abff8a221f58308462e1c4aa2a3cf30148f0b9", size = 44707, upload-time = "2023-09-30T13:58:05.479Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/f1/7b/ce1eafaf1a76852e2ec9b22edecf1daa58175c090266e9f6c64afcd81d91/stack_data-0.6.3-py3-none-any.whl", hash = "sha256:d5558e0c25a4cb0853cddad3d77da9891a08cb85dd9f9f91b9f8cd66e511e695", size = 24521, upload-time = "2023-09-30T13:58:03.53Z" },
]

[[package]]
name = "tornado"
version = "6.6.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/64/2b/8ff2b41620cbba0eeb0862fed21dcaa5a2ad36c6dd9bb465f9ff7a147be2/tornado-6.6.1.tar.gz", hash = "sha256:28e6311402af59c8b02e3fa0f5e7d8eb465b25081381803b127d97e6a4395d5a", size = 623388, upload-time = "2026-11-09T21:09:22.71Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/77/d3/ef3a4d38d1a72c52ad07483ed760dbb93027d28f19c3a2d98148abdd63e1/tornado-6.6.1-cp311-abi3-macosx_10_9_universal2.whl", hash = "sha256:a8d3e6acde5a80d13b13b5e4c7c226ca682f31d0a62b6c33cea038714bc2de1b", size = 533249, upload-time = "2026-11-09T21:08:22.475Z" },
    { url = "https://files.pythonhosted.org/packages/38/4d/c65ea949a3cdc185f1afac8c337074d4f2d029b48293d2db4d2c3dea4849/tornado-6.6.1-cp311-abi3-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:1b6ff57cc69b339f8feb9e7b567b0e0eacb16bfaf234159496623ef7a67ba640", size = 534470, upload-time = "2026-11-09T21:08:24.27Z" },
    { url = "https://files.pythonhosted.org/packages/03/ff/20911f85dd399b56761496e8138810e8608ea25f0912377f4205d52af853/tornado-6.6.1-cp311-abi3-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:da6ce2da215810d56539fa6cac77d9e27f4d8139c6868c53436b2fe933f43c79", size = 535446, upload-time = "2026-11-09T21:08:25.625Z" },
    { url = "https://files.pythonhosted.org/packages/be/70/a4a159dd4f1fef39ff8eadae655b133a85722b39087a89e21ce463af9832/tornado-6.6.1-cp311-abi3-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:8cd28b2cacbe63d53e28a38546a3492b488417eeb3f7ecf10954476fc2508882", size = 535664, upload-time = "2026-11-09T21:08:27.191Z" },
    { url = "https://files.pythonhosted.org/packages/ed/d5/db70d5d23d3b4eaea0b26b710f28d2ca387bb44e68ccfede60ba3bbc2096/tornado-6.6.1-cp311-abi3-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:25b2619274bca77d0eb7b4d96dcf2d1142bb9bf172ad6a7491a1e1f82e6e48fa", size = 534660, upload-time = "2026-11-09T21:08:28.78Z" },
    { url = "https://files.pythonhosted.org/packages/f7/f6/0528ee039266902e707edd9996ee3ce7364dc1baf08bed585d8e6fb3ccd0/tornado-6.6.1-cp311-abi3-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:77dd6e0c659fdc45824e0746988ac5c060c2a9fee9b8cbbcdb999b3f29d3cd10", size = 532834, upload-time = "2026-11-09T21:08:30.432Z" },
    { url = "https://files.pythonhosted.org/packages/a6/bb/b733df2d487a78283080663bd6d96955121b58b6d445d9cb832607da9786/tornado-6.6.1-cp311-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:b62fded687e55acaf9e36c1230b006066a35b3f6df093ba1fd3b2ff592070e1d", size = 535289, upload-time = "2026-11-09T21:08:31.692Z" },
    { url = "https://files.pythonhosted.org/packages/a7/7c/c81cb83f2bbb5740fcba1eb83d794b6d6fab2063b16a475cc9039266091e/tornado-6.6.1-cp311-abi3-musllinux_1_2_ppc64le.whl", hash = "sha256:ecef88054d8a77878f61061ff67dfc5e1c17d1f7334890ab508b310e8e68ee46", size = 535382, upload-time = "2026-11-09T21:08:33.282Z" },
    { url = "https://files.pythonhosted.org/packages/8a/ae/c499da4cc8be1c1f31a5d8df2328f2aae091de2db13302ad5c20ed704ec4/tornado-6.6.1-cp311-abi3-musllinux_1_2_riscv64.whl", hash = "sha256:ca95e762df1ca761f330e3f2a034c15ac144569844b52527a5a9eca9f524c0f1", size = 534534, upload-time = "2026-11-09T21:08:34.57Z" },
    { url = "https://files.pythonhosted.org/packages/61/7c/6b163c9e58ca9df0c941bda9ba2dcabbd87ecb81c5fa546f54eeac689232/tornado-6.6.1-cp311-abi3-musllinux_1_2_s390x.whl", hash = "sha256:8cae3d8f2585be01670da9fd5010c61724c51b61ecd4c06820e95874739daf7c", size = 534728, upload-time = "2026-11-09T21:08:35.828Z" },
    { url = "https://files.pythonhosted.org/packages/18/11/b5107ac6a278387635d73d283e7ab5a5c76fb8ccf402efa57006ea25852f/tornado-6.6.1-cp311-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:6596f3e939962f13099ce8d1a96b83226e908ca369b193370a6efa84585a1601", size = 534676, upload-time = "2026-11-09T21:08:37.209Z" },
    { url = "https://files.pythonhosted.org/packages/65/df/0574c4479c565d9233def796afc9179fa840f41f8c240f740609f746da67/tornado-6.6.1-cp311-abi3-win32.whl", hash = "sha256:0f0f596a0dab6826aa21d103c7bc242e3fb7cfc99c5c3d44a35ba8c83abbdca4", size = 535565, upload-time = "2026-11-09T21:08:38.518Z" },
    { url = "https://files.pythonhosted.org/packages/36/57/35439a779582e3b19c98e799b6a41519fb3bdaa3a21b7a94ce4dd7b3b732/tornado-6.6.1-cp311-abi3-win_amd64.whl", hash = "sha256:5cb82ca38596e1350fceaf994f287847f82f7b8436380d36ba0937a03107d0ee", size = 535806, upload-time = "2026-11-09T21:08:39.892Z" },
    { url = "https://files.pythonhosted.org/packages/89/b8/2cb42845af01ea7e70ac23e6f6fe2f26b9b158bce186c6991c057c9abe1d/tornado-6.6.1-cp311-abi3-win_arm64.whl", hash = "sha256:58d2f47e7b54fded3407dbbbe4e59d29ca627f85bf6c0f21f0b151c6c7fc9c53", size = 535825, upload-time = "2026-11-09T21:08:41.339Z" },
    { url = "https://files.pythonhosted.org/packages/10/de/cfeae9e75c144ca22018ee3b858e343c1658d6edd2184f35d810ec1ef789/tornado-6.6.1-cp314-cp314t-macosx_10_15_universal2.whl", hash = "sha256:ed0bc5a1a9f6346e7bdadc106fa2d4c6e79d71d8b2df4366260ab3baf36a8399", size = 533356, upload-time = "2026-11-09T21:08:42.603Z" },
    { url = "https://files.pythonhosted.org/packages/3d/d8/7812a729c797fb8c15748c9a69faeaaa13630075cf9b76ba9f7fbcfb7f42/tornado-6.6.1-cp314-cp314t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:54c80f9bed0bf1533ecf5a90dc59651645622d62b0bcffa2692d108a1f794917", size = 537511, upload-time = "2026-11-09T21:08:43.84Z" },
    { url = "https://files.pythonhosted.org/packages/70/47/ebef304487feea6d8efb6a7d2642964ecb1f5cc785f687628e1d7cac4326/tornado-6.6.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:eb67ba2cbf598e842f14684eab029a5a4ba7ab587e8c4e40940a77ed0596b31e", size = 538566, upload-time = "2026-11-09T21:08:45.203Z" },
    { url = "https://files.pythonhosted.org/packages/a3/6a/87532e6745c415eb2daa9bc1c9c89c69ce9e8255b1c0bde9938f3299440b/tornado-6.6.1-cp314-cp314t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:d83bac141bd9360d8e995ec512097be19ead2e9213c3e7088510a036f3192b8d", size = 538793, upload-time = "2026-11-09T21:08:46.478Z" },
    { url = "https://files.pythonhosted.org/packages/e4/c7/26af60f71f7c32f19257bad58711500628f579edf1a2c3d8328ad15aae04/tornado-6.6.1-cp314-cp314t-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:60aad449dbcebaa8d69bff50c6ba39858fab8d256e779a99bb30ebf6724b9b48", size = 537691, upload-time = "2026-11-09T21:08:47.975Z" },
    { url = "https://files.pythonhosted.org/packages/ba/9d/af233b8bf4311d3466099ab267eb595ec6f1655607d290dc7f706b6dbd6f/tornado-6.6.1-cp314-cp314t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:b9ce0d6548bd73b1329075b247d3fdc61538922f558ee42059e08f5df53fc197", size = 535877, upload-time = "2026-11-09T21:08:49.76Z" },
    { url = "https://files.pythonhosted.org/packages/95/66/78e7583ce69f66e5177c65988a98373be2ab25c1d22405d274e037acbc58/tornado-6.6.1-cp314-cp314t-musllinux_1_2_aarch64.whl", hash = "sha256:ce5a18654f5d56d11400ab5d87103660e14deceab41818a06a42acc8dbbe427d", size = 538295, upload-time = "2026-11-09T21:08:51.221Z" },
    { url = "https://files.pythonhosted.org/packages/a3/3a/ad336d4994547cf268a3bd6d10f6ef691e1e888fc776940c0bfe02e8d85c/tornado-6.6.1-cp314-cp314t-musllinux_1_2_ppc64le.whl", hash = "sha256:3298fce72c35f836eab4c4db8b960104ff1ea718033a6b5e236f04efe3a1b6e1", size = 538349, upload-time = "2026-11-09T21:08:52.761Z" },
    { url = "https://files.pythonhosted.org/packages/cf/cf/563d24516afd266f6b3c3f1c7ac15ad39b8668966d2bccce917c169ab0c0/tornado-6.6.1-cp314-cp314t-musllinux_1_2_riscv64.whl", hash = "sha256:0223e827cedf4e35ebb035e57a0d9974563cd043e3a53f8bb72a859b6f53777e", size = 537469, upload-time = "2026-11-09T21:08:54.279Z" },
    { url = "https://files.pythonhosted.org/packages/c8/ea/1705ff4014c8bad5d7045022647156cfebd6c7014886da47e13512d27c08/tornado-6.6.1-cp314-cp314t-musllinux_1_2_s390x.whl", hash = "sha256:533185c89be3ffb01656c9425da4ff42587a3af784b37d39fe762e8fce3b2dbe", size = 537624, upload-time = "2026-11-09T21:08:55.648Z" },
    { url = "https://files.pythonhosted.org/packages/50/5d/421168e62c8b80e3ef88f80d642e9a7e5b1d0c6e8cd136d99064f663951c/tornado-6.6.1-cp314-cp314t-musllinux_1_2_x86_64.whl", hash = "sha256:fbaa022a49a27b65668592cf43b898ff3978cbe4e6926fdfe24dbef59053bd26", size = 537632, upload-time = "2026-11-09T21:08:57.797Z" },
    { url = "https://files.pythonhosted.org/packages/6a/b4/13b2f98a3141c152915fa3e69531a04bdc1cd7dd203f442136f3792a486f/tornado-6.6.1-cp314-cp314t-win32.whl", hash = "sha256:4bc6c60faf86162df25ba2ff5611d27b6ef8226de9d61c07a0fab53c169630a5", size = 535424, upload-time = "2026-11-09T21:08:59.145Z" },
    { url = "https://files.pythonhosted.org/packages/84/83/6d54c37b3e437ab0ff2bddd71249c6ea2a17051104dd2995cb4e181e95a7/tornado-6.6.1-cp314-cp314t-win_amd64.whl", hash = "sha256:71c16b382b22d3234913a3f74a1ea84bede197d11eb03871df17bb123088dfa5", size = 535715, upload-time = "2026-11-09T21:09:00.456Z" },
    { url = "https://files.pythonhosted.org/packages/d4/38/75419d8cd577b7c4f335f4c5e75f127af286545ad49047a73afffdf877fe/tornado-6.6.1-cp314-cp314t-win_arm64.whl", hash = "sha256:510c7261ed986ecd6f74edc1a13412759e7abc2e8be3a6c85e15f6c53e1f3c84", size = 535718, upload-time = "2026-11-09T21:09:01.783Z" },
    { url = "https://files.pythonhosted.org/packages/91/8b/96e460653f3e2ad83d70328414394132d73d5655047c692ce7b69ae2f6c0/tornado-6.6.1-cp315-cp315t-macosx_10_15_universal2.whl", hash = "sha256:01dc73e3697eb94d78c42e03931ab621da97d12fdfb6339e64ff5a934b220fcf", size = 533376, upload-time = "2026-11-09T21:09:03.097Z" },
    { url = "https://files.pythonhosted.org/packages/1a/1e/644bace0700e533235f01ffa68a7b5e3d6cc9eb7380e3929039d04b648b9/tornado-6.6.1-cp315-cp315t-manylinux1_x86_64.manylinux_2_28_x86_64.manylinux_2_5_x86_64.whl", hash = "sha256:95bd4751357bef52aa655e236b9667ff054885de4b118e4ce9ba5c06e12ef5d0", size = 537696, upload-time = "2026-11-09T21:09:04.519Z" },
    { url = "https://files.pythonhosted.org/packages/e6/0a/afccc23d1ed71bcb1ce4a5b6e0f61f82c7a0b275f3b377ee7aee6680a565/tornado-6.6.1-cp315-cp315t-manylinux2014_aarch64.manylinux_2_17_aarch64.manylinux_2_28_aarch64.whl", hash = "sha256:29bce3190c2973fcd2171c95eeab8bf06d2f7a7eb107455ce3e4662c704aecdb", size = 538796, upload-time = "2026-11-09T21:09:05.956Z" },
    { url = "https://files.pythonhosted.org/packages/e5/24/69692f8ba851ed2738c2623eab592360d646f0a2e16b6deea16516aa8595/tornado-6.6.1-cp315-cp315t-manylinux2014_ppc64le.manylinux_2_17_ppc64le.manylinux_2_28_ppc64le.whl", hash = "sha256:b777fbe0bdb2c4dc764aadf5f70e9b23b2e536c339d61c799d3ea1b575a7c285", size = 538951, upload-time = "2026-11-09T21:09:07.298Z" },
    { url = "https://files.pythonhosted.org/packages/00/82/234306b41b33600a470da7e595b8064b85e2f509f64f5c1d39387c0abbb8/tornado-6.6.1-cp315-cp315t-manylinux2014_s390x.manylinux_2_17_s390x.manylinux_2_28_s390x.whl", hash = "sha256:15443805d6b7aa11610cc6c5be7e71b4a93369aeb2ca5a13c2def53a3af5ba45", size = 537861, upload-time = "2026-11-09T21:09:08.857Z" },
    { url = "https://files.pythonhosted.org/packages/5b/87/6d13a60c320c0379cbfa4c2520b4ba076780c33e6a01ba3073fff74b71db/tornado-6.6.1-cp315-cp315t-manylinux_2_31_riscv64.manylinux_2_39_riscv64.whl", hash = "sha256:b77ab23d1520c807d11e703e79b020d3bc3676a0f5ebc8531f46d3fac8aecb2f", size = 536178, upload-time = "2026-11-09T21:09:10.424Z" },
    { url = "https://files.pythonhosted.org/packages/96/c7/e27f2a21e05d7c5aa9886db7368436e6436880b85349072988b4f62422e3/tornado-6.6.1-cp315-cp315t-musllinux_1_2_aarch64.whl", hash = "sha256:872249311539281c1e8a5d8d6f27f478bf705a9bd931bf374b6b31b05177dfda", size = 538491, upload-time = "2026-11-09T21:09:11.968Z" },
    { url = "https://files.pythonhosted.org/packages/f3/c7/1f981336039c51d81ee6f895e3412178edc409bd709e38767365c55c0daa/tornado-6.6.1-cp315-cp315t-musllinux_1_2_ppc64le.whl", hash = "sha256:08b808e8d3312c268f9fe1ffebfcfaaf342e7fe4ac40d219a7e1b58bac547d6f", size = 538491, upload-time = "2026-11-09T21:09:13.226Z" },
    { url = "https://files.pythonhosted.org/packages/5d/4f/7dafc65726778ac148b68c91920605892e84bf0ffcc02890aaf1a7d0ba8d/tornado-6.6.1-cp315-cp315t-musllinux_1_2_riscv64.whl", hash = "sha256:8d475f4053c693b5c1483eb4845824129b0b51c65712e736b3c2ea1c8f6080cd", size = 537775, upload-time = "2026-11-09T21:09:14.697Z" },
    { url = "https://files.pythonhosted.org/packages/a1/25/85c852307f9e49896b6dc5119f6a0131f5f6d97c478a687654c2c0c3f0f4/tornado-6.6.1-cp315-cp315t-musllinux_1_2_s390x.whl", hash = "sha256:e923e75c9d641cdb8bbac60070a2dccdb684fc555af2bff48b0eaded0f88c2dc", size = 537798, upload-time = "2026-11-09T21:09:15.946Z" },
    { url = "https://files.pythonhosted.org/packages/60/43/a37ec29b0f98c3c639da495e1d547d6c44c69a6727b9864cf149bf346433/tornado-6.6.1-cp315-cp315t-musllinux_1_2_x86_64.whl", hash = "sha256:a72f70b1aa630fa2106d39a025e2be75c272b7ec8233da94e2f407ea754cc32d", size = 537809, upload-time = "2026-11-09T21:09:17.265Z" },
    { url = "https://files.pythonhosted.org/packages/3b/d4/13973391071552e03acb308d93f6deb4fb535a769a6bbdafdb4cafcb2f91/tornado-6.6.1-cp315-cp315t-win32.whl", hash = "sha256:2fbfd2510b6163b189773155a8246c025cb260ccc7cd12ad18c36c54f5617bb9", size = 535422, upload-time = "2026-11-09T21:09:18.525Z" },
    { url = "https://files.pythonhosted.org/packages/19/94/c952b625904b63fdac5b747f2eeaca64ab5d36cdb8faff57effa57162d87/tornado-6.6.1-cp315-cp315t-win_amd64.whl", hash = "sha256:3c35091add5863feb9cf651851bb1b23592f1f9551b5dfed72837c83ea4e5b85", size = 535713, upload-time = "2026-11-09T21:09:20.061Z" },
    { url = "https://files.pythonhosted.org/packages/f8/62/8d0c0c42f3346f3f2455738d3bc689bbd8efba38abf7b90ab2b8294eae83/tornado-6.6.1-cp315-cp315t-win_arm64.whl", hash = "sha256:065bc741478b168df9baf754956a3010c04d1330bb45a84833d807c29e11b257", size = 535719, upload-time = "2026-11-09T21:09:21.317Z" },
]

[[package]]
name = "traitlets"
version = "5.16.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/2c/2e/a7fbfe268c8a3b32546930c0297c101d65a4a14c304ad5790a9f478f0e4e/traitlets-5.16.1.tar.gz", hash = "sha256:ed900c2b631aa3a112811139fa97b8d2c3bad5e989656bba4b7e52c7852c18c1", size = 166137, upload-time = "2026-08-03T08:32:36.848Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/ad/66/0d785f0bc5e4315a96c989bb476d0fc07ea4f85132550c7b156ca2035d52/traitlets-5.16.1-py3-none-any.whl", hash = "sha256:f775618166caa0396c8e337099240f2bd3e5e917d203b2e6fbe21a58d3cb1f6b", size = 86211, upload-time = "2026-08-03T08:32:34.48Z" },
]

[[package]]
name = "types-pyyaml"
version = "6.0.12.20260906"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/90/6e/abec85b9013db5b934b0280a6dd104904d84f7bcbaab2e2f3def87ac7463/types_pyyaml-6.0.12.20260906.tar.gz", hash = "sha256:f59c1cc05010b833d2d72287bbaa72610106b28d42d89a907313117faba85212", size = 18649, upload-time = "2026-09-06T06:35:35.362Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/15/c0/fc0644b7ddcfb969e95845837143cb5173ddd6e06ee4ba5fc493cd9329b7/types_pyyaml-6.0.12.20260906-py3-none-any.whl", hash = "sha256:bca893ff0d51df5c9053137d5d0e6ccd36e939a196356f1d5c16372422f5137b", size = 21282, upload-time = "2026-09-06T06:35:34.372Z" },
]

[[package]]
name = "typing-extensions"
version = "4.16.0"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/f6/cc/6253133b5bb138fc3306cebfbda2c520f545d36b5be2c7255cc528bb45d6/typing_extensions-4.16.0.tar.gz", hash = "sha256:dc983d19a509c94dba722ee6abd33940f7c05a89e243c47e907eb4db6f1a43e5", size = 113555, upload-time = "2026-07-02T08:40:05.92Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/49/d3/b8441a820a491ddfc024b0b0cf0393375b75ea13866d9c66727e54c2fc80/typing_extensions-4.16.0-py3-none-any.whl", hash = "sha256:481caa481374e813c1b176ada14e97f1f67a4539ce9cfeb3f350d78d6370c2e8", size = 45571, upload-time = "2026-07-02T08:40:04.659Z" },
]

[[package]]
name = "wcwidth"
version = "0.9.1"
source = { registry = "https://pypi.org/simple" }
sdist = { url = "https://files.pythonhosted.org/packages/dc/ac/3a943d2792c9bb368aaa8b50121c0f778460ba2d7fbdc0a0366201d9e761/wcwidth-0.9.1.tar.gz", hash = "sha256:5823209b0d43af322ce698c689380d7c15ca31fa8e6e3be8459f27031bef0af5", size = 952410, upload-time = "2026-09-23T20:23:49.127Z" }
wheels = [
    { url = "https://files.pythonhosted.org/packages/48/7c/130de33c0a7f6efecee28fef5711fc1f8d55ac33885a6b85f4f6689004ba/wcwidth-0.9.1-cp310-abi3-macosx_10_9_x86_64.whl", hash = "sha256:10b00ba23482e352f874d2e8135e7ace9da838646c7dd800566246bbd46125ff", size = 604219, upload-time = "2026-09-23T20:23:22.071Z" },
    { url = "https://files.pythonhosted.org/packages/33/7c/c7bb03da54de7ac5a08753e186b963f91847b04ed8ae5be136a4d5f52b75/wcwidth-0.9.1-cp310-abi3-macosx_11_0_arm64.whl", hash = "sha256:40d936d72c9bdc10df43f93a8be502bc5024b487259139f66a328722c07f34a9", size = 609038, upload-time = "2026-09-23T20:23:24.941Z" },
    { url = "https://files.pythonhosted.org/packages/0b/71/f57effdf895c2d6d49333f1d6833a9f5438725c55a04ed3124a1c95bb3aa/wcwidth-0.9.1-cp310-abi3-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:69bb970cf5652b88cfdb9d3fdd1764fc15e5f8ad531643e7bb3e894cd969740e", size = 761464, upload-time = "2026-09-23T20:23:32.425Z" },
    { url = "https://files.pythonhosted.org/packages/4f/16/15b03d8fb7a747d0d2cf4a33da7b1b3e092493c58780f6589d5b1e9e3b49/wcwidth-0.9.1-cp310-abi3-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:b5da43d6967668982e44a52fb551967d293f86d26cd86036ac95bbdd34394ed9", size = 770483, upload-time = "2026-09-23T20:23:28.128Z" },
    { url = "https://files.pythonhosted.org/packages/e2/a0/834886b30e3b885a5a96e8358f1b3917bc0bac43ae4178d77f0c210d079b/wcwidth-0.9.1-cp310-abi3-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:747fb724223f417a17541a95a17c1dac3a8ef9a0cf41684950f0eab191a35f65", size = 768443, upload-time = "2026-09-23T20:23:33.875Z" },
    { url = "https://files.pythonhosted.org/packages/a2/ae/1b7597e0132ebc2c920632f39d8c1c61881345c9b480c0a95eb91e7460fa/wcwidth-0.9.1-cp310-abi3-musllinux_1_2_aarch64.whl", hash = "sha256:6e1272b7986cefe79783737e38bdb9eaae0682b333c7bd132024441193dd5ce7", size = 781171, upload-time = "2026-09-23T20:23:29.46Z" },
    { url = "https://files.pythonhosted.org/packages/fb/bb/32149e3b481953f4ef35f38f166e2532886d33ae54ccdd71393f821dfad9/wcwidth-0.9.1-cp310-abi3-musllinux_1_2_i686.whl", hash = "sha256:fe021c4d8de9d36c31a0cb41d0d2546dadd3b0708a301f1a0c66ce200851831f", size = 781576, upload-time = "2026-09-23T20:23:35.504Z" },
    { url = "https://files.pythonhosted.org/packages/d6/72/1ee3dff67697bda93bc56ec9f7b3b89609cd64b9abb328512a2f22eb9e47/wcwidth-0.9.1-cp310-abi3-musllinux_1_2_x86_64.whl", hash = "sha256:708158c082364af442f9983de7b6ec9ac0d2e1b825ada25f0911b1f138d55405", size = 783526, upload-time = "2026-09-23T20:23:36.937Z" },
    { url = "https://files.pythonhosted.org/packages/ce/0a/e94f19a60f6127bcf3dfcf223ca05a37650d57b37b5ed623597c842ce7ca/wcwidth-0.9.1-cp310-abi3-win32.whl", hash = "sha256:356376852357b8fca71fe5415808ec421679e04b4a98eb7c9cb6a7984b911a05", size = 592136, upload-time = "2026-09-23T20:23:43.774Z" },
    { url = "https://files.pythonhosted.org/packages/3c/ff/d884d2ec7dcdc86cda742a86c7160bc726dbccae76d7ae1f9ac833c26680/wcwidth-0.9.1-cp310-abi3-win_amd64.whl", hash = "sha256:991d1c8834f548e9c1f16432075ee84638e122312556bbf1ed595ea8fffc4673", size = 596738, upload-time = "2026-09-23T20:23:44.989Z" },
    { url = "https://files.pythonhosted.org/packages/fa/93/16e30d617b937272a2310a6e3c1f9d8f94984e19ad4a96eb935628e3e6b6/wcwidth-0.9.1-cp310-abi3-win_arm64.whl", hash = "sha256:61bd7aef9cafb6cb77a37a169998d7928ce82a51522146d11f60db9e7d1cb43a", size = 594700, upload-time = "2026-09-23T20:23:41.013Z" },
    { url = "https://files.pythonhosted.org/packages/0b/fb/bf93868205814f03d63e5b91757cf5bee99e024ce951c2e91fdeaab49c59/wcwidth-0.9.1-cp314-cp314t-macosx_10_15_x86_64.whl", hash = "sha256:dc10e262c3ac0abbfd0a2a51e45a848b1b7f500b21ff512630277973ba25674d", size = 605391, upload-time = "2026-09-23T20:23:23.602Z" },
    { url = "https://files.pythonhosted.org/packages/59/bb/dd3ae682f8ab13b1bffd8d52320d2f7becc16e3200580015f52124636e3a/wcwidth-0.9.1-cp314-cp314t-macosx_11_0_arm64.whl", hash = "sha256:bcb9ed4a367cc025bf1092ac679a156759605182d60b7ed3c28f7221a42ddf55", size = 609851, upload-time = "2026-09-23T20:23:26.583Z" },
    { url = "https://files.pythonhosted.org/packages/56/e7/4f3a86953ab1f59eac15585795f7753da99370798f75b134d3cbf252b243/wcwidth-0.9.1-cp314-cp314t-manylinux1_i686.manylinux2014_i686.manylinux_2_17_i686.manylinux_2_5_i686.whl", hash = "sha256:0d68a30d504c68cfdff2a5f804675c1e7ab4c0bbe878024c8b680ec5579cde67", size = 774751, upload-time = "2026-09-23T20:23:38.473Z" },
    { url = "https://files.pythonhosted.org/packages/48/0c/a456332bb581ebf3eb1a7dedb1492747b15772ce82c0717cc05387a64a17/wcwidth-0.9.1-cp314-cp314t-manylinux2014_aarch64.manylinux_2_17_aarch64.whl", hash = "sha256:9f1636c5075ffd5c2e835b4561874f6e5dd2bbeba3c6c2c99f067d0d16883af8", size = 785798, upload-time = "2026-09-23T20:23:30.998Z" },
    { url = "https://files.pythonhosted.org/packages/1b/6e/a35de089370d6d872c5424d234e00a8580e62c1bff518ff583750e7b15f7/wcwidth-0.9.1-cp314-cp314t-manylinux2014_x86_64.manylinux_2_17_x86_64.whl", hash = "sha256:c4cead196551112cb8f43cdd1f80c235ef2456e34b1a9955c424537ec99961b2", size = 782933, upload-time = "2026-09-23T20:23:39.672Z" },
    { url = "https://files.pythonhosted.org/packages/ed/25/e39b6140d05f3aa8e2a6cbb2d679cba5767de7ac0a4860d1da246b6c36b3/wcwidth-0.9.1-cp314-cp314t-win32.whl", hash = "sha256:0665ee822ea04e25801e6e82e5407528be0863e88a17b0e7ca038843a4a3ac0c", size = 599829, upload-time = "2026-09-23T20:23:46.221Z" },
    { url = "https://files.pythonhosted.org/packages/12/ad/307b55d8e0a9484c48e8f78f40e9b9a4a9af0c9e2e1c5209ad6d5a09c77c/wcwidth-0.9.1-cp314-cp314t-win_amd64.whl", hash = "sha256:eab587e18e7cadf1a750b0098fc8bebfb62c125eb9306f2268f0443a282a3d78", size = 604398, upload-time = "2026-09-23T20:23:47.672Z" },
    { url = "https://files.pythonhosted.org/packages/36/f1/69566660f633e2a93df7dad7353761562e9f71bf8a5a7b1eb7f34793b45d/wcwidth-0.9.1-cp314-cp314t-win_arm64.whl", hash = "sha256:03cfca3dcbffa86564290fe3c9978a6191ba003e8ced7f7dbda315fcb3fbe725", size = 602291, upload-time = "2026-09-23T20:23:42.345Z" },
    { url = "https://files.pythonhosted.org/packages/96/a2/f06f2e0be4895e5943d358755b51968ace85774cf0a4cc42b4dafb793832/wcwidth-0.9.1-py3-none-any.whl", hash = "sha256:e0c3a1c45c5b9550c6919a4449e95f5b177f6e165786376981db8f1addae9b21", size = 300656, upload-time = "2026-09-23T20:23:20.674Z" },
]

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.contract.score.yaml`
- sha256: `1457858d84070ed939a1d69ce789a68ff1c7b37fbd2ed489dba36f0bb70e3d45`
- words: 581

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py",
      "language": "Python",
      "sha256": "dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Regression checks for written-only, numerical and abstract formal evidence.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "246a0befcfdd0c57019a705de6ba518175bc552ac7a7236d1444eee7c8db19d5",
  "current_scoring": "39732f73329081efee992c7eccf6cc0c28c896be411ed7257ccad4fa2e905d08",
  "contract_history": [
    {
      "sha256": "246a0befcfdd0c57019a705de6ba518175bc552ac7a7236d1444eee7c8db19d5",
      "bytes": 1040,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py",
          "language": "Python",
          "sha256": "dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Regression checks for written-only, numerical and abstract formal evidence.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Regression checks for written-only, numerical and abstract formal evidence.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "39732f73329081efee992c7eccf6cc0c28c896be411ed7257ccad4fa2e905d08",
      "bytes": 1186,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py",
          "language": "Python",
          "sha256": "dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879"
        },
        "profile": "Non-Numeric",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.963227+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"dcaf822049f607ecbae3bd0b69366b7eb4e54b7aa9bc8c802fd82b543b5a2879\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.963227+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.contract.yaml": "246a0befcfdd0c57019a705de6ba518175bc552ac7a7236d1444eee7c8db19d5",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_claim_evidence.scoring.yaml": "39732f73329081efee992c7eccf6cc0c28c896be411ed7257ccad4fa2e905d08"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.contract.score.yaml`
- sha256: `c3abae346a68ad3df3172b52e7d370d42f21ba71ab77637c37c36d29072f10e2`
- words: 1015

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
      "language": "Python",
      "sha256": "317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Regression controls for witness admission and source-bound Lean evidence.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "9cdc7f6a6864c59561675d1ed851a961044961de40e84dab97457f6b2b1c782c",
  "current_scoring": "0dc5fabeabe2c139a4e2c071f038273b98fb837dfe77e554659825f4b36a5853",
  "contract_history": [
    {
      "sha256": "fd009d8738b2549d6ce8115db75d47da2caaa3bdbde4c0346bf26db7c6e0cb36",
      "bytes": 1041,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
          "language": "Python",
          "sha256": "fc7c445a00567dc24d29418b494d8472e766bc696791895f86a6ae51f820d8f4"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Regression controls for witness admission and source-bound Lean evidence.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"fc7c445a00567dc24d29418b494d8472e766bc696791895f86a6ae51f820d8f4\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Regression controls for witness admission and source-bound Lean evidence.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.contract.yaml"
      ]
    },
    {
      "sha256": "9cdc7f6a6864c59561675d1ed851a961044961de40e84dab97457f6b2b1c782c",
      "bytes": 1041,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
          "language": "Python",
          "sha256": "317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Regression controls for witness admission and source-bound Lean evidence.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Regression controls for witness admission and source-bound Lean evidence.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "89f98289e126b17214dc8c8ca438a6d6c8a008b51ac7c66208f492fb503f1f72",
      "bytes": 1189,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
          "language": "Python",
          "sha256": "fc7c445a00567dc24d29418b494d8472e766bc696791895f86a6ae51f820d8f4"
        },
        "profile": "Non-Numeric",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.966511+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"fc7c445a00567dc24d29418b494d8472e766bc696791895f86a6ae51f820d8f4\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.966511+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.scoring.yaml"
      ]
    },
    {
      "sha256": "0dc5fabeabe2c139a4e2c071f038273b98fb837dfe77e554659825f4b36a5853",
      "bytes": 1189,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py",
          "language": "Python",
          "sha256": "317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8"
        },
        "profile": "Non-Numeric",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:29:33.761291+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"317a04fdfe128a4dd8564ebf062ce99b10d82b7c322132dc81d490a4f48fece8\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:29:33.761291+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.contract.yaml": "9cdc7f6a6864c59561675d1ed851a961044961de40e84dab97457f6b2b1c782c",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_projection_replay.scoring.yaml": "0dc5fabeabe2c139a4e2c071f038273b98fb837dfe77e554659825f4b36a5853"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.contract.score.yaml`
- sha256: `4d6e0f18b0b868945a6482c875d5b4ad30331621230ffeddc64abc3d5061d67b`
- words: 575

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py",
      "language": "Python",
      "sha256": "8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Release integrity regressions for complete, canonical envelopes.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "679abefee3cbf4485f7a3829feb5d49fd2465e2dd5f142617249ce7ea703d451",
  "current_scoring": "21fc1525faa1e2146b9237e65de0f65ffe93c3e64c4a179628dcfdec29613f7a",
  "contract_history": [
    {
      "sha256": "679abefee3cbf4485f7a3829feb5d49fd2465e2dd5f142617249ce7ea703d451",
      "bytes": 1031,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py",
          "language": "Python",
          "sha256": "8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Release integrity regressions for complete, canonical envelopes.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Release integrity regressions for complete, canonical envelopes.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "21fc1525faa1e2146b9237e65de0f65ffe93c3e64c4a179628dcfdec29613f7a",
      "bytes": 1188,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py",
          "language": "Python",
          "sha256": "8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4"
        },
        "profile": "Non-Numeric",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.970585+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"8382deaf424f4b3cf9a495a23768412b8353ffa98296e78cb0afb1a19b3f65e4\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.970585+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.contract.yaml": "679abefee3cbf4485f7a3829feb5d49fd2465e2dd5f142617249ce7ea703d451",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_release_contract.scoring.yaml": "21fc1525faa1e2146b9237e65de0f65ffe93c3e64c4a179628dcfdec29613f7a"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.contract.score.yaml`
- sha256: `6a2c9241d63f1cb7a192a585625be8af11386c6998270029571ad4a10b79cc6e`
- words: 572

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py",
      "language": "Python",
      "sha256": "4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "from fractions import Fraction as Q",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "edcf0e48fdd29035c5ac679b0ac5d1de9678d89616ab1198e8277a56a07f29b6",
  "current_scoring": "b279739037c3795eb695e70fa525dfdc81bae110b06146140761d8136c92bf7e",
  "contract_history": [
    {
      "sha256": "edcf0e48fdd29035c5ac679b0ac5d1de9678d89616ab1198e8277a56a07f29b6",
      "bytes": 995,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py",
          "language": "Python",
          "sha256": "4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "from fractions import Fraction as Q",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"from fractions import Fraction as Q\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "b279739037c3795eb695e70fa525dfdc81bae110b06146140761d8136c92bf7e",
      "bytes": 1187,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py",
          "language": "Python",
          "sha256": "4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e"
        },
        "profile": "Exact",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.974746+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"4339449a7aa8fd0638692c7d51b617db2386763fb06a051e93de2fa8a1f8235e\"\n  },\n  \"profile\": \"Exact\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.974746+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.contract.yaml": "edcf0e48fdd29035c5ac679b0ac5d1de9678d89616ab1198e8277a56a07f29b6",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/code/tests/test_residual_error_budget.scoring.yaml": "b279739037c3795eb695e70fa525dfdc81bae110b06146140761d8136c92bf7e"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/descriptions.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/descriptions.md`
- sha256: `21b2640115eadbf4b6ddcded6d115657e0ae054b90717f42f4fb282c61c23166`
- words: 218

```markdown
# Publication description

A finite study of product-of-marginals retraction and its oblique tangent projector, distinguished from highest-order tensor components and nearest-product trace distance. Closed-system and finite-dilation Taylor estimates use declared norm and site budgets. Six written-only lemmas add finite-jump and mixed Hamiltonian/jump bounds, fixed finite autonomous dilation counterexamples, and a state-acceleration cross-term witness. Nonzero correlation distance alone does not imply entanglement; the two-qubit distance-greater-than-one criterion is attributed to Hall. Scalar Hodge and graded-square examples remain separate from the state-local semigroup coefficient; no quantum-to-cochain dynamics bridge is established. Thirteen ledger claims are mapped separately to numerical examples, six written-only lemmas, and seven stored conditional abstract Lean declarations. Fresh pinned Lean and native Jupyter replay remain pending; no Zenodo deposit is asserted.

## Short description

Finite product-state retractions and higher-cell diagnostics, with a corrected
locality theorem, Hamiltonian and finite-jump Taylor bounds, and explicit
boundaries between residuals, cochains, numerical checks, and abstract Lean
proofs.

## Keywords

product-state retraction; oblique projection; quantum correlations; trace-norm defect; higher-order tensor components; simplicial cochains; Hodge Laplacian; graded square defect; finite Hamiltonian dynamics; Lean 4; evidence boundaries.

## Identity and license

PO-034; technical preprint v0.1 (0.1.0). No DOI is inferred or minted.
Jeremy H. Carroll, independent researcher.
CC-BY-4.0 for the manuscript and documentation; PolyForm Noncommercial 1.0.0
for code, Lean sources, notebooks, and tooling, matching the existing licenses.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/pdf_build_receipt.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/pdf_build_receipt.md`
- sha256: `273b5271d2f1bd24d5273d6e5f34e071cc8ada025c805c0b2974df37350cfec7`
- words: 88

```markdown
# PO034 PDF build receipt

Built and visually reviewed 2026-11-05; typesetting evidence only.

- Canonical Markdown SHA-256: bd152a54bc44887280527130e240caa05090457d00996ca122b67bca3cd6d4af
- TeX SHA-256: 9a5593c36f3eb17d6d5e2e93dfbafe4f61b9939ff23b8f25f031ccac367a0724
- PDF SHA-256: 79b5aa413fb08d744350c3e306cff0e4df86d5aef959276097e34535019bfc6f
- Figure SHA-256: a7acfc14966f9e6c1b6405180d55be424c086e6e5a67e1f537ed85e9f820f083
- Pandoc 3.7.0.2; Tectonic 0.17.0 (XeTeX engine), explicit Latin Modern font files.
- 26 pages; zero missing-glyph and overfull-box diagnostics.
- Inspected title, changed analytic sections, and final supplemental scope pages.
- Commands: `python scripts/build_paper_artifacts.py --tex-only`, then `tectonic --untrusted --keep-logs --keep-intermediates higher_cell_cochain_projection_and_retraction_dynamics.tex`.
- PDF bytes depend on the named typesetting toolchain; no cross-platform PDF byte identity is asserted.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/pdf_build_receipt_2026-10-10.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/pdf_build_receipt_2026-10-10.md`
- sha256: `d8433ceb935ad29ab8799accb7cb3e4f14e80063d3e4b111c5474f860441b780`
- words: 109

```markdown
# PO-034 PDF build receipt

Built 2026-10-10. Typesetting evidence only; no theorem certification.

- Canonical Markdown SHA-256: 4aab3a55219a3f4326ec61bd9669f550bc09ff28ecefb54e6e17a9aa52ba3976
- TeX SHA-256: d3edb49c2614553af6b49ba2f607719528dff6c785a8a95f37979b92c51bf7fc
- PDF SHA-256: 36d2106adef22894c83c0de5d8970d977382cdd1a489d35c66043670951d88a2
- Figure SHA-256: a7acfc14966f9e6c1b6405180d55be424c086e6e5a67e1f537ed85e9f820f083
- Build: Pandoc 3.7.0.2 and MiKTeX-XeTeX 4.16 (MiKTeX 25.12), two passes.
- Result: 24 pages; no overfull boxes or missing-character diagnostics.
- Compiler log and auxiliary labels retained beside the PDF. No table of
  contents is requested by this manuscript template.
- Visual inspection: all 24 pages on contact sheets; changed example page 9
  and interpretation page 18 additionally inspected at reading resolution.
- The figure retains the analytic GHZ-family numerical trace-norm example;
  no empirical convergence evidence is implied.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/publication_revision_receipt.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/publication_revision_receipt.md`
- sha256: `9afb5aa6934739652aa908136ad103fd1ab9988ab3f3631f4bb77a1ec63b5e9f`
- words: 338

```markdown
# PO-034 publication revision receipt

Date: 2026-10-10. Version: v0.1 (0.1.0), unpublished technical preprint.
Reviewed snapshot: 79fd9db728055deb001b7618e321f86e9ed4f97c.
Repair branch starts at remote main df84a59644c2a6837756273ccedd7b1233525407.

## Changes

The current rendered manuscript includes the six written lemmas 4.3a--4.3f.
The residual eigenvalues and singular values are distinguished. The generators
are trace-annihilating; their exponential semigroups preserve trace.
The one-term site-budget specialization declares full support.
Every dilation no-go claim uses a fixed finite carrier, a fixed time-independent
Hermitian Hamiltonian and a fixed initial total state for all nonnegative time.
Correlation distance is attributed to Hall, including the two-qubit sufficient
criterion above one. An explicit nearer product state distinguishes the chosen
marginal-preserving retraction from nearest-product optimization.

The YAML syntax and expanded evidence schema are repaired. The verifier checks
thirteen claims, six written-only proof locations and assumptions, seven numerical
example mappings, and seven stored abstract Lean declarations. Location checks
do not execute or validate the written mathematical proofs.

## Scoped validation

- Python 3.12.10: claim-evidence, release-contract and trace-defect regression
  files only. The exact test result and archive digest were recorded in the
  adjacent release receipt. That unchanged historical record now lives at
  [release_receipt_2026-10-10.json](release_receipt_2026-10-10.json); its digest
  identifies the earlier archive, before this packaging consolidation.
- Static census and direct Python notebook replay are recorded separately
  from fresh Lean compilation and native Jupyter execution.
- The regenerated 24-page PDF was inspected on all-page contact sheets;
  pages 9 and 18 were additionally inspected at reading resolution.
  The current hashes and compiler versions are in the PDF build receipt.
- Both checksum controls and the selected canonical ZIP are qualified against
  the complete current payload. Replay subprocesses must leave the initial
  payload, controls and selected archive unchanged.
- Canonical rebuilding must produce identical ZIP bytes. Release-boundary
  tests include extra bytes, duplicate/case-colliding members, nonregular
  controls, fatal traversal errors and post-replay mutations.

The historical 99-test/coverage receipt remains historical. No full repository
test run, new coverage claim, fresh pinned Lean build, native Jupyter execution,
DOI assignment, Zenodo deposit, merge, or publication approval is asserted.
The quantum-to-cochain dynamics bridge remains open.

Authority effect: None.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/references.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/references.md`
- sha256: `877bed67ddfcca6caa8a07dd66c6825b241a198ed359ff659ddf4328c529a3b0`
- words: 147

```markdown
# Verified primary references

- Lek-Heng Lim, *Hodge Laplacians on graphs*, arXiv:1507.05379
  (2015; revised 2019): <https://arxiv.org/abs/1507.05379>.
  The prior arXiv:1512.04655 citation identified an unrelated astronomy paper
  and was removed.
- Jutho Haegeman, Christian Lubich, Ivan Oseledets, Bart Vandereycken,
  Frank Verstraete, *Unifying time evolution and optimization with matrix
  product states*, Physical Review B 94, 165116 (2016):
  <https://doi.org/10.1103/PhysRevB.94.165116>;
  author preprint <https://arxiv.org/abs/1408.5056>.

- Michael J. W. Hall, *Correlation Distance and Bounds for Mutual Information*
  (2013): <https://arxiv.org/html/1307.2697v1>. Defines the same two-party
  correlation distance and its two-qubit sufficient entanglement threshold.
- Benjamin Aaronson, Rosario Lo Franco, Giuseppe Compagno, Gerardo Adesso,
  *Hierarchy and dynamics of trace distance correlations*, New Journal of
  Physics 15, 093022 (2013): <https://arxiv.org/abs/1307.3953>.
  The nearest product state can differ from the product of marginals.

These references supply background, not the missing quantum-to-cochain bridge.
The placeholder CODA DOI 10.5281/zenodo.1000000 was removed because it was not
a verified identity for the cited work.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/release_receipt_2026-10-10.json`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/release_receipt_2026-10-10.json`
- sha256: `fbfd747dd0cd7c6d680103f1f6b60e94baf58c13f85e83ce3ce42d00d3b6350d`
- words: 394

```json
{
  "schema": "po034.publication-revision.v1",
  "reviewed_snapshot": "79fd9db728055deb001b7618e321f86e9ed4f97c",
  "base_commit": "df84a59644c2a6837756273ccedd7b1233525407",
  "python": "3.12.10 (tags/v3.12.10:0cc8128, Apr  8 2025, 12:21:36) [MSC v.1943 64 bit (AMD64)]",
  "archive_path": "omega_engine_atlas/coda_atlas/F004_papers/002_projection_obstruction/034_higher_cell_cochain_projection_and_retraction_dynamics/034_higher_cell_cochain_projection_and_retraction_dynamics_2026-10-10.zip",
  "archive_sha256": "9a4bdd42a2234be8281de0a20634360de105ea14c08ff628abb3997641ea8631",
  "archive_members": 63,
  "payload_files": 61,
  "manifest_sha256": "ab0ad6e98e5b2edaf71619bf256ed69444ab7056ac5e3d2caf590d02b453c60f",
  "sums_sha256": "cad7729ff68df33c4952c07e405d2d19d064a17a900aa489b18892b32684e145",
  "qualification": "clean extraction; initial payload and controls rechecked after each subprocess",
  "checks": [
    {
      "label": "targeted regressions",
      "command": [
        "C:\\Users\\a343o\\AppData\\Local\\Microsoft\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\\python.exe",
        "-m",
        "pytest",
        "code/tests/test_claim_evidence.py",
        "code/tests/test_release_contract.py",
        "code/tests/test_defect_bounds.py",
        "-q",
        "--import-mode=importlib",
        "--basetemp",
        "C:\\Users\\a343o\\AppData\\Local\\Temp\\po034-q-7hnngm2x\\pytest-tmp",
        "-o",
        "cache_dir=C:\\Users\\a343o\\AppData\\Local\\Temp\\po034-q-7hnngm2x\\pytest-cache"
      ],
      "passed": true,
      "seconds": 6.453,
      "output": "PASS targeted regressions\n........................................................................ [ 97%]\n..                                                                       [100%]\n============================== warnings summary ===============================\ntests/test_release_contract.py::test_full_archive_envelope_rejects_extra_bytes_and_members[duplicate]\n  C:\\Program Files\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_3.12.2800.0_x64__qbz5n2kfra8p0\\Lib\\zipfile\\__init__.py:1611: UserWarning: Duplicate name: 'sample_paper/README.md'\n    return self._open_to_write(zinfo, force_zip64=force_zip64)\n\n-- Docs: https://docs.pytest.org/en/stable/how-to/capture-warnings.html\n74 passed, 1 warning in 4.56s\n"
    },
    {
      "label": "static Lean census",
      "command": [
        "C:\\Users\\a343o\\AppData\\Local\\Microsoft\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\\python.exe",
        "tools/replay_lean_axiom_census.py",
        "--check"
      ],
      "passed": true,
      "seconds": 1.688,
      "output": "PASS static Lean census\nOK higher_cell_cochain_projection_and_retraction_dynamics: Census.lean is up to date\n"
    },
    {
      "label": "direct Python notebook replay",
      "command": [
        "C:\\Users\\a343o\\AppData\\Local\\Microsoft\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\\python.exe",
        "scripts/replay_notebook.py",
        "--direct"
      ],
      "passed": true,
      "seconds": 3.359,
      "output": "PASS direct Python notebook replay\nPASS direct-python-exec: 7 code cells; source 958d8fc23e44f036f6c07bc0e57d98d49deb83b47905df9f0fdaf7b770d57262; recorded=False\n"
    },
    {
      "label": "selected ZIP integrity and evidence mappings",
      "command": [
        "C:\\Users\\a343o\\AppData\\Local\\Microsoft\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\\python.exe",
        "verify_deposit.py",
        "--integrity-only",
        "--archive",
        "C:\\Users\\a343o\\.codex\\worktrees\\main-fresh-20261010\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\projection_obstruction\\higher_cell_cochain_projection_and_retraction_dynamics\\higher_cell_cochain_projection_and_retraction_dynamics_2026-10-10.zip"
      ],
      "passed": true,
      "seconds": 2.609,
      "output": "PASS selected ZIP integrity and evidence mappings\nPASS complete payload, manifests, and canonical ZIP\nPASS claim mappings: 13 claims; 6 written-only; 7 numerical example mappings; 7 stored conditional abstract Lean targets (no fresh execution implied)\nPASS integrity only; tests, notebook execution, and Lean compilation not run\n"
    }
  ],
  "not_executed": [
    "full repository pytest",
    "fresh pinned Lean compilation",
    "native Jupyter kernel",
    "new coverage measurement",
    "Zenodo deposition"
  ],
  "control_mutation_scope": "OS file-type/reparse/symlink attributes simulated while bytes remain identical; no claim of Windows symlink creation",
  "authority_effect": "None",
  "execution_archive_sha256": "496a3e4200d50126587794686db163864f7fbb0add5209df19ba18c3d28c30ac",
  "final_integrity_check": {
    "command": [
      "C:\\Users\\a343o\\AppData\\Local\\Microsoft\\WindowsApps\\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\\python.exe",
      "verify_deposit.py",
      "--integrity-only",
      "--archive",
      "C:\\Users\\a343o\\.codex\\worktrees\\main-fresh-20261010\\the_symbol_game\\omega_engine_atlas\\coda_atlas\\papers\\projection_obstruction\\higher_cell_cochain_projection_and_retraction_dynamics\\higher_cell_cochain_projection_and_retraction_dynamics_2026-10-10.zip"
    ],
    "cwd": "clean extraction",
    "exit_code": 0,
    "output": "PASS complete payload, manifests, and canonical ZIP\nPASS claim mappings: 13 claims; 6 written-only; 7 numerical example mappings; 7 stored conditional abstract Lean targets (no fresh execution implied)\nPASS integrity only; tests, notebook execution, and Lean compilation not run\n",
    "archive_sha256": "9a4bdd42a2234be8281de0a20634360de105ea14c08ff628abb3997641ea8631"
  },
  "evidence_carry_forward": "The 74 focused tests, static census and direct notebook replay used execution_archive_sha256. Subsequent payload differences are date-line Markdown hard-break formatting, its source hash receipt, and preservation of the existing short-description/keywords/identity/license sections. TeX/PDF/compiler outputs and all executable evidence bytes remain identical. Final selected ZIP integrity was rechecked from a new clean extraction; no redundant test rerun.",
  "byte_identical_rebuild": true,
  "payload_delta_after_execution": [
    "higher_cell_cochain_projection_and_retraction_dynamics.md",
    "docs/descriptions.md",
    "docs/pdf_build_receipt.md"
  ],
  "format_checks": "Markdownlint and authored-file git diff whitespace check pass; unmodified raw XeLaTeX .log/.aux whitespace is retained as compiler output."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/review_receipt.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/review_receipt.md`
- sha256: `e6573780491351d0ca99a7bfa8fdd74d50e047c9c2511327ee8bfbf7c0af9835`
- words: 541

```markdown
# PO-034 correction and review receipt

This is a historical receipt for the 2026-10-08 candidate.
The [2026-10-10 revision receipt](publication_revision_receipt.md) supersedes
its artifact page count and pending mathematical-work inventory.
Its 99-test, coverage, and notebook results were not rerun wholesale.

Date: 2026-10-08. Baseline commit: c33fb25be7f7bb340eb7345d90134dc116bac244.
Scope: technical preprint v0.1 (0.1.0) candidate. No merge or Zenodo publication.

## Findings resolved

- The prior proper-support tangent-isolation theorem was false. The corrected
  paper establishes one-site isolation, demonstrates a two-body triangle residual,
  and introduces the distinct R_k projector for the highest-order component.
- Subsystem count and simplicial degree were mixed; p=k-1 is now explicit.
  Boundary-state tangent language and the full-space derivative are qualified.
- The Taylor remainder proof used an unsupported local interaction budget.
  The corrected proof uses the whole Hamiltonian norm and uniform bounds.
- A polar residual witness was falsely said to annihilate the tangent space.
  An exact diagonal counterexample and numerical regression now refute that.
- Hodge/cochain claims were conflated with quantum entanglement. Scalar
  coefficients and the required observation maps are now stated.
- Square signs and semigroup curvature were conflated. Separate formulas and
  a directly totalized sign example replace the unsupported bridge.
- No-op boundary projection, subset ordering, fake vertical nilpotence, scalar
  adapter-loss subtraction, norm-based cycle inference, and verified mock
  receipts were repaired.
- The previous manifest sets and ZIP disagreed. The revised release contract
  checks the full regular payload, both controls, member bytes and envelope.

## Executed validation

- Python 3.12.14; 99 tests passed, including seven archive-contract regressions.
- Core statement coverage: 376/388 statements (96.91%, displayed as 97%).
- Ruff passes with the explicit code/pyproject.toml configuration.
- Mypy 1.19.1 passes on seven core source files.
- The revised notebook executes all seven code cells in explicit direct
  Python mode, from a temporary working directory outside the package.
  Source digest: 958d8fc23e44f036f6c07bc0e57d98d49deb83b47905df9f0fdaf7b770d57262.
  Outputs identify that method; no native-kernel claim is made.
- The static Lean census matches seven stored target declarations. Noncomment
  Lean source text is unchanged from the verified baseline; details and hashes
  are in lean4/evidence_scope.json. Proof terms and the stored report are preserved.
- The 10-page TeX/PDF rebuild and all-page visual inspection are recorded in
  docs/pdf_build_receipt.md.
- Both metadata files now use one description, creator list, version, keyword
  list, and the existing manuscript/code license split.

## Pending full replay gates

Fresh pinned Lean replay failed because Lake is unavailable on PATH in this
environment. The upstream [Lean 4.34.1 release](https://github.com/leanprover/lean4/releases/tag/v4.34.1) exists (2026-09-24); the pin is retained. A stored report and static source comparison do not replace a build.

Native Jupyter replay failed during kernel startup after socket/interface
operations were denied. The kernel died before replying to kernel_info.
The driver has an explicit direct mode; native execution never falls back
silently. The default verifier attempts both fresh gates and fails if either
cannot complete. The --review option checks the numerical review scope only.

No deposition identity was verified for PO-034. The earlier RELEASED label
was replaced with technical preprint v0.1 (0.1.0) candidate status. Manuscript
package version 0.1.0 is set; no DOI or new publication was minted.

## Remaining mathematical work

A concrete Lean density-matrix instantiation, any sharper local interaction
budget theorem, a declared general sheaf model, and a proved quantum-to-cochain
dynamics bridge remain open. None is inferred from the corrected examples.

Authority effect: None.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.contract.score.yaml`
- sha256: `849f9e3ccac742a0c748ed657848eb26db2be474b493cd4e33036234cf6ebd99`
- words: 584

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py",
      "language": "Python",
      "sha256": "6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Check the two scalar witnesses; rejection checks survive Python -O.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "0e3af493709c8b21b44de8e4820944ed58ad6717b5122242f2e928664282d2ba",
  "current_scoring": "479e3830bea153488e6d10cc856cf79bc1ceb276d6a9c7bfa57871cd267bf643",
  "contract_history": [
    {
      "sha256": "0e3af493709c8b21b44de8e4820944ed58ad6717b5122242f2e928664282d2ba",
      "bytes": 1036,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py",
          "language": "Python",
          "sha256": "6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Check the two scalar witnesses; rejection checks survive Python -O.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Check the two scalar witnesses; rejection checks survive Python -O.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "479e3830bea153488e6d10cc856cf79bc1ceb276d6a9c7bfa57871cd267bf643",
      "bytes": 1184,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py",
          "language": "Python",
          "sha256": "6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89"
        },
        "profile": "Exact",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.978463+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"6b29cae8be355a4f4a89ea66aa32026963b2445b04fbdf9ccf477a928d33ed89\"\n  },\n  \"profile\": \"Exact\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.978463+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.contract.yaml": "0e3af493709c8b21b44de8e4820944ed58ad6717b5122242f2e928664282d2ba",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/checker.scoring.yaml": "479e3830bea153488e6d10cc856cf79bc1ceb276d6a9c7bfa57871cd267bf643"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/verification.json`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/verification.json`
- sha256: `337a45008b0014eb2bdadb554c6edb2c40f72080cd98c77d08c2edacbf282b7a`
- words: 64

```json
{
  "date": "2026-10-23",
  "version": "0.2.0",
  "tests_passed": 155,
  "command": {
    "command": [
      "py",
      "-3.12",
      "-B",
      "verify_deposit.py"
    ],
    "cwd": "papers/higher_cell_cochain_projection_and_retraction_dynamics",
    "exit_code": 0,
    "seconds": 42.86142826080322
  },
  "lean_scope": "Fresh Lean 4.35.0 build and 7 selected conditional abstract declarations.",
  "new_lean_declarations": 0,
  "new_analytic_results": "Written proofs with stated premises; scalar arithmetic checks do not validate trajectory enclosures.",
  "pdf_layout": {
    "pages": 25,
    "inspected_pages": [
      19,
      20,
      21
    ],
    "pdf_sha256": "fad767800574540c78392a25beb0dce9544c356c1731351f1855affeffba4081"
  }
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/verification.txt`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/docs/residual_error_budget/verification.txt`
- sha256: `4d6d627e08277e08bc0c0750601fca3e8fbb8e163196cbeb6a609e77dd2d779a`
- words: 174

```text
PASS complete payload, manifests, and canonical ZIP
PASS claim mappings: 14 claims; 7 written-only; 7 numerical example mappings; 7 stored conditional abstract Lean targets (no fresh execution implied)
PASS numerical regressions
........................................................................ [ 46%]
........................................................................ [ 92%]
...........                                                              [100%]
============================== warnings summary ===============================
tests/test_release_contract.py::test_full_archive_envelope_rejects_extra_bytes_and_members[duplicate]
  C:\Program Files\WindowsApps\PythonSoftwareFoundation.Python.3.12_3.12.2800.0_x64__qbz5n2kfra8p0\Lib\zipfile\__init__.py:1611: UserWarning: Duplicate name: 'sample_paper/README.md'
    return self._open_to_write(zinfo, force_zip64=force_zip64)

-- Docs: https://docs.pytest.org/en/stable/how-to/capture-warnings.html
155 passed, 1 warning in 8.49s
PASS static Lean census
OK higher_cell_cochain_projection_and_retraction_dynamics: Census.lean is up to date
PASS fresh pinned Lean replay
OK higher_cell_cochain_projection_and_retraction_dynamics: replayed census successfully
PASS native Jupyter replay
PASS native-jupyter-kernel: 7 code cells; source 958d8fc23e44f036f6c07bc0e57d98d49deb83b47905df9f0fdaf7b770d57262; recorded=False
C:\Users\a343o\AppData\Local\Packages\PythonSoftwareFoundation.Python.3.12_qbz5n2kfra8p0\LocalCache\local-packages\Python312\site-packages\zmq\_future.py:718: RuntimeWarning: Proactor event loop does not implement add_reader family of methods required for zmq. Registering an additional selector thread for add_reader support via tornado. Use `asyncio.set_event_loop_policy(WindowsSelectorEventLoopPolicy())` to avoid this warning.
  self._get_loop()
[IPKernelApp] WARNING | Kernel is running over TCP without encryption. All communication (including code and outputs) is sent in plain text and is susceptible to eavesdropping. Use IPC transport or launch with kernel manager-provisioned CurveZMQ keys to enable transport encryption.
PASS complete replay gate; authority effect: None

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/jupyter_notebooks/034_higher_cell_projection_demo.ipynb`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/jupyter_notebooks/034_higher_cell_projection_demo.ipynb`
- sha256: `a91be02c3bcef924f26ee02479d1031859046648d0972e8c3003934189129cc9`
- words: 1038

```text
{
 "cells": [
  {
   "cell_type": "markdown",
   "id": "po034-00",
   "metadata": {},
   "source": [
    "# PO-034: finite product residuals and higher-cell evidence\n",
    "\n",
    "Technical preprint v0.1 (0.1.0). Authority effect: None.\n",
    "\n",
    "Install the package with the pinned code/uv.lock before execution.\n",
    "This notebook uses NumPy floating-point arithmetic. It distinguishes Q from\n",
    "R_k, compares an analytic state with a proved bound, and keeps scalar Hodge\n",
    "calculations separate from quantum interpretation."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 1,
   "id": "po034-01",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Finite numerical modules imported.\n"
     ]
    }
   ],
   "source": [
    "import numpy as np\n",
    "from coda_higher_cell import (\n",
    "    k_cell_tangent_projector, k_cell_normal_projector, highest_order_correlation_projector,\n",
    "    verify_marginal_preservation, verify_generalized_tangent_isolation,\n",
    "    SimplicialComplex, simplicial_boundary_matrix, simplicial_laplacian, hodge_decomposition,\n",
    "    short_time_k_party_defect_lower_bound, schatten1_dual_witness,\n",
    "    PrimeTriadCarrier, prime_triad_carrier_declaration, can_continue_predicate,\n",
    ")\n",
    "from coda_higher_cell.k_cell_retraction import tensor_product_list, embed_local_operator\n",
    "from coda_higher_cell.defect_bounds import schatten_1_norm, evaluate_k_party_trace_defect\n",
    "from coda_higher_cell.bicomplex_ddc import DoubleBicomplex, bicomplex_curvature_tensor, ddc_trace_sequence_evaluation\n",
    "from coda_higher_cell.prime_triad_bridge import adapter_loss_ledger\n",
    "print(\"Finite numerical modules imported.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-02",
   "metadata": {},
   "source": [
    "## 1. Product projector: idempotence and single-site marginals\n",
    "\n",
    "Three subsystems form a degree-2 simplex. The numerical checks below use mixed, full-rank reference factors."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 2,
   "id": "po034-03",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Idempotence error: 1.973e-15; single-site marginals preserved.\n"
     ]
    }
   ],
   "source": [
    "dims = [2, 2, 2]\n",
    "rng = np.random.default_rng(42)\n",
    "marginals = []\n",
    "for d in dims:\n",
    "    a = rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))\n",
    "    rho = a @ a.conj().T\n",
    "    marginals.append(rho/np.trace(rho))\n",
    "a = rng.normal(size=(8,8)) + 1j*rng.normal(size=(8,8))\n",
    "z = a + a.conj().T\n",
    "z -= np.trace(z)*np.eye(8)/8\n",
    "pz = k_cell_tangent_projector(z,marginals,dims)\n",
    "error = np.linalg.norm(k_cell_tangent_projector(pz,marginals,dims)-pz)\n",
    "assert error < 1e-11 and verify_marginal_preservation(z,marginals,dims)\n",
    "print(f\"Idempotence error: {error:.3e}; single-site marginals preserved.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-04",
   "metadata": {},
   "source": [
    "## 2. A two-body counterexample inside a triangle\n",
    "\n",
    "One-site terms are tangent. For \\(H=X_1X_2I_3\\) at \\(|000\\rangle\\),\n",
    "the product-state residual QL is nonzero, while the distinct highest-order\n",
    "component R3 L vanishes."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 3,
   "id": "po034-05",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Two-body Q residual norm: 2.000000; R3 norm: 0.000e+00\n"
     ]
    }
   ],
   "source": [
    "x = np.array([[0,1],[1,0]],dtype=complex)\n",
    "rho0 = np.diag([1.,0.])\n",
    "reference = [rho0]*3\n",
    "rho_product = tensor_product_list(reference)\n",
    "h_two = embed_local_operator(np.kron(x,x),[0,1],dims)\n",
    "l_two = -1j*(h_two @ rho_product-rho_product @ h_two)\n",
    "q_two = k_cell_normal_projector(l_two,reference,dims)\n",
    "r_two = highest_order_correlation_projector(l_two,reference,dims)\n",
    "assert verify_generalized_tangent_isolation(x,[0],reference,dims)\n",
    "assert not verify_generalized_tangent_isolation(np.kron(x,x),[0,1],reference,dims)\n",
    "assert np.allclose(q_two,l_two) and np.allclose(r_two,0)\n",
    "assert abs(schatten_1_norm(q_two)-2) < 1e-12\n",
    "print(f\"Two-body Q residual norm: {schatten_1_norm(q_two):.6f}; R3 norm: {schatten_1_norm(r_two):.3e}\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-06",
   "metadata": {},
   "source": [
    "## 3. Actual GHZ-family states versus the Hamiltonian bound\n",
    "\n",
    "Here \\(\\|H\\|_\\infty=g=1\\) for the entire closed-system Hamiltonian.\n",
    "Construct the analytic state, not just the bound polynomial.\n",
    "The distance is to the product of marginals; it is not a separability test."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 4,
   "id": "po034-07",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "t=0.000000: numerical defect=0.00000000, lower bound=0.00000000\n",
      "t=0.001000: numerical defect=0.00200300, lower bound=0.00194600\n",
      "t=0.005000: numerical defect=0.01007486, lower bound=0.00865000\n",
      "t=0.018519: numerical defect=0.03805849, lower bound=0.01851852\n",
      "Fixed linear trace observation on the degree-2 cell: 2.000000\n"
     ]
    }
   ],
   "source": [
    "h_ghz = tensor_product_list([x]*3)\n",
    "l_ghz = -1j*(h_ghz @ rho_product-rho_product @ h_ghz)\n",
    "nu = schatten_1_norm(k_cell_normal_projector(l_ghz,reference,dims))\n",
    "w_ghz,norm_ghz,err_ghz = schatten1_dual_witness(l_ghz)\n",
    "assert abs(nu-2) < 1e-12 and err_ghz < 1e-12\n",
    "for t in [0.,0.001,0.005,1/54]:\n",
    "    psi = np.zeros(8,dtype=complex)\n",
    "    psi[0],psi[7] = np.cos(t),-1j*np.sin(t)\n",
    "    defect = evaluate_k_party_trace_defect(np.outer(psi,psi.conj()),dims)\n",
    "    bound,threshold,in_window = short_time_k_party_defect_lower_bound(nu,3,1,t)\n",
    "    assert in_window and defect+1e-12 >= bound\n",
    "    print(f\"t={t:.6f}: numerical defect={defect:.8f}, lower bound={bound:.8f}\")\n",
    "fixed_b = np.zeros((8,8),dtype=complex)\n",
    "fixed_b[7,0],fixed_b[0,7] = -1j,1j\n",
    "observed_scalar = float(np.vdot(fixed_b,l_ghz).real)\n",
    "print(f\"Fixed linear trace observation on the degree-2 cell: {observed_scalar:.6f}\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-08",
   "metadata": {},
   "source": [
    "## 4. Polar optimality does not imply tangent annihilation\n",
    "\n",
    "A diagonal normal residual at a mixed product reference has a norm-optimal polar witness with nonzero pairing against a tangent vector."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 5,
   "id": "po034-09",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Optimal norm witness; tangent pairing = -0.666667. Separable classical defect = 1.\n"
     ]
    }
   ],
   "source": [
    "rhoa,rhob = np.diag([0.75,0.25]),np.diag([1/3,2/3])\n",
    "n = np.diag([1,-1,-1,1])\n",
    "w,norm_w,alignment = schatten1_dual_witness(n)\n",
    "tangent = np.kron(np.diag([1,-1]),rhob)\n",
    "assert np.allclose(k_cell_normal_projector(n,[rhoa,rhob],[2,2]),n)\n",
    "assert norm_w <= 1+1e-12 and alignment < 1e-12\n",
    "pairing = np.vdot(w,tangent).real\n",
    "assert abs(pairing+2/3) < 1e-12\n",
    "classical = np.diag([0.5,0,0,0.5])\n",
    "assert abs(evaluate_k_party_trace_defect(classical,[2,2])-1) < 1e-12\n",
    "print(f\"Optimal norm witness; tangent pairing = {pairing:.6f}. Separable classical defect = 1.\")"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-10",
   "metadata": {},
   "source": [
    "## 5. Ordinary scalar Hodge decomposition\n",
    "\n",
    "Edge order is (01),(02),(12). A hollow triangle has harmonic vector (1,-1,1); a filled triangle has no degree-1 harmonic mode. No protected-entanglement interpretation is asserted."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 6,
   "id": "po034-11",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Hollow harmonic component: [ 1. -1.  1.]\n",
      "Filled triangle Delta1 eigenvalues: [3. 3. 3.]\n"
     ]
    }
   ],
   "source": [
    "hollow = SimplicialComplex([(0,1),(0,2),(1,2)])\n",
    "filled = SimplicialComplex([(0,1,2)])\n",
    "cycle = np.array([1.,-1.,1.])\n",
    "exact,coexact,harmonic = hodge_decomposition(cycle,hollow,1)\n",
    "assert np.allclose(harmonic,cycle)\n",
    "b1,b2 = simplicial_boundary_matrix(filled,1),simplicial_boundary_matrix(filled,2)\n",
    "assert np.array_equal(b1 @ b2,np.zeros((3,1)))\n",
    "assert np.array_equal(simplicial_laplacian(filled,1),3*np.eye(3))\n",
    "print(\"Hollow harmonic component:\",harmonic.real)\n",
    "print(\"Filled triangle Delta1 eigenvalues:\",np.linalg.eigvalsh(simplicial_laplacian(filled,1)))"
   ]
  },
  {
   "cell_type": "markdown",
   "id": "po034-12",
   "metadata": {},
   "source": [
    "## 6. A typed square and a truthful seven-label schema\n",
    "\n",
    "C=dh dv-dv dh; the mixed D^2 block is (-1)^p C. The demonstration double complex is nilpotent and commuting. The protocol helper does not execute or verify quantum operations."
   ]
  },
  {
   "cell_type": "code",
   "execution_count": 7,
   "id": "po034-13",
   "metadata": {},
   "outputs": [
    {
     "name": "stdout",
     "output_type": "stream",
     "text": [
      "Square defect: [[-1.  1.]]\n",
      "Schema labels: ['E', 'R', 'C', 'Lambda', 'D', 'M', 'T'] ; verified: False\n",
      "Carrier check scope: metadata completeness; evidence contents not replayed\n",
      "Continuation policy: CONTINUE_ASCENT: local policy permits a next check; no authority is granted\n"
     ]
    }
   ],
   "source": [
    "dh = np.array([[1.,-1.]])\n",
    "square = bicomplex_curvature_tensor(dh,dh,np.eye(2),np.array([[2.]]))\n",
    "assert np.array_equal(square,-dh)\n",
    "double = DoubleBicomplex(filled)\n",
    "assert np.allclose(double.vertical_differential(0,1) @ double.vertical_differential(0,0),0)\n",
    "receipt = ddc_trace_sequence_evaluation(\"triangle\",nu)\n",
    "assert len(receipt[\"trace_sequence\"]) == 7 and not receipt[\"receipt_verified\"]\n",
    "loss = adapter_loss_ledger(np.diag([1,-1]),[-np.diag([1,-1])])\n",
    "assert abs(loss-4) < 1e-12\n",
    "carrier = PrimeTriadCarrier(\n",
    "    \"triangle\",2,(0,1,2),nu,loss,bool(norm_ghz <= 1+1e-12 and err_ghz < 1e-12),80,\n",
    "    \"notebook:triangle-incidence\",\"notebook:fixed-trace-observation\",\"notebook:GHZ-SVD\",\"state:GHZ-initial\",\n",
    ")\n",
    "declaration = prime_triad_carrier_declaration(carrier)\n",
    "allowed,reason = can_continue_predicate(carrier,3)\n",
    "assert declaration[\"declaration_valid\"] and allowed\n",
    "print(\"Square defect:\",square.real)\n",
    "print(\"Schema labels:\",receipt[\"trace_sequence\"],\"; verified:\",receipt[\"receipt_verified\"])\n",
    "print(\"Carrier check scope:\",declaration[\"validation_scope\"])\n",
    "print(\"Continuation policy:\",reason)"
   ]
  }
 ],
 "metadata": {
  "kernelspec": {
   "display_name": "Python 3 (PO-034)",
   "language": "python",
   "name": "python3"
  },
  "language_info": {
   "name": "python",
   "version": "3.12"
  },
  "po034_execution": {
   "cell_source_sha256": "958d8fc23e44f036f6c07bc0e57d98d49deb83b47905df9f0fdaf7b770d57262",
   "code_cells": 7,
   "date": "2026-10-08",
   "kernel_replay": false,
   "method": "direct-python-exec",
   "python": "3.12.10"
  }
 },
 "nbformat": 4,
 "nbformat_minor": 5
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/axiom_report.txt`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/axiom_report.txt`
- sha256: `d15f5b16cd005523e746a0630699d8a2df1b8017cdf1629e420cf251df9a2b14`
- words: 49

```text
'HigherCell.theorem41_marginal_preservation' does not depend on any axioms
'HigherCell.theorem41_idempotence' does not depend on any axioms
'HigherCell.theorem41_normal_annihilates_tangent' does not depend on any axioms
'HigherCell.theorem42_P_sigma_one_local' does not depend on any axioms
'HigherCell.theorem42_one_local_isolation' does not depend on any axioms
'HigherCell.theorem42_tangent_isolation' does not depend on any axioms
'HigherCell.theorem42_tangent_fixed' does not depend on any axioms

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/evidence_scope.json`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/evidence_scope.json`
- sha256: `8eaf499cfe5631ca624de8278e2f61d39eb4c745dca36c89bb632991299fbb3f`
- words: 99

```json
{
  "review_date": "2026-10-02",
  "baseline_commit": "f421aea24666bfd77b9cb5dba7aff00988db0cbc",
  "toolchain": "leanprover/lean4:v4.34.1",
  "upstream_release_verified": "2026-09-24",
  "evidence_method": "stored seven-target report; static census and noncomment source comparison",
  "fresh_compilation": false,
  "concrete_matrix_instantiation": false,
  "axiom_report_sha256": "d15f5b16cd005523e746a0630699d8a2df1b8017cdf1629e420cf251df9a2b14",
  "sources": [
    {
      "path": "lean4/Census.lean",
      "baseline_git_blob": "a5a5de89c88fc2949f7c9e39c124e4027412bdb8",
      "current_sha256": "d98fcfb9560c744d11db675bf417b891d932a37018ff4d74a58d859d1442e61d",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/HigherCell.lean",
      "baseline_git_blob": "7fcdb11719cb16ecbded1af58bcc4e94db954514",
      "current_sha256": "0729a50443d03446faa1969e956df84d2e2df0da7680fd6567fd949588cc6070",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/HigherCell/AxiomAudit.lean",
      "baseline_git_blob": "0a199006b70266e212e36511b8879255ab50d9c0",
      "current_sha256": "eb0244865fef6931efc446224082aacdc48fb5d30e7664dbdc79e03c6543afe6",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/HigherCell/Core.lean",
      "baseline_git_blob": "b3dc8d00eed561e9f2b0c96c37fa9b8620d42693",
      "current_sha256": "9b94f5c269c5104a87fead1700c9d492615b73a1e71d0e92217becf9ef9d1777",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/HigherCell/Theorem41_Idempotence.lean",
      "baseline_git_blob": "3ce8ed764df7d8d5e236065a0642b5452d41537a",
      "current_sha256": "e227bd726f269a3aa9dd3348e62ac01ece8ae9b267456d7b23e2b5b828780759",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/HigherCell/Theorem42_Isolation.lean",
      "baseline_git_blob": "cd3af98bedb8816e032d061bcac26f0fa4151bfd",
      "current_sha256": "8a450e9903a80ea1123e72264cfe2a7f84dca75b8ab6e18d8812077c8fc7e575",
      "noncomment_source_unchanged": true
    },
    {
      "path": "lean4/lakefile.lean",
      "baseline_git_blob": "ec6bda593c2a10068f000a9deb066054b2e0283f",
      "current_sha256": "5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083",
      "noncomment_source_unchanged": false
    }
  ]
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lake-manifest.json`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lake-manifest.json`
- sha256: `3e88d83a0258ed479b26b15d2d66265d6893070eb6cbf9eb973999ada95d841a`
- words: 12

```json
{"version": "1.2.0",
 "packagesDir": ".lake/packages",
 "packages": [],
 "name": "coda_higher_cell_lean",
 "lakeDir": ".lake",
 "fixedToolchain": false}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.contract.score.yaml`
- sha256: `e3e423219855f2dd4b22d75b3029506e2b8d7edbb226442d72701e22cbea360d`
- words: 565

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean",
      "language": "Lean 4",
      "sha256": "5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "import Lake",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "fa13ed1d1118d07b02c00a22607515fa2cf6ed18924d3f33ac0a4aa4e27f2f55",
  "current_scoring": "016bdddf3b84b07ff5e006f6c039269e36e7d0bf5a1e6769159216ea123faf00",
  "contract_history": [
    {
      "sha256": "fa13ed1d1118d07b02c00a22607515fa2cf6ed18924d3f33ac0a4aa4e27f2f55",
      "bytes": 950,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean",
          "language": "Lean 4",
          "sha256": "5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "import Lake",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"import Lake\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "016bdddf3b84b07ff5e006f6c039269e36e7d0bf5a1e6769159216ea123faf00",
      "bytes": 1176,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean",
          "language": "Lean 4",
          "sha256": "5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083"
        },
        "profile": "Symbolic/Formal",
        "level": "L1",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L1D",
        "evaluation_timestamp": "2026-11-05T23:14:55.989257+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"5c5fe4cc383425e6bb7948d6833c52e2ff33a4d9832f1188dfb69d2c55e81083\"\n  },\n  \"profile\": \"Symbolic/Formal\",\n  \"level\": \"L1\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L1D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.989257+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.contract.yaml": "fa13ed1d1118d07b02c00a22607515fa2cf6ed18924d3f33ac0a4aa4e27f2f55",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/lakefile.scoring.yaml": "016bdddf3b84b07ff5e006f6c039269e36e7d0bf5a1e6769159216ea123faf00"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.contract.score.yaml`
- sha256: `aabc0ed20bb37f9c319a3f4ce37af28b6cb86447cdae7b009119d8469ae8ce13`
- words: 565

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean",
      "language": "Lean 4",
      "sha256": "ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "import Mathlib.Analysis.Normed.Operator.NormedSpace",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "9fb0cc827b498a2bdc9f5beded4566160ee4e924811cb292c61966988f17593d",
  "current_scoring": "edbbe49fe170d48d979887803aef0fc8631bed78a07b40fcd5e1e7953b9a5e45",
  "contract_history": [
    {
      "sha256": "9fb0cc827b498a2bdc9f5beded4566160ee4e924811cb292c61966988f17593d",
      "bytes": 998,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean",
          "language": "Lean 4",
          "sha256": "ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "import Mathlib.Analysis.Normed.Operator.NormedSpace",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"import Mathlib.Analysis.Normed.Operator.NormedSpace\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "edbbe49fe170d48d979887803aef0fc8631bed78a07b40fcd5e1e7953b9a5e45",
      "bytes": 1184,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean",
          "language": "Lean 4",
          "sha256": "ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102"
        },
        "profile": "Symbolic/Formal",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:14:55.981764+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"ff223ed9e8d9634331679157652d9e670889449a14e06f8150bb42577b686102\"\n  },\n  \"profile\": \"Symbolic/Formal\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.981764+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.contract.yaml": "9fb0cc827b498a2bdc9f5beded4566160ee4e924811cb292c61966988f17593d",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionBounds.scoring.yaml": "edbbe49fe170d48d979887803aef0fc8631bed78a07b40fcd5e1e7953b9a5e45"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.contract.score.yaml`
- sha256: `9bfbce9db7167b866adc4ba7e2203ea860bc05e5862525b59165690d88572a42`
- words: 565

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean",
      "language": "Lean 4",
      "sha256": "fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "import ProjectionBounds",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "9cae8df8253874ce101f130a6c98f4e18e3d8532d1440168a5c2db3e558de73c",
  "current_scoring": "1623bd5ddeb4d702c07f029aa7d1d83bd6d679bfd11b62ca3802e607c5a8e332",
  "contract_history": [
    {
      "sha256": "9cae8df8253874ce101f130a6c98f4e18e3d8532d1440168a5c2db3e558de73c",
      "bytes": 970,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean",
          "language": "Lean 4",
          "sha256": "fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "import ProjectionBounds",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"import ProjectionBounds\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "1623bd5ddeb4d702c07f029aa7d1d83bd6d679bfd11b62ca3802e607c5a8e332",
      "bytes": 1184,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean",
          "language": "Lean 4",
          "sha256": "fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081"
        },
        "profile": "Symbolic/Formal",
        "level": "L1",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L1D",
        "evaluation_timestamp": "2026-11-05T23:14:55.985489+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.lean\",\n    \"language\": \"Lean 4\",\n    \"sha256\": \"fc22af900d3e43a905cd75b1e264b7b49521b88edf2a35cec0895efe27b0a081\"\n  },\n  \"profile\": \"Symbolic/Formal\",\n  \"level\": \"L1\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L1D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.985489+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.contract.yaml": "9cae8df8253874ce101f130a6c98f4e18e3d8532d1440168a5c2db3e558de73c",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/lean4/ProjectionCensus.scoring.yaml": "1623bd5ddeb4d702c07f029aa7d1d83bd6d679bfd11b62ca3802e607c5a8e332"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/README.md`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/lean4/README.md`
- sha256: `925b7ff6f586829f2f9e46d309ed8877dafbfed739a41d9edcd076fbaeb38b7e`
- words: 204

```markdown
# Formal evidence scope

Lean is pinned to 4.35.0. The seven declarations in the stored axiom report
are conditional abstract additive projector identities. The structure
`SimplexOperatorSpace` supplies additivity, normalization, and same-site /
different-site trace-embedding laws as explicit hypotheses.

Theorem 4.1's formal declarations establish marginal preservation,
idempotence, and Q(PZ)=0 under those hypotheses. Theorem 4.2's declarations
establish one-site isolation and isolation of a vector already assumed to
lie in im(P). They do not show that every proper-support Hamiltonian
commutator is tangent. No density-matrix, SVD, Hamiltonian Taylor bound,
Hodge complex, or DDC model is instantiated in Lean.

The stored report says these declarations use no global logical axioms.
That does not mean there are no mathematical assumptions. Comments were
corrected during review; proof terms and the report were preserved.
The earlier review lacked a pinned build. On 2026-10-23, a fresh isolated Lean 4.35.0 build and all seven census entries passed. The new perturbation bounds remain written proofs.

From this directory, on a machine with the pinned toolchain:

``​`bash
lake build
lake env lean Census.lean
``​`

From the package root:

``​`bash
python tools/replay_lean_axiom_census.py --check
python tools/replay_lean_axiom_census.py --replay
``​`

The first command checks generated text and the report inventory.
Only the second attempts compilation and a fresh axiom replay.

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.contract.score.yaml`
- sha256: `d6fefb489c012ed7b6fc3ad33036dcc0017a0b0b6bc8394b1b1a1d999c910de0`
- words: 584

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py",
      "language": "Python",
      "sha256": "bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Build the corrected PO-034 manuscript; typesetting is not mathematical evidence.\"\"\"",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "d50fe0a5271790603cc2c8d52643abb7cfda1030a8ee9f9f28339649c4f7ab5e",
  "current_scoring": "42886efe23a5611a11819bb404aae16c5b3ee0db99117dc16e43aaff9d52c387",
  "contract_history": [
    {
      "sha256": "d50fe0a5271790603cc2c8d52643abb7cfda1030a8ee9f9f28339649c4f7ab5e",
      "bytes": 1044,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py",
          "language": "Python",
          "sha256": "bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Build the corrected PO-034 manuscript; typesetting is not mathematical evidence.\"\"\"",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Build the corrected PO-034 manuscript; typesetting is not mathematical evidence.\\\"\\\"\\\"\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "42886efe23a5611a11819bb404aae16c5b3ee0db99117dc16e43aaff9d52c387",
      "bytes": 1185,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py",
          "language": "Python",
          "sha256": "bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094"
        },
        "profile": "Non-Numeric",
        "level": "L2",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L2D",
        "evaluation_timestamp": "2026-11-05T23:14:55.991963+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"bed64ffae61fb0e1214cb2efb57b0e67d17f0578090154b5c1c3fd57956ce094\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L2\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L2D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.991963+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.contract.yaml": "d50fe0a5271790603cc2c8d52643abb7cfda1030a8ee9f9f28339649c4f7ab5e",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/scripts/build_paper_artifacts.scoring.yaml": "42886efe23a5611a11819bb404aae16c5b3ee0db99117dc16e43aaff9d52c387"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/obstruction-preamble.tex`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/scripts/obstruction-preamble.tex`
- sha256: `0aa7eccee7c625b6ac82dcb2798f0275f6309d758a8a80faf4976268ea03c810`
- words: 81

```tex
% House preamble for higher_cell_cochain_projection_and_retraction_dynamics
%
% Typesetting is not evidence for any claim.
%
% Reviewed 2026-10-02.
%
% xelatex, not pdflatex: the manuscript uses unicode characters that pdflatex
% cannot set without per-character declarations.

\usepackage{fontspec}
\usepackage{unicode-math}
\setmainfont{lmroman10-regular.otf}[BoldFont=lmroman10-bold.otf,ItalicFont=lmroman10-italic.otf,BoldItalicFont=lmroman10-bolditalic.otf]
\setmonofont{lmmono10-regular.otf}[Scale=0.85]
\setmathfont{latinmodern-math.otf}
% Use the available backslash glyph for set difference on older TeX bundles.
\AtBeginDocument{\renewcommand{\setminus}{\mathbin{\backslash}}}

\usepackage{amsmath,amssymb,amsthm}
\usepackage[margin=1in]{geometry}
\usepackage{longtable,booktabs,array}
\usepackage{microtype}
\usepackage{enumitem}
\setlist{nosep,leftmargin=1.4em}

\usepackage[dvipsnames]{xcolor}
\usepackage[colorlinks=true,linkcolor=RoyalBlue,urlcolor=RoyalBlue,
            citecolor=RoyalBlue,breaklinks=true]{hyperref}
\usepackage{fvextra}
\usepackage{framed}
\fvset{breaklines=true,breakanywhere=true,fontsize=\small}

\AtBeginEnvironment{longtable}{\small}
\setlength{\tabcolsep}{4pt}
\renewcommand{\arraystretch}{1.15}

\providecommand{\tightlist}{%
  \setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}

\definecolor{quoterule}{gray}{0.75}
\renewenvironment{quote}
  {\begin{leftbar}\small}
  {\end{leftbar}}

\usepackage[htt]{hyphenat}
\usepackage{xurl}
\emergencystretch=3em
\sloppy

\usepackage{seqsplit}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.contract.score.yaml`
- sha256: `cfb5bb4be56983acbaf1db66c5e6f044e4bac36b2b6f7df415590b5e143bfe7a`
- words: 560

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py",
      "language": "Python",
      "sha256": "1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "#!/usr/bin/env python3",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "330a643faab74319bd2ec04dd067b2ee2ee3622a2b9efae5cb8dfc18d9654053",
  "current_scoring": "817aea4f6e0679ba5775215a514b0549109d4e7357ccacf69da423f71e91173f",
  "contract_history": [
    {
      "sha256": "330a643faab74319bd2ec04dd067b2ee2ee3622a2b9efae5cb8dfc18d9654053",
      "bytes": 966,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py",
          "language": "Python",
          "sha256": "1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "#!/usr/bin/env python3",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"#!/usr/bin/env python3\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "817aea4f6e0679ba5775215a514b0549109d4e7357ccacf69da423f71e91173f",
      "bytes": 1177,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py",
          "language": "Python",
          "sha256": "1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498"
        },
        "profile": "Non-Numeric",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:14:55.994881+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"1a5e68814910ac5d58d700c40dc5d07adeebaea2fba04af4189d7b9c7c57b498\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.994881+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.contract.yaml": "330a643faab74319bd2ec04dd067b2ee2ee3622a2b9efae5cb8dfc18d9654053",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/rebuild_release.scoring.yaml": "817aea4f6e0679ba5775215a514b0549109d4e7357ccacf69da423f71e91173f"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.contract.score.yaml`
- sha256: `19b206c5daffb8e3f0abe44056d595684c2d85ebbbad167382575f78e415655b`
- words: 560

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py",
      "language": "Python",
      "sha256": "a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "#!/usr/bin/env python3",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "426ac37bccd8fc1499f0d6229263265bbbb6da4ea0c7289f1a1921c9d72fd24f",
  "current_scoring": "6a43a7bfb7800e0bf15da97c223099de741a6d5767ab2382ef129529e7418848",
  "contract_history": [
    {
      "sha256": "426ac37bccd8fc1499f0d6229263265bbbb6da4ea0c7289f1a1921c9d72fd24f",
      "bytes": 975,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py",
          "language": "Python",
          "sha256": "a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "#!/usr/bin/env python3",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"#!/usr/bin/env python3\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "6a43a7bfb7800e0bf15da97c223099de741a6d5767ab2382ef129529e7418848",
      "bytes": 1186,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py",
          "language": "Python",
          "sha256": "a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e"
        },
        "profile": "Non-Numeric",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:14:55.999165+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"a56e9b9e237a9a503fec641d79d0b82d37647c55af1210a5ac729328c21e200e\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:55.999165+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.contract.yaml": "426ac37bccd8fc1499f0d6229263265bbbb6da4ea0c7289f1a1921c9d72fd24f",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_lean_axiom_census.scoring.yaml": "6a43a7bfb7800e0bf15da97c223099de741a6d5767ab2382ef129529e7418848"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```

## `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.contract.score.yaml`

- original: `atlas/archive/080_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.contract.score.yaml`
- sha256: `b7ba9d86cfa870d5bb560efe4b73a722512f942239387cce34af71d6f7c68dcc`
- words: 1020

```yaml
{
  "schema_version": "tfqm.contract-score.v1",
  "AuthorityEffect": "None",
  "artifact": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
  "contract": {
    "AuthorityEffect": "None",
    "artifact": {
      "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
      "language": "Python",
      "sha256": "49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597"
    },
    "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
    "purpose": "\"\"\"Replay against an explicitly prepared, pinned Mathlib cache, without downloads.",
    "invariants": [
      "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
      "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
    ],
    "verification": [
      "docs/review_2026_11_05.md",
      "code/tests/"
    ],
    "limits": [
      "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
      "Tests and formal consequences establish only their explicitly scoped contracts."
    ]
  },
  "current_contract": "c1c1a648921ed5aaa12356f99070f6f24eedcd4070f6d7c66658b3f8079c0d95",
  "current_scoring": "64bfe8758bc6bd9d217bc18d744c3a4ee7a36ce4bd8e919bf21e2f039900d8d1",
  "contract_history": [
    {
      "sha256": "75bf39e513363f47ebf825520581ab9f6b9db71d10bb0a73025bcecf0673cff6",
      "bytes": 1038,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
          "language": "Python",
          "sha256": "177d0e31c509e65aa896dbd8b81b9cb961a3a07a79e94c0670ad3a97ffde365d"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Replay against an explicitly prepared, pinned Mathlib cache, without downloads.",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"177d0e31c509e65aa896dbd8b81b9cb961a3a07a79e94c0670ad3a97ffde365d\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Replay against an explicitly prepared, pinned Mathlib cache, without downloads.\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.contract.yaml"
      ]
    },
    {
      "sha256": "c1c1a648921ed5aaa12356f99070f6f24eedcd4070f6d7c66658b3f8079c0d95",
      "bytes": 1038,
      "record": {
        "AuthorityEffect": "None",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
          "language": "Python",
          "sha256": "49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597"
        },
        "scope": "Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.",
        "purpose": "\"\"\"Replay against an explicitly prepared, pinned Mathlib cache, without downloads.",
        "invariants": [
          "Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.",
          "Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim."
        ],
        "verification": [
          "docs/review_2026_11_05.md",
          "code/tests/"
        ],
        "limits": [
          "This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.",
          "Tests and formal consequences establish only their explicitly scoped contracts."
        ]
      },
      "raw_utf8": "{\n  \"AuthorityEffect\": \"None\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597\"\n  },\n  \"scope\": \"Imported atlas artifact; changed behavior reviewed, no governed L4 certification or system score inferred.\",\n  \"purpose\": \"\\\"\\\"\\\"Replay against an explicitly prepared, pinned Mathlib cache, without downloads.\",\n  \"invariants\": [\n    \"Preserve the conditional mathematical and evidence scope in docs/review_2026_11_05.md.\",\n    \"Fail validation on an input or evidence mismatch; successful byte checks do not certify the full physical claim.\"\n  ],\n  \"verification\": [\n    \"docs/review_2026_11_05.md\",\n    \"code/tests/\"\n  ],\n  \"limits\": [\n    \"This review has no code-mutation campaign; that known verification-evidence deficit caps G4 at D.\",\n    \"Tests and formal consequences establish only their explicitly scoped contracts.\"\n  ]\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.contract.yaml"
      ]
    }
  ],
  "scoring_history": [
    {
      "sha256": "4f9d75e6958a3cbb0e48252968b6e03009d8682a67de487bcc2517424372469d",
      "bytes": 1186,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
          "language": "Python",
          "sha256": "177d0e31c509e65aa896dbd8b81b9cb961a3a07a79e94c0670ad3a97ffde365d"
        },
        "profile": "Non-Numeric",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:14:56.002955+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"177d0e31c509e65aa896dbd8b81b9cb961a3a07a79e94c0670ad3a97ffde365d\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:14:56.002955+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.scoring.yaml"
      ]
    },
    {
      "sha256": "64bfe8758bc6bd9d217bc18d744c3a4ee7a36ce4bd8e919bf21e2f039900d8d1",
      "bytes": 1186,
      "record": {
        "schema_version": "2.0.0",
        "artifact": {
          "path": "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py",
          "language": "Python",
          "sha256": "49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597"
        },
        "profile": "Non-Numeric",
        "level": "L3",
        "gates": {
          "G1": "C",
          "G2": "C",
          "G3": "C",
          "G4": "D",
          "G5": "C"
        },
        "composite_grade": "D",
        "score_token": "L3D",
        "evaluation_timestamp": "2026-11-05T23:29:33.755114+00:00",
        "is_complete": true,
        "authority_effect": "None",
        "gate_notes": {
          "G1": "Source identity and claim boundaries recorded in the package review and ledgers.",
          "G2": "Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.",
          "G3": "Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.",
          "G4": "Regression and replay checks exist; code-mutation evidence absent by inspection.",
          "G5": "Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements."
        }
      },
      "raw_utf8": "{\n  \"schema_version\": \"2.0.0\",\n  \"artifact\": {\n    \"path\": \"atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.py\",\n    \"language\": \"Python\",\n    \"sha256\": \"49e7af59aae14a146124ad92cc3738885b29f797c1ffc7adebc45743720b7597\"\n  },\n  \"profile\": \"Non-Numeric\",\n  \"level\": \"L3\",\n  \"gates\": {\n    \"G1\": \"C\",\n    \"G2\": \"C\",\n    \"G3\": \"C\",\n    \"G4\": \"D\",\n    \"G5\": \"C\"\n  },\n  \"composite_grade\": \"D\",\n  \"score_token\": \"L3D\",\n  \"evaluation_timestamp\": \"2026-11-05T23:29:33.755114+00:00\",\n  \"is_complete\": true,\n  \"authority_effect\": \"None\",\n  \"gate_notes\": {\n    \"G1\": \"Source identity and claim boundaries recorded in the package review and ledgers.\",\n    \"G2\": \"Conditional premises, exact scalar arithmetic and release metadata reviewed; package regression/replay gates apply.\",\n    \"G3\": \"Explicit validation failures and managed temporary resources; no resource-bounded hostile-input guarantee.\",\n    \"G4\": \"Regression and replay checks exist; code-mutation evidence absent by inspection.\",\n    \"G5\": \"Small scoped additions with source-adjacent contracts; standalone packages intentionally retain duplicate supplements.\"\n  }\n}\n",
      "original_paths": [
        "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.scoring.yaml"
      ]
    }
  ],
  "legacy_paths": {
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.contract.yaml": "c1c1a648921ed5aaa12356f99070f6f24eedcd4070f6d7c66658b3f8079c0d95",
    "atlas/projection_obstruction/higher_cell_cochain_projection_and_retraction_dynamics/tools/replay_projection_bounds.scoring.yaml": "64bfe8758bc6bd9d217bc18d744c3a4ee7a36ce4bd8e919bf21e2f039900d8d1"
  },
  "history_order": "Import/append order; no missing assessment dates are invented.",
  "assurance": "Scoped atlas review; no capability promotion beyond the recorded artifact score."
}

```
