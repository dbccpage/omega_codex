# Primitive Axiomatics of Finite Obstruction Calculus

[![Python Tests](https://img.shields.io/badge/pytest-81%20passed%20%7C%2099%25%20cov-brightgreen.svg)]()
[![Lean 4](https://img.shields.io/badge/Lean%204-9%20modules%20%7C%200%20sorry-blue.svg)]()
[![Anchor](https://img.shields.io/badge/Anchor-sealed--derivation--v1%20%283100c4e%29-purple.svg)]()

**Paper Key:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Former Title / ID:** `Paper 000` / `000_primitive_axiomatics`  
**Series:** `001_finite_obstruction_calculus`  
**Author:** Jeremy H. Carroll  
**Date:** 2026-09-21 (Republication v2.10.0)  
**Historical Anchor:** tag `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)  

---

## 1. Overview

For any finite directed evaluation carrier with a chosen 2-truncated cochain complex and a scalar observer gauge, pairwise inconsistencies cannot in general be globally reconciled. This monograph establishes the **primitive axiomatics of finite obstruction calculus**:

- Local comparison is modeled by an evaluation relation whose reflexive-transitive closure defines an **Evaluation Preorder** $P = (V, E)$.
- Simplicial nerve construction and 2-truncation generate the cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ satisfying nilpotence $d_1 \circ d_0 = 0$.
- Inconsistency decomposes into three invariant tiers via the short exact sequence:
  $$0 \longrightarrow H^1(P) \longrightarrow Q^1(P) \xrightarrow{\; \kappa^1 \;} \operatorname{im}(d_1) \longrightarrow 0$$
  where $Q^1 = C^1 / \operatorname{im}(d_0)$ isolates quotient residuals from local reference gauge changes, and descended closure $\kappa^1([h]) = d_1 h$ isolates closed obstruction from active boundary rupture.
- The diagnostic is summarized by the **Obstruction Signature** $(\Phi_1, \Gamma_2, R_{cl})$:
  - **$\Phi_1$ (Quotient Residual Mass):** $\inf_{f \in C^0} \|\delta - d_0 f\|_1 = \max_{\psi \in C^1} \{\langle \psi, \delta \rangle : \|\psi\|_\infty \le 1, d_0^* \psi = 0\}$
  - **$\Gamma_2$ (Closure Charge):** $\|d_1 \delta\|_1$
  - **$R_{cl}$ (Closure Ratio):** $\Gamma_2 / \Phi_1 \le \|d_1\|_{1 \to 1}$

---

## 2. Formalization in Lean 4 (`lean4/`)

The core theorems are formalized in Lean 4 without unproved axioms (`sorry` count = 0), verified against standard kernel axioms (`propext`, `Quot.sound`, `Classical.choice`):

| Module | Theorem / Content | Status |
| :--- | :--- | :---: |
| `TriangleReplay.lean` | §1.6 worked example ($d_1 d_0 = 0$, $\Phi_1 = 2$, $\Gamma_2 = 2$, $R_{cl} = 1$, sat bound) | `MECHANIZED` |
| `KappaWellDefined.lean` | E4: Descended closure map $\kappa^1$ well-defined on $Q^1$ | `MECHANIZED` |
| `ExactSequence.lean` | E5: Abstract kernel/range exact construction for closure map | `CONDITIONAL LEMMA` |
| `ClosureRatioBound.lean` | E7: Ratio bound division model $R_{cl}([h]) \le \|d_1\|_{1\to 1}$ | `ILLUSTRATIVE MODEL` |
| `ObserverPassivity.lean` | I2 / O1: Observer passivity under contraction premise | `CONDITIONAL LEMMA` |
| `ObserverFamilyPoset.lean` | I5 / O4: Observer kernel preorder and equivalence relation | `CONDITIONAL LEMMA` |
| `GrammarBound.lean` | I7 / O6: Grammar cardinality / resolution pigeonhole bound | `MECHANIZED` |
| `ConstructorIncrement.lean` | S6 / PL-000-1: Confluent increment factorization & unconstrained initiality countermodel | `CONDITIONAL LEMMA` |

To build the Lean 4 library:

```bash
cd lean4
lake build
```

---

## 3. Exact Rational Python Replay & Extensions (`code/`)

The Python engine in `code/l000_replay.py` implements exact rational arithmetic ($\mathbb{Q}$ via `fractions.Fraction`) for 1-cochains, simplicial boundaries, simplex LP optimization, and dual witness certificates:

```bash
# Cold environment install with verification extras
python -m pip install ".[dev]"

# Run unit tests (81 tests)
python -m unittest discover -s code -p "test_*.py" -v

# Run exact rational replay
python code/l000_replay.py

# Run complete deposit verification gate (including Lean 4 axiom audit)
python verify_deposit.py --lean
```

Results certified over $\mathbb{Q}$:

- Coboundary nilpotence: $d_1 d_0 = 0$
- Primal quotient norm: $\Phi_1([1, 1, 0]) = 2$ at optimal gauge $f = (0, 1, 0)$
- Exact dual witness: $\psi = (1, 1, -1)$ with $d_0^* \psi = 0$ and $\|\psi\|_\infty = 1$ yielding $\langle \psi, \delta \rangle = 2$
- Exact duality gap: $0$
- Closure charge: $\Gamma_2 = 2$
- Closure ratio: $R_{cl} = 1 \le \|d_1\|_{1\to 1} = 1$ (saturating)

*Exact Rational vs Numerical Boundaries:* Core cochains, Simplex LP solvers, discrete gauge physics operators, and RP² rational homology ranks use pure exact rational `fractions.Fraction` arithmetic. RP² mod-2 cellular homology ranks use exact GF(2) row reduction. Higher-dimensional quantum trace distance ($d > 2$) and channel passivity checks utilize NumPy eigensolvers with explicitly declared comparison tolerances (`tol=1e-12`).

*Publication PDF:* The PDF is source-buildable and content-equivalent via `scripts/build_paper_artifacts.py` using Pandoc and XeLaTeX. The reformatted display equations eliminate margin clipping. The submitted `primitive_axiomatics.pdf` (SHA-256 bound in `SHA256SUMS`) is the authoritative publication rendering.

---

## 4. Cold Documentation & Reviewer Sandbox

- **Quick Start Guide:** [docs/quick_start.md](docs/quick_start.md)
- **Component Descriptions:** [docs/descriptions.md](docs/descriptions.md)
- **Lean Claim Map:** [docs/lean_claim_map.md](docs/lean_claim_map.md)
- **Negative Scope & Non-Claims:** [docs/nonclaims.md](docs/nonclaims.md)
- **Claim-to-Code IR:** [docs/claim_code_map.yaml](docs/claim_code_map.yaml)
- **Reviewer Notebook:** [jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb](jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb)
- **Easy Launcher:** `public_export/run_notebook.bat` (Windows) / `public_export/run_notebook.sh` (Unix)

---

## 5. Epistemic Hygiene & Authority Fence

This monograph formalizes mathematical definitions, exact sequence relations, and dual certificates over finite discrete structures. It does not prove physical field theories, quantum state reduction, or autonomous operational authority. In accordance with repository claim hygiene, all claims are typed and scoped in [primitive_axiomatics_claim_ledger.md](primitive_axiomatics_claim_ledger.md).
