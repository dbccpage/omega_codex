# Quick Start Guide: Primitive Axiomatics of Finite Obstruction Calculus

**Paper Key:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Series:** `001_finite_obstruction_calculus`  
**Version:** `v2.10.0` (Republication, September 2026)  
**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)  

This guide provides cold reproduction instructions for Paper 006: environment setup, exact rational obstruction replay in Python, test suite execution, Lean 4 kernel verification, and the interactive reviewer notebook.

---

## 1. Prerequisites & Environment Setup

- **Python 3.10+** (Core replay and 1-cochain tests use exact rational `fractions.Fraction`; quantum trace distances, density matrix spectra, and RP² triangulation matrix ranks require `numpy>=1.24.0`).
- **Lean 4** (`leanprover/lean4:v4.34.0-rc1` or compatible `v4.x` with Lake).
- **Git**

Clone the repository and enter the directory for Paper 006:

```bash
git clone https://github.com/dbccpage/CODA.git
cd CODA/coda_atlas/F004_papers/001_finite_obstruction_calculus/006_primitive_axiomatics

# Install package with development and verification extras (pytest, jupyter, pypdf, etc.)
python -m pip install ".[dev]"
```

---

## 2. Running Verification & Python Test Suite

The exact arithmetic engine implements the 2-truncated cochain complex over rational numbers $\mathbb{Q}$ and computes exact primal and dual certificates.

Run the comprehensive deposit verification suite (including manifest, notebook execution, 81 tests, and Lean 4 axiom audit):

```bash
python verify_deposit.py --lean
```

Alternatively, run the unit test suite directly:

```bash
python -m unittest discover -s code -p "test_*.py" -v
```

Expected output:

```text
Ran 81 tests in 0.95s

OK
```

Execute the standalone exact replay:

```bash
python code/l000_replay.py
```

Expected output:

```text
=== L000 Exact Rational Triangle Replay ===
Carrier: 3 vertices, 3 directed edges, 1 2-simplex face
Injected defect: delta = [1, 1, 0]
Nilpotence: d1 @ d0 = 0 (True)
Primal quotient norm: Phi_1([delta]) = 2 (optimal gauge f = [0, 1, 0])
Dual witness bound:   Phi_1([delta]) = 2 (witness psi = [1, 1, -1])
Exact Duality Gap:    0 (exact rational certificate)
Closure charge:       Gamma_2(delta) = 2
Closure ratio:        R_cl = 1
Operator norm ||d1||: 1
Bound saturation:     R_cl <= ||d1||_{1->1} (True, 1 <= 1)
All invariants verified exactly over Q.
```

---

## 3. Verifying the Lean 4 Formalization

The formalization resides in `lean4/` as a self-contained package with 9 sorry-free modules (`Core.lean` root plus 8 substantive theorem modules):

```bash
cd lean4
lake build
```

The modules correspond to the core structural theorems:

1. `Core.lean`: Root package module.
2. `TriangleReplay.lean`: §1.6 worked example ($d_1 d_0 = 0$, $\Phi_1 = 2$, $\Gamma_2 = 2$, $R_{cl} = 1$).
3. `KappaWellDefined.lean`: E4, descended closure map $\kappa^1([h]) = d_1 h$ well-defined on $Q^1$.
4. `ExactSequence.lean`: E5, abstract kernel/range exact construction for closure map.
5. `ClosureRatioBound.lean`: E7, closure ratio bound model $R_{cl}([h]) \le \|d_1\|_{1\to 1}$.
6. `ObserverPassivity.lean`: I2 / Lemma O1, observer passivity $\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q)$ under contraction premise.
7. `ObserverFamilyPoset.lean`: I5 / Theorem O4, observer kernel preorder and equivalence relation.
8. `GrammarBound.lean`: I7 / Proposition O6, grammar-cardinality resolution and pigeonhole bounds.
9. `ConstructorIncrement.lean`: K2 / Lemma S6, confluent constructor increment factorization and unconstrained initiality countermodel.

Axiom verification: All declarations rely solely on standard Lean kernel axioms (`propext`, `Quot.sound`, `Classical.choice`). Zero unproved `sorry` axioms exist.

---

## 4. Interactive Reviewer Notebook

An interactive Jupyter notebook is supplied in `jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb`:

To launch on Windows:

```cmd
public_export\run_notebook.bat
```

To launch on Linux/macOS:

```bash
bash public_export/run_notebook.sh
```

To execute headlessly from the deposit root:

```bash
jupyter nbconvert --to notebook --execute jupyter_notebooks/001_reviewer_primitive_axiomatics.ipynb
```

---

## 5. Scope and Authority

This package formalizes foundational degree-1 finite obstruction diagnostic vocabulary $(\Phi_1, \Gamma_2, R_{cl})$. It does not confer authority, does not prove physical cosmology or quantum mechanics, and does not evaluate corporate governance or legal claims. See `docs/nonclaims.md` for the explicit negative boundary fence.
