# Component & Architecture Descriptions: Paper 006

**Paper ID:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Former Title / ID:** `Paper 000` / `000_primitive_axiomatics`  
**Series:** `001_finite_obstruction_calculus`  
**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)  

---

## Primary Metadata Block

### Title

Primitive Axiomatics of Finite Obstruction Calculus: Evaluation Preorders, Quotient Residuals, Closure Charge, and Observer-Selected Geometry

### Abstract

For a finite directed evaluation carrier with a chosen 2-truncated cochain complex and a scalar observer gauge, every observed edge inconsistency carries a quotient residual class, a closure charge, and a bounded obstruction signature (Φ₁, Γ₂, R_{cl}). This paper states the primitive axiomatics for finite obstruction calculus and separates proved structure from observer-dependent assumptions. Local comparison is modeled by an evaluation relation whose reflexive-transitive closure is an Evaluation Preorder. Pairwise inconsistency over a chosen simplicial carrier gives a finite cochain complex, quotient residual space, and descended closure map. The core diagnostic is the obstruction signature (Φ₁, Γ₂, R_{cl}): Φ₁ measures quotient residual mass, Γ₂ measures d₁ closure charge, and R_{cl} records their ratio. Metric magnitude is not universal; it is selected by the observer's scalar gauges, aggregation law, and compatible transformation monoid. Sections §1.0–§1.10 establish the finite scalar core; Sections §2.0–§2.4 develop explicit finite extensions including arbitrary-degree simplicial cohomology, discrete mathematical physics and combinatorial conservation laws, and finite quantum trace-norm calculus with observer passivity.

---

## Secondary Context Block

### Why a Researcher Should Care

Finite evaluation systems often produce local comparisons that cannot be globally reconciled — constraint solvers, distributed logs, model-evaluation traces, sensor networks, proof-search attempts, and multi-agent review pipelines all have this shape. This paper gives a finite diagnostic for that failure: the quotient Q¹ = C¹ / im(d₀) separates inconsistency removable by local reference changes from irreducible residual obstruction, while κ¹([h]) = d₁ h separates closed residual obstruction from active closure failure. The payoff is a replayable three-way classification of any observed inconsistency — removable gauge, closed obstruction, or non-closed rupture.

---

## 1. System Architecture

Paper 006 integrates an exact discrete rational solver in Python with 9 sorry-free Lean 4 formalization modules:

```text
+-------------------------------------------------------------------------+
|                              LEAN 4 LAYER                               |
|   Package: primitive_axiomatics (lean4/)                                |
|   - Core.lean: root aggregation module                                  |
|   - TriangleReplay.lean: worked example replay                          |
|   - KappaWellDefined.lean: kappa^1 well-defined on Q^1                  |
|   - ExactSequence.lean: short exact sequence on Q^1                     |
|   - ClosureRatioBound.lean: R_cl <= ||d1||_{1->1}                       |
|   - ObserverPassivity.lean: observer non-creation                       |
|   - ObserverFamilyPoset.lean: observer poset                            |
|   - GrammarBound.lean: finite observer resolution bound                 |
|   - ConstructorIncrement.lean: minimal increment initiality boundary   |
+------------------------------------+------------------------------------+
                                     |
                                     v
+-------------------------------------------------------------------------+
|                    EXACT RATIONAL PYTHON REPLAY ENGINE                  |
|   code/l000_replay.py (Pure standard library fractions.Fraction)       |
|   - Exact finite cochain complexes (C0, C1, C2)                         |
|   - Coboundaries d0, d1 with verified nilpotence d1 @ d0 = 0            |
|   - Primal gauge optimization (Phi_1 = 2)                               |
|   - Exact dual witness verification (d0^* psi = 0, Phi_1 = 2)           |
|   - Zero duality gap certificate (Primal == Dual)                       |
|   - Closure charge Gamma_2 = 2 and closure ratio R_cl = 1               |
+-------------------+--------------------------------+--------------------+
                    |                                |
                    v                                v
+------------------------------------+ +----------------------------------+
|          TEST SUITE (100% PASS)    | |        REVIEWER NOTEBOOK         |
|   code/test_l000_replay.py         | |   jupyter_notebooks/             |
|   - 81 unit test cases             | |   001_reviewer_primitive_*.ipynb |
|   - 99% branch coverage            | |   Interactive inspection sandbox |
|   - Nilpotency, optimality,        | |   Headless launch scripts        |
|     dual witness, gap, invariance  | |                                  |
+------------------------------------+ +----------------------------------+
```

---

## 2. Key Closed Forms & Formulations

1. **Quotient Residual Magnitude & Dual Certificate:**
   Φ₁([δ]) = inf { ‖δ - d₀ f‖₁ : f ∈ C⁰ } = max { ⟨ψ, δ⟩ : ‖ψ‖_∞ ≤ 1, d₀* ψ = 0, ψ ∈ C¹ }
2. **Closure Charge:**
   Γ₂(δ) = ‖d₁ δ‖₁
3. **Descended Closure Map:**
   κ¹([h]) = d₁ h ∈ im(d₁), well-defined on Q¹ = C¹ / im(d₀)
4. **Closure Ratio Bound:**
   0 ≤ R_{cl}([h]) = Γ₂(h) / Φ₁([h]) ≤ ‖d₁‖_{1→1}
5. **Exact Sequence:**
   0 → H¹(P) → Q¹(P) →(κ¹) im(d₁) → 0
6. **Observer Passivity (No-Creation):**
   Φ_O(O(q)) ≤ Φ(q)
7. **Observer Grammar Resolution Bound:**
   |Q¹_G| ≤ |im(r)| ≤ |G| ≤ ∑_{ℓ ≤ L} |Σ|^ℓ

---

## 3. Negative Scopes & Non-Claims

- No derivation of quantum mechanics, Hilbert spaces, or the Born rule from Φ₁.
- No Lorentz invariance, spacetime relativity, or physical gauge coupling constants.
- No universal claim that metric geometry is fundamentally ℓ¹; ℓ¹ is strictly conditional on observer symmetry and replica-extensivity axioms.
- No autonomous promotion, moral authority, or legal certificate conferred by (Φ₁, Γ₂, R_{cl}) alone.
- See `docs/nonclaims.md` for complete scope fences.

---

## 4. Cold Reproduction & Verification

- **Python Tests:** `python -m unittest discover -s code -p "test_*.py"` (81 passed; statement coverage >= 99%).
- **Lean 4 Build:** `cd lean4 && lake build` (all 9 modules sorry-free; standard kernel axioms only).
- **Notebook Launcher:** `public_export/run_notebook.bat` or `public_export/run_notebook.sh`.
- **Publication PDF:** Source-buildable and content-equivalent via `python scripts/build_paper_artifacts.py`. The submitted `primitive_axiomatics.pdf` (SHA-256 bound in `SHA256SUMS`) is the authoritative publication rendering.

---

## 5. DOI & Citation Chain

- **Repository:** `dbccpage/CODA`
- **Path:** `coda_atlas/F004_papers/001_finite_obstruction_calculus/006_primitive_axiomatics`
- **Anchor Revision:** `3100c4e` (`sealed-derivation-v1`, cut 2026-08-17)
