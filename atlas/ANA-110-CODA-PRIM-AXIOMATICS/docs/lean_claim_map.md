# Lean Claim Map: Primitive Axiomatics of Finite Obstruction Calculus

**Paper Key:** `001_finite_obstruction_calculus/006_primitive_axiomatics`  
**Former ID:** `Paper 000` / `000_primitive_axiomatics`  
**Anchor Tag:** `sealed-derivation-v1` (`3100c4e`, cut 2026-08-17)  

This document maps all substantive claims of Paper 006 to their formal Lean 4 declarations in `lean4/`, categorizing each by claim status:
`MECHANIZED` (sorry-free Lean proof term), `LEAN_TOY` (toy or restricted mechanization), `PROSE` (rigorous mathematical prose proof), or `N/A` (definition / scope fence).

---

## 1. Formalization Inventory

All 8 substantive Lean 4 modules are located in the package-local `lean4/` directory, compile under Lake with zero errors, and rely solely on standard Lean 4 foundational axioms (`propext`, `Quot.sound`, `Classical.choice`):

| Claim ID | Paper Claim | Formal Status | Lean 4 File | Formal Declaration(s) | Foundational Axioms | Python Replay |
| :--- | :--- | :---: | :--- | :--- | :--- | :--- |
| **H3 / S7** | Worked Example: Filled triangle with $\delta=(1,1,0)$, $\Phi_1=2$, $\Gamma_2=2$, $R_{cl}=1$, saturating $\|d_1\|_{1\to 1}=1$ | `MECHANIZED` | `lean4/TriangleReplay.lean` | `triangle_d1_d0_eq_zero`, `triangle_defect_lower_bound`, `triangle_dual_witness_divergence_free`, `triangle_replay_certificate` | `propext`, `Quot.sound` | `code/test_l000_replay.py` |
| **E4** | Descended closure map $\kappa^1([h])=d_1 h$ is well-defined on $Q^1 = C^1/\operatorname{im}(d_0)$ | `MECHANIZED` | `lean4/KappaWellDefined.lean` | `kappa_well_defined` | (None) | `code/test_l000_replay.py` |
| **E5** | Short exact sequence $0 \to H^1(P) \to Q^1(P) \xrightarrow{\kappa^1} \operatorname{im}(d_1) \to 0$ | `CONDITIONAL LEMMA` | `lean4/ExactSequence.lean` | `kernel_range_exact_by_construction` | (None) | `code/test_l000_replay.py` |
| **E7** | Closure Ratio Bound: $0 \le R_{cl}([h]) \le \|d_1\|_{1\to 1}$ | `ILLUSTRATIVE MODEL` | `lean4/ClosureRatioBound.lean` | `closure_ratio_bound` | `propext` | `code/test_l000_replay.py` |
| **I2 / O1** | Observer Passivity: $\Phi_{\mathcal O}(\mathcal O(q)) \le \Phi(q)$ under contraction hypothesis | `CONDITIONAL LEMMA` | `lean4/ObserverPassivity.lean` | `observer_passivity` | (None) | `code/test_l000_replay.py` |
| **I5 / O4 / S4** | Observer Poset: Declared finite observer family $\mathfrak O$ modulo equal kernels forms preorder | `CONDITIONAL LEMMA` | `lean4/ObserverFamilyPoset.lean` | `observer_kernel_preorder`, `observer_same_kernel_equivalence` | (None) | `code/test_l000_replay.py` |
| **I7 / O6** | Grammar Cardinality: Bounded-length reports yield finite observer resolution bound | `MECHANIZED` | `lean4/GrammarBound.lean` | `grammar_bound`, `grammar_cardinality_bound`, `pigeonhole_resolution_limit` | `propext`, `Classical.choice`, `Quot.sound` | `code/test_l000_replay.py` |
| **K2 / S6** | Minimal Constructor Increment Initiality on Confluent Subcategory & Countermodel to Unconstrained Initiality | `CONDITIONAL LEMMA` | `lean4/ConstructorIncrement.lean` | `confluent_increment_initiality`, `confluent_system_hom_factorization`, `unconstrained_initiality_fails` | `Classical.choice`, `Quot.sound` | `code/search_s6_countermodel.py` |

---

## 2. Prose & Standard Claims

| Claim ID | Paper Claim | Formal Status | Scope & Hypotheses | Proof Location in Monograph |
| :--- | :--- | :---: | :--- | :--- |
| **B2** | Scalar specialization: stalks $\mathbb R$, $D(x,y)=y-x$ | `PROSE` | Scalar stalks, identity comparison maps | §1.0 Proposition |
| **C2 / S2** | Positive Residual Lemma: non-exact loop forces $\Phi_1 > 0$ | `PROSE` | Faithful separated quotient; non-exact cochain | §1.1 Lemma |
| **E6** | Theorem E: $\Phi\Gamma$ obstruction signature 6 bounds | `PROSE` | Finite/separated quotient, faithful norm, bounded $d_1$ | §1.3 Theorem E |
| **E10** | Theorem: $R_{cl}$ Guarded Descent | `PROSE` | Monotone descent sequence; limit clause infinite only | §1.3 Theorem |
| **F1** | Aczél-type representation for edge-aggregators | `STANDARD` | Aczél (1966) functional equations | §1.4 Theorem |
| **F3** | Theorem 003-A: Conditional $\ell^1$ aggregation | `PROSE` | Decomposability, permutation invariance, positive homogeneity | §1.4 Theorem 003-A |
| **F5 / S5** | Theorem F: Disjoint additivity characterization | `PROSE` | Forward proved; converse conditional on component independence | §1.4 Theorem F |
| **H1** | Theorem: Dual Observability & Cohomological Duality | `STANDARD` | Fenchel strong duality on finite-dimensional cochain complex | §1.6 Theorem |
| **I3 / O2** | Lemma O2: Witness erasure bounds | `PROSE` | Linearity of observer quotient map $\mathcal O$ | §1.7 Lemma O2 |
| **I4 / O3** | Proposition O3: Observer reconciliation / pullback | `PROSE` | Shared positive preimage in fiber product | §1.7 Proposition O3 |
| **I6 / O5** | Lemma O5: No finer repair-compatible quotient observer | `PROSE` | Scoped to quotient observers of core $Q^1$ | §1.7 Lemma O5 |
| **J2** | Theorem: Witness-Rank Invariance | `PROSE` | Functoriality into $Q^1$; linear coordinate isomorphism | §1.8 Theorem |
| **J4 / S3** | Proposition: Homotopy Path Defect Classification | `PROSE` | Definitional split into $H^1 \setminus \{0\}$ vs open | §1.8.1 Proposition |
| **K4a-c** | Stopping, Termination, Terminal-Routing Exhaustiveness | `PROSE` | Bounded budgets; finite posets; closed enum `GtlaTerminal` | §1.9.1 Theorems |
| **K6** | Lemma: Lift Contract Soundness | `PROSE` | Valid lift contract partition into {Resolved, Refined, Refused} | §1.10 Lemma |

---

## 3. Epistemic Verification Standards

1. Scope distinctions are maintained between fully `MECHANIZED` finite theorems (worked triangle cochains, descended quotient well-definedness, pigeonhole bounds) and `CONDITIONAL LEMMA` or `ILLUSTRATIVE MODEL` formalizations (abstract kernel/range exactness, contraction premise passivity, observer preorders, and confluent constructor subcategories).
2. No claim is promoted to `MECHANIZED` or `CONDITIONAL LEMMA` without Lake compilation and kernel axiom verification.
3. Every Lean declaration relies solely on standard Lean 4 core axioms (`propext`, `Quot.sound`, `Classical.choice`), with zero custom axioms and zero `sorry` placeholders.
4. In accordance with the project Claim Hygiene Rule, formal Lean evidence establishes truth within the specified formal model only; it does not constitute empirical verification or universal physical law.
