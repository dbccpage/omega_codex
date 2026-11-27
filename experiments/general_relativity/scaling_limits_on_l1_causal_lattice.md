# Scaling Limits of an ℓ¹ Causal Lattice

## Finite Propagation, Regge Bookkeeping, and Lossy Coarse-Graining

**Author:** Jeremy H. Carroll  
**Date:** 2026-08-02  
**Version:** v3.1-reconstructed (from v2.1-public-cleanup PDF; estate-aligned draft)  
**Programme:** `010_general_relativity`  
**Status:** RECONSTRUCTED DRAFT — not Zenodo-final; AuthorityEffect `None`  
**Historical PDF:** `Scaling_Limits_L1_Causal_Lattice.pdf` (v2.1-public-cleanup, June 2026)  
**Historical Zenodo:** https://zenodo.org/records/20493827  

---

## Mechanism inventory

| Slot | Binding in this paper |
|---|---|
| **Primitive Differences** | Edge-level defects $\omega\in C^1$ on a finite directed graph (or declared cellular incidence). |
| **Carriers / Structure** | Finite digraph $G=(V,E)$; optional triangular mesh for Regge bookkeeping. |
| **Cochain complex** | $C^0\xrightarrow{d_0}C^1$ (repair potential → exact defect). Higher $d_1$ only if declared. |
| **Coboundary maps** | $d_0$ only for residual $\Phi$; no free continuum $d$. |
| **ZeroRel** | $\Phi([\omega])=0$ iff $\omega$ is exactly repairable under declared $d_0$. |
| **Licensed repairs** | Translations by $d_0\alpha$. |
| **Quotient / Q1** | $Q^1=C^1/\mathrm{im}(d_0)$; $\Phi([\omega])=\inf_\alpha\Vert\omega-d_0\alpha\Vert_1$. |
| **Residuals** | Irreducible residual mass $\Phi$; Regge deficit $\varepsilon_v$ as curvature *diagnostic*. |
| **Witnesses** | Explicit supports, mesh valences, coarse-graining collisions. |
| **Observers / profiles** | Declared local update neighbourhood; declared coarse map $F$. |
| **Anomalons** | Continuum Γ-limit without named graph sequence; Einstein derivation. |
| **CompletionLaw** | N/A (continuum completion is Q-held / conditional). |
| **Terminal / route** | Structural diagnostics only — no physical authority. |
| **AuthorityEffect** | `None` |

---

## Abstract

This paper is a **conservative structural note**. On a finite directed graph (or declared cellular incidence structure), local defects live in a cochain space $C^1$, exact repairs lie in $\mathrm{im}(d_0)$, and irreducible residuals are measured by an $\ell^1$ quotient magnitude

$$
\Phi([\omega])
:=
\inf_{\alpha\in C^0}
\|\omega-d_0\alpha\|_1.
$$

When the update rule is local, disturbances propagate only at finite graph distance per update step. When a triangular mesh is supplied, deviations from flat valence support Regge-style deficit angles. When finite $\ell^1$ data are aggregated into continuum or $\ell^2$-style descriptions, information is generally lost: reconstruction of the discrete defect state requires additional structure.

Constants $\hbar$, $c$, and $G$ appear only as **theory-specific scaling interfaces** for dimensionless diagnostics. This paper does **not** derive quantum mechanics, general relativity, the Standard Model, dark sector physics, black-hole entropy, or any physical constant. It is an obstruction-accounting language for defect, repair, residual, finite propagation, coarse-graining loss, and *conditional* continuum scaling — compatible with, and subordinate to, the later finite obstruction calculus (FOC) programme.

**Difference is primitive; sameness is certified zero-difference.**

---

## Editorial lineage

An earlier draft used the $\ell^1$ defect language too aggressively as a unification programme. Version v2.1 (June 2026 public cleanup) narrowed claims. This v3.1 reconstruction:

1. re-typesets the cleanup PDF into a readable monorepo spine;
2. replaces house-dialect tower tables with plain language;
3. cites FOC / L1-native companions as the general $\Phi$-calculus rather than re-owning them;
4. positions the unique load under **causal propagation**, **Regge bookkeeping**, and **lossy coarse-graining**.

---

## 1. Claim discipline

### Controlled claim

> A finite $\ell^1$ lattice can model local defect, repair, residual quotient, finite propagation, and lossy coarse-graining. Physics-facing interpretations require extra representation data and separate validation.

### Non-claims

1. Quantum mechanics is not derived from $\ell^1$ defect flow.  
2. General relativity is not derived from a causal lattice.  
3. The Standard Model gauge group is not forced.  
4. No fine-structure, fermion-mass, or cosmological-constant predictions.  
5. No dark matter / dark energy / black-hole explanation.  
6. Planck units do not prove a common ontology.  
7. $\ell^1\to\ell^2$ coarse-graining is not a physical quantum–classical map without additional assumptions.  
8. Graph-distance propagation is not Lorentz invariance.  
9. No authority is minted by residual diagnostics.

Those statements may be useful research *prompts*; they are not results here.

---

## 2. Finite $\ell^1$ defect systems

Let $G=(V,E)$ be a finite directed graph (or let a finite poset / cellular complex supply incidence). Let $C^0$ be a space of vertex (repair) variables and $C^1$ a space of edge-level defects. A coboundary

$$
d_0:C^0\to C^1
$$

sends a repair potential to its exact defect contribution. Given observed $\omega\in C^1$, exact repair changes $\omega$ by an element of $\mathrm{im}(d_0)$. The quotient residual is

$$
[\omega]\in Q^1:=C^1/\mathrm{im}(d_0).
$$

With a declared $\ell^1$-type norm on $C^1$, the irreducible residual magnitude is

$$
\Phi([\omega])
:=
\inf_{\alpha\in C^0}
\|\omega-d_0\alpha\|_1.
$$

Thus $\Phi([\omega])=0$ means the observed defect is exactly repairable under the declared repair grammar; $\Phi([\omega])>0$ means some residual survives every declared exact repair.

> **Core (not “everything is physics”):** defect modulo declared repair.

The general theory of this calculus — dual certificates, trichotomy, observer passivity — lives in the finite obstruction calculus companion and the L1-native quotient-norm companion; this paper specializes the causal / mesh / coarse-graining surface.

---

## 3. Local update and finite propagation

Assume an iterative update in which each vertex update depends only on incident edges (and endpoint data), so that after one step the value at $x$ depends only on the closed ball of radius $1$ about $x$.

### Proposition 3.1 (Graph-distance propagation bound)

Let $U$ be a local update operator of radius $1$ on finite graph data. If two initial states agree on the ball $B_t(x)$, then after $t$ iterations their evolved states agree at $x$. Equivalently, a disturbance initially supported on $S\subset V$ can affect only vertices within graph distance $t$ of $S$ after $t$ update steps.

### Proof sketch

Induction on $t$. The $t=0$ case is immediate. If the evolved state at time $t$ depends only on the initial ball of radius $t$, one further local update enlarges dependence by at most one edge, so time $t+1$ depends only on the initial ball of radius $t+1$. $\square$

This is a causal-ordering statement for a discrete update schedule. It is **not** Lorentz invariance and does not define a physical propagation speed unless metric, scaling, and symmetry assumptions are supplied separately.

**Diffusive scaling & directional drift:** A radius-1 directed shift has finite graph speed $1$ with a preferred direction and no Lorentz symmetry. Moreover, under diffusive scaling ($h = 1/N$, $\Delta t = 1/N^2$), the graph-speed bound $h / \Delta t = N$ diverges as $N \to \infty$; a finite graph-distance bound per step does not fix a finite continuum speed without specifying how $h$ and $\Delta t$ scale together.

---

## 4. Regge-style curvature bookkeeping

If the carrier is a triangulated two-dimensional lattice, standard Regge calculus supplies a discrete curvature diagnostic. For equilateral triangles of face angle $\pi/3$, six triangles meet at a flat Euclidean interior vertex:

$$
\varepsilon_v^{\mathrm{flat}}
=
2\pi - 6\cdot\frac{\pi}{3}
=
0.
$$

If $k_v$ equilateral triangles meet at vertex $v$, the Regge deficit is

$$
\varepsilon_v
=
2\pi - k_v\cdot\frac{\pi}{3}.
$$

Positive deficit corresponds to local under-valence; negative deficit to local over-valence. Dictionary:

$$
\text{lattice irregularity}
\;\rightsquigarrow\;
\text{localized discrete curvature diagnostic}.
$$

This does **not** derive Einstein’s equations. To approach a gravitational theory one must add at least: a declared geometric carrier and scaling limit; a source term or matter model; an action with dimensional constants; discrete→continuum convergence; empirical calibration. Without those, Regge-style curvature remains a structural analogy and a useful diagnostic.

---

## 5. Scaling constants as interface parameters

Each physical theory has dimensional quantities. To compare defect magnitudes across theories, one builds dimensionless diagnostics. The constants $\hbar$, $c$, and $G$ may serve as **interface parameters** in such schemes:

- $\hbar$ — action scale relevant to quantum phase / noncommutativity *within quantum models*;  
- $c$ — converts temporal and spatial units and bounds relativistic propagation *in spacetime models*;  
- $G$ — couples stress–energy scale to curvature scale *in gravitational models*.

**Cautious statement:** $\hbar$, $c$, and $G$ may be treated as theory-specific scaling interfaces for dimensionless defect diagnostics. This does **not** imply a common physical ontology. Setting $\hbar=c=G=1$ removes conversion factors; it does not prove that quantum, causal, and gravitational defects are the same object.

**Lorentz-norm scope fence (for Lie-algebra extensions):** While the core of this note treats scalar cochains, promoting defects to $\mathfrak{so}(1,3)$-valued curvature or connection elements transforming by frame conjugation $X \mapsto B X B^{-1}$ encounters a sharp structural obstruction (see `GR_REVIEW_2026-11-26.md §5.5` and `constraint_closure_and_the_l1structure_of_physical_law.md`). In a null basis with $\eta = \begin{pmatrix}0&0&1&0\\0&1&0&0\\1&0&0&0\\0&0&0&1\end{pmatrix}$ (signature $(3,1)$), the boost $B(t) = \operatorname{diag}(t, 1, t^{-1}, 1)$ and nonzero nilpotent generator $N = \begin{pmatrix}0&-1&0&0\\0&0&1&0\\0&0&0&0\\0&0&0&0\end{pmatrix} \in \mathfrak{so}(1,3)$ satisfy $B(t) N B(t)^{-1} = t N$. Any finite, positively homogeneous, conjugation-invariant scalar function $f: \mathfrak{so}(1,3) \to [0,\infty)$ must therefore satisfy $f(N) = f(2N) = 2f(N)$, forcing $f(N) = 0$ on $N \ne 0$. Lorentzian extensions must therefore declare their `frame_behavior` explicitly (e.g., an observer-relative magnitude $f(F, u)$, indefinite invariants, or declared-frame witness counts) rather than assuming a boost-invariant positive norm.

---

## 6. A category of defect systems (optional grammar)

A useful abstraction is a category $\mathbf{Def}$ of defect systems — a common accounting grammar, not a unification of physical theories.

**Definition 6.1 (Defect system).** A defect system is a tuple

$$
D=(B,A,\delta,\|\cdot\|),
$$

where $B$ is a small base category or finite incidence structure, $A:B^{\mathrm{op}}\to\mathcal{C}$ is a presheaf into a normed category, $\delta$ is a coboundary or compatibility-defect operator, and $\|\cdot\|$ is a declared defect norm (often $\ell^1$-type).

**Definition 6.2 (Defect morphism).** A morphism $F:D_1\to D_2$ consists of a base functor and a compatible map on coefficients such that the induced cochain map commutes with the declared defect operator and is non-expansive or loss-ledgered with respect to the declared norms.

Quantum-contextual, causal, and geometric systems may each be represented as objects of this structural category. That is **not** a unification of the theories.

---

## 7. Weak products and coupled defect systems

Given defect systems $D_1$ and $D_2$, a weak product on product bases with componentwise defects may use

$$
\|(\omega_1,\omega_2)\|_\times
=
\|\omega_1\|_1+\|\omega_2\|_2.
$$

A stronger tensor-like coupling requires cross terms. On a graded tensor product of cochain complexes, the differential for homogeneous $x$ of degree $\deg x$ requires the graded Koszul sign:

$$
d(x \otimes y) = d_1 x \otimes y + (-1)^{\deg x} x \otimes d_2 y.
$$

Without the $(-1)^{\deg x}$ sign (i.e., writing an unsigned $d_1 \otimes I + I \otimes d_2$ outside characteristic $2$), $D^2 = 2\, d_1 \otimes d_2$ need not vanish: on the two-step complex $\mathbb{Z} \to \mathbb{Z}$ over characteristic zero, the unsigned operator yields $D^2(e_0 \otimes e_0) = 2 e_1 \otimes e_1$ (matrix entry $D^2 = 2 e_{11}$), whereas the graded operator yields $D^2 = 0$; $\mathbb{F}_2$-only tests conceal this error. Even with the graded sign, the tensor coupling becomes a genuine monoidal theory only when associators, unitors, braiding data, coefficient categories, and norm compatibility are declared and checked. Without those data, treat it as a **candidate construction**, not a theorem.

---

## 8. Coarse-graining loss

Finite $\ell^1$ edge records and continuum / averaged $\ell^2$-style descriptions do not carry the same information. Replacing $\|\cdot\|_1$ by $\|\cdot\|_2$ on a finite-dimensional vector space does not itself delete information (finite-dimensional norms are equivalent); information is lost by the non-injective **coarse-graining map** $F$ and its kernel $\ker F$.

Let

$$
F:C^1(G,\ell^1)\longrightarrow C^1_{\mathrm{avg}}
$$

be a coarse-graining map (e.g. local averaging into continuum samples). Such maps are generally non-injective: opposite signs, orientations, local cycles, and sparse supports can be averaged away. Therefore

$$
F(\omega_1)=F(\omega_2)
\quad\not\Rightarrow\quad
\omega_1=\omega_2.
$$

**Contractive Transport & Compositional Loss Cocycle:**  
When $F = (F_0, F_1)$ is a contractive cochain map ($F_1 d_0 = d'_0 F_0$ and $\|F_1\| \le 1$), quotient residuals satisfy $\Phi'(F_1 \omega) \le \Phi(\omega)$. Defining the nonnegative loss $L_F(\omega) := \Phi(\omega) - \Phi'(F_1 \omega) \ge 0$ yields an exact compositional cocycle for composable contractive maps:

$$
L_{G \circ F}(\omega) = L_F(\omega) + L_G(F\omega).
$$

For example, the contractive map $F(x, y) = x + y$ (with $d_0 = 0$) maps $(1, -1)$ from $\Phi = 2$ to $\Phi' = 0$ purely by cancellation in $\ker F$, not by data repair. Reconstruction from coarse data requires extra structure: connectivity, orientation, gauge choice, local parity, sampling assumptions, or a recovery prior.

> **Structural asymmetry:** coarse-graining can be natural while reconstruction is non-canonical.

This asymmetry is useful for thinking about microscopic-to-macroscopic representation change. It is **not** a proof that quantum mechanics and general relativity are two shadows of a single substrate unless a full realization map is supplied.

---

## 9. Conditional continuum / total-variation bridge

For suitable graph sequences, embeddings, and weights, discrete $\ell^1$ edge functionals may converge to total-variation-type continuum functionals with a **named** (generally anisotropic) integrand $\varphi$, schematically

$$
\sum_{e\in E_h}
w_e\,|s(v_e^+)-s(v_e^-)|
\;\longrightarrow\;
\int_\Omega \varphi(\nabla s(x))\,dx
$$

under explicit discretization hypotheses (see Chambolle, Giacomini, & Lussardi 2009, `arXiv:0902.2313`). A public claim must name: the graph sequence; embedding; weight scaling; topology of convergence; compactness assumptions; isotropy vs anisotropy.

**Square-Grid Anisotropy Witness:** Nearest-neighbor coordinate $\ell^1$ differences on a square mesh do not become isotropic under refinement. Equal Euclidean unit gradients $(1, 0)$ and $(3/5, 4/5)$ give exact coordinate $\ell^1$ energies $1$ and $7/5$ at every tested refinement $n = 1, 2, 4, 8, 16$.

**Discrete Solution vs. Residual Convergence:** For Regge-facing continuum limits, Brewin & Gentle (2001, `gr-qc/0006017`) show that convergence of discrete Regge solutions and the behavior of discrete residuals evaluated on sampled continuum solutions need not track one another directly. Continuum-bridge claims must therefore compare named geometric observables and actual discrete solutions (such as curved vacuum Kasner benchmarks), not a decreasing diagnostic alone.

If those hypotheses are supplied, the continuum limit may lead to anisotropic total-variation flow or BV structure (standard variational analysis). If they are not, the statement remains a formal analogy. This paper does **not** prove a new $\Gamma$-limit theorem.

---

## 10. Quarantined physics-facing themes

| Old theme | Status in this version |
|---|---|
| Standard Model group selection | Quarantined — needs representation constraints + tested search + physical mapping |
| Fine-structure constant estimate | Removed as evidence — numerology unless derived from a validated packet |
| Dark matter / dark energy mechanisms | Research prompts only |
| Black holes as saturated defect regions | Analogy only |
| Einstein equations from cochains | Not proved — Regge bookkeeping retained; dynamics not derived |
| Planck scale as single-edge defect threshold | Interpretive bridge only |
| QM/GR unification | Not claimed — coarse-graining asymmetry is a representation boundary |

---

## 11. Relation to finite obstruction calculus (plain language)

In later programme language, this paper sits near the **finite obstruction layer**. It supplies examples for:

$$
\text{Difference}\to\text{Repair}\to\text{Quotient}\to\text{(optional) Closure diagnostics}.
$$

| Layer role | Contribution of this paper |
|---|---|
| Finite obstruction calculus | Finite defect, repair image, quotient residual, local propagation |
| Authority / terminalization | **Not supplied** — external |
| Representation change | $\ell^1\to\ell^2$ / continuum coarse-graining needs transport/loss accounting |
| Continuum completion | Conditional; later packets only |

This paper helps **compute residuals**. It does not decide physical authority.

---

## 12. Retained results and non-claims

### Retained results

1. Finite $\ell^1$-type defect systems give a clean grammar for defect, repair, and quotient residual.  
2. Local update rules imply finite graph-distance propagation per update step.  
3. Triangular lattices support standard Regge-style curvature bookkeeping via vertex deficits.  
4. Dimensionless comparison of theory-facing defect diagnostics may use $\hbar$, $c$, $G$ as **interfaces only**.  
5. A category of defect systems is a useful common structural grammar (optional).  
6. Coarse-graining from sparse $\ell^1$ records to averaged representations is generally information-losing.  
7. Total-variation limits are plausible only under explicit discretization and convergence hypotheses.

### Non-claims

No derivation of QM, GR, or the Standard Model; no prediction of physical constants; no quantitative dark-sector model; no proof of Lorentz invariance or observer equivalence; no authority claim without a separate finite authority packet.

---

## 13. Conclusion

The salvageable core of the older paper is not a theory of everything. It is a finite obstruction framework with useful scaling and representation boundaries: local differences can be measured, exact repairs quotiented out, residuals tracked, finite propagation follows from local updates, and coarse-graining can hide information.

That is enough. It is mathematically useful and compatible with the later finite obstruction calculus programme. Physics-facing material is a disciplined research surface, not an asserted result.

> **Conservative thesis:** $\ell^1$ causal-lattice language is an obstruction accounting framework, **not** a completed physical unification.

---

## References

1. T. Regge, “General Relativity Without Coordinates,” *Il Nuovo Cimento* **19** (1961), 558–571.  
2. L. Ambrosio, N. Fusco, and D. Pallara, *Functions of Bounded Variation and Free Discontinuity Problems*, Oxford University Press, 2000.  
3. A. Braides, *Gamma-Convergence for Beginners*, Oxford University Press, 2002.  
4. A. Chambolle, “An algorithm for total variation minimization and applications,” *J. Math. Imaging Vision* **20** (2004), 89–97.  
5. M. Desbrun, E. Kanso, and Y. Tong, “Discrete Differential Forms for Computational Modeling,” in *Discrete Differential Geometry*, Birkhäuser, 2008.  
6. S. Mac Lane, *Categories for the Working Mathematician*, Springer, 1971.  
7. J. A. Hansen and R. Ghrist, “Toward a spectral theory of cellular sheaves,” *J. Appl. Comput. Topol.* **3** (2019), 315–358.  
8. J. H. Carroll, “General Theory of Finite Obstruction Calculus,” CODA-FOC package, 2026 (DOI pending republication).  
9. J. H. Carroll, “L1-Native Cohomology of Defect Fields: Quotient Norms, Dual Circulations, and Hodge Inflation,” 2026 (DOI pending republication).  
10. J. H. Carroll, “Projection Obstruction for Factorized States…,” Zenodo, 2026. DOI: [10.5281/zenodo.21752743](https://doi.org/10.5281/zenodo.21752743).  
11. A. Chambolle, A. Giacomini, and L. Lussardi, “Continuous limits of discrete perimeters,” *ESAIM: M2AN* **44** (2010), 191–230, `arXiv:0902.2313`.  
12. L. C. Brewin and A. P. Gentle, “On the convergence of Regge calculus to general relativity,” *Class. Quantum Grav.* **18** (2001), 517–526, `gr-qc/0006017`.  

Historical source notes from earlier unification drafts are **not** load-bearing citations.
