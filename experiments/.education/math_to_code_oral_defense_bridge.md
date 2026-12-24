# Math-to-Code Oral Defense Bridge

**Status:** Replaces `education_for_jeremy_000.md`, `001.md`, and `002.md`.  
**AuthorityEffect:** None.  
**Purpose:** Map implemented code structures (exact rational cochains, planar colored operads, e-graphs/rewriting, and sheaf/quotient descent) onto standard mathematical terminology without code-first hand-waving or speculative physics claims.

---

## Module 1: Rewriting, Equivalence, and Colored Operads

1. **Congruence Closure (E-Graphs & Quotients):**  
   Given an equivalence relation $\sim$ on terms and an operation $f$, what extra law turns an equivalence relation into a *congruence*? Why does pointwise agreement on current outputs fail to be a congruence for stateful transitions?
2. **Confluence & Termination (Newman's Lemma):**  
   Define *local confluence* (joinability of critical peaks) and *termination* (well-founded rank/measure). Why does local confluence fail to guarantee unique normal forms without termination?
3. **Planar vs. Symmetric Colored Operads:**  
   State the data of a colored operad (colours, typed operations $\theta : (c_1,\dots,c_n) \to c_0$, partial composition $\circ_i$, and units). Write down the two associativity laws:
   - **Sequential:** $(\theta \circ_i \phi) \circ_{i+j} \psi = \theta \circ_i (\phi \circ_j \psi)$
   - **Parallel ($i < k$):** $(\theta \circ_i \phi) \circ_{k + |\phi| - 1} \psi = (\theta \circ_k \psi) \circ_i \phi$  
   What changes when an operation is declared `Symmetric` rather than `Planar`, and how does a single counterexample falsify a false `Symmetric` declaration?
4. **Functors & Naturality (No "Structs/Traits"):**  
   What two equations must a functor $F : \mathcal{C} \to \mathcal{D}$ satisfy? What commuting square defines a natural transformation $\eta : F \Rightarrow G$? Where does Yoneda ($r : \forall X,\, (S \to X) \to X$) appear when reading a slot without naming a token?

---

## Module 2: Discrete Cochains, $\ell^1$ Duality, and Gluing Obstructions

5. **Coboundary & Exactness ($\delta^0$):**  
   On an oriented finite graph $G = (V, E)$, write the discrete coboundary operator $(\delta^0 \phi)(u \to v) = \phi(v) - \phi(u)$. What does $\delta^0 \phi = c$ mean, and what is the cycle condition ($\text{curl} = 0$ on fundamental cycles) that characterizes $\text{im}(\delta^0)$?
6. **$\ell^1$ vs. $\ell^2$ Residual Minimization:**  
   Minimizing $\|c - \delta^0 \phi\|_2^2$ smears inconsistency smoothly across edges. Minimizing weighted $\ell^1$ cost $\sum_e w_e |c_e - (\delta^0 \phi)_e|$ concentrates residual support onto at most the cycle rank $|E| - \text{rank}(\delta^0)$ edges. Explain geometrically (LP vertices / basic feasible solutions) why $\ell^1$ produces sparse residuals, and why strict primal descent does *not* certify optimality without a feasible dual circulation $y$ ($\delta^{0\top} y = 0$, $|y_e| \le w_e$, $c \cdot y = D(c, \phi)$).
7. **Presheaves, Sheaves, and Local-Green / Global-Red (LGGR):**  
   State the locality and gluing axioms separating a sheaf from a presheaf. Give the minimal 3-edge cycle counterexample where every local edge constraint is satisfiable (local green), yet no global potential $\phi \in C^0$ glues them (global red, $H^1 \neq 0$).
8. **Kernel vs. Image (IR-1 vs. IR-2):**  
   Give an example of two maps with the exact same kernel (so identical factoring power for demands) whose images differ. Why is equality of kernels strictly weaker than equality of repair images?

---

## Module 3: Operators, Spectral Intuition, and Logical Prices

9. **Hermitian Operators & Commutators:**  
   Why does a symmetric/Hermitian matrix guarantee real eigenvalues and an orthogonal eigenbasis? In linear algebra terms, what does $[A, B] = 0$ vs. $[A, B] \neq 0$ imply about simultaneous eigenbases?
10. **Circulant Symmetry Under Coarse-Graining (Scoped Version of the Old $N=1024$ Note):**  
    Why does dyadic decimation commute with a shift-invariant operator on a cycle $C_{2^k}$, whereas a generic irregular graph exhibits nonzero commutation defect $\|RG \circ T - T \circ RG\| > 0$? (Note: this is a finite Fourier/symmetry fact, not a physical-constants theorem.)
11. **Retractions vs. Equivalences & Constructive Prices:**  
    Given $u : A \to B$ and $f : B \to A$ with $f(u(a)) = a$, explain why a missing point in $\text{im}(u)$ forces a kernel collision in $f$, and why `ExactRecovery` + `RecoveredDynamics` does not force `JudgedCommutation`. What logical principle is priced by demanding cotransitivity (`WLEM`) or stability (`DNE`) universally over all observers?

---

## Quarantined Legacy Claims (Retired from `000`–`002`)

The following items from the original three files were intentionally dropped and must not be reused as established claims:
- *"Proved that physical constants are geometric resonances"* (unsubstantiated Tier-4 hype).
- *"RG defect is the defining criterion of reality"* and the unscoped $N=1024$ ring commutation claim.
- Dead/unmatched module references: `PTIR compiler`, `lambda L097`, `CoboundaryNorm`, `Single Obstruction Theory (SOT)` / Meron condensation claims without a scoped cochain/Fock carrier.
