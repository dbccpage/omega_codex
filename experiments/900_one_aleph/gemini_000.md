Across the ten files, your investigation splits into two complementary tracks that converged on the same boundary from opposite sides: the **ONE / Aleph IR / NF track** (Rounds 1–6 and Gemini 01–04) built a concrete, decidable semantic floor just underneath Lean, while the **bare lift/forget track** (`fugu-max-ultra` Rounds 1–2 and *Why Only Two Rules?*) stress-tested how far below that floor you can strip primitives before the mathematics collapses.

## 1. What Survived Underneath Lift, Forget, and Lean

The smallest working substrate that actually recovers nontrivial mathematics without smuggling in Lean's type theory is a **scoped comparison**—formalized in NF-001 as an evaluated operation system $\mathcal{K} = (P, O, \mathrm{ev}, \bowtie, \Omega)$ declaring presentations, outcomes, evaluation, a comparison relation, and admitted operations. Four results from this layer held up cleanly under audit:

* **Observation $\neq$ Construction (the sharpest surviving theorem):** Recovering an answer from a test family's fibers is strictly different from constructing that test inside an admitted operation repertoire.


* On three coordinates, $U=\{100,010,001\}$ and $V=\{200,020,002\}$ have identical count ($\equiv_N$) and existence ($\equiv_B$) kernels—both recover $r=010$ (via halving for $V$)—yet $010 \in S(U)\setminus S(V)$ under $\Omega=\{0,1,+,\odot\}$ because $S(V)$ preserves uniform coordinate parity.
* In the reverse direction, $A=\{110,101\}$ and $W=\{100,110,101\}$ generate the exact same semiring $S$ (since $110\odot 101 = 100$), yet have different raw $N$- and $B$-kernels ($f=100, g=011$ collide on $A$ and separate on $W$).
* **Theorem C1** gives the exact collapse boundary: observational and constructive equivalences coincide for all finite families iff every constructor descends post-evaluation *and* every recoverable decoder lifts back into an $\Omega$-term. Otherwise, the lossless normal form is the fibered pair $(\mathrm{NF}_{\mathrm{obs}}, \mathrm{NF}_{\mathrm{con}})$.




* **Three concrete finite layers below Lean:**
* *Input IR:* Finite scoped constraint diagrams with exposed vs. private ports, lowered to exact private-fiber counts $w_D(j)=\#\{h:D(j,h)\}$. Join multiplies profiles across disjoint private scopes; hiding sums over hidden values.
* *Observational NF:* Exact rational row span (`RREF` on a declared column order, or the $S_X$-equivariant orthogonal projector $P_V=B^\top(BB^\top)^{-1}B$ in characteristic $0$) for counts, and ordered bitmask union-closure $\mathcal U(A)$ for existence.
* *Constructive NF:* For monotone $\Omega=\{0,1,+,\odot\}$, target-$r$ membership in $S(A)$ is decided via coordinatewise overflow saturation ($\top_i=r_i+1$, retaining $0\cdot\top_i=0$ so later zero-multiplication can pull overflowed entries back into range). Once subtraction enters ($R(A)\subseteq \mathbb Z^n$), Noetherian row-HNF saturation and finite ring quotients $\pi_m:\mathbb Z^n\to(\mathbb Z/m\mathbb Z)^n$ take over.




* **Non-uniform fibers defeat affine intuition:** Stepping one relation outside $\{I,X,T\}$ to distinct-argument binary `OR` ($O$) or implication ($M$) breaks uniform fibers. On a single bit $a$, distinct-argument $O$-conjunctions can never exclude $a=0$ (total $B$-blindness on nonzero inputs), yet the star tests $O(x_i,h_i)$ produce a determinant-$1$ Kronecker matrix $\begin{pmatrix}1&1\\1&2\end{pmatrix}^{\otimes \vert{}J\vert{}}$ that completely determines every numerical profile $f$ without a single singleton support.


* **Below-Lean R0 adequacy and the `Empty → Unit` catch:** Lowering finite Lean R0 declarations (`0.0.0.0.2`–`0.0.0.0.7`) into the First NF collapsed distinct Lean namespaces (`occasionCert` and `self_receipt_blocks_auth`) to the exact same normal form (`RREF = [[1,1]]`, `U = [0,3]`). Testing `empty_source_no_factors` (`Empty → Unit` vs. `Empty → Empty`) caught a real seam: the lowered First NF matches `RealizedFiberFactors` unconditionally, whereas total-codomain `Factors` requires the explicit off-image guard `(report surjective) ∨ (demand codomain inhabited)`.



## 2. What Broke, Was Retracted, or Hit Hard Impossibility Walls

The adversarial rounds did the most valuable work by killing seductive shortcuts before they could harden into axioms:

| Claim / Shortcut Tested | Verdict | Exact Countermodel / Obstruction |
| --- | --- | --- |
| **Cardinality classifies R1 vs. R2** | **Refuted** | On 4 cases, $p=(0,0,0,1), q=(0,1,1,0)$ has a 3-value joint report $(p,q)$ that resolves the obstruction while shrinking relative to the carrier. R1 vs. R2 tracks availability in $\mathcal L$, not carrier size.

 |
| **Certified exhaustion forces a lawful extension** | **Refuted** | Exhausting $\mathcal R_{\mathcal L}(O)$ does not supply extension existence, and adjoining $e$ with $d'_0(e)=r$ on $d_0(a)=2a$ kills $H^1=\mathbb Z/2$ while minting $H^0=\mathbb Z$—violating preservation if $H^0$ or $H^1$ is protected.

 |
| **Bare $a\#b$ + unary $L, F$ forces $\mathbb N$ / infinitude** | **Retracted / Refuted** | `fugu-max` retracted its Round 1 infinitude proof in Round 2: $M_{\mathrm{id}}$ and $M_{\mathrm{swap}}$ on $\{0,1\}$ satisfy $a\#b$, $\#$-preservation, and $FL=\mathrm{id}$. Groundedness ($a\notin\operatorname{im}L$) was an unforced axiom.

 |
| **A least / coarsest faithful quotient exists on bare $T$** | **Refuted** | $q_{\mathrm{id}}$ merges $a\sim La$ and $q_{\mathrm{swap}}$ merges $La\sim b$; any common coarsening merges $a\sim b$, violating $a\#b$. The poset of lawful quotients has no coarsest element.

 |
| **Recovery + open-future no-loss allows genuine forgetting** | **Refuted** | Unrestricted future witnessability forces $F$ injective; combined with $FL=\mathrm{id}$, this forces $LF=\mathrm{id}$ (reversible isomorphism only).

 |
| **Universal history cover exists for non-injective maps** | **Refuted** | On $A=\{0,1\}, f\equiv 0$, the double-ray cover $\{0,1\}\times\mathbb N$ has a fixed-point-free ray-swap automorphism, blocking an initial cover.

 |
| **Unary $L, F$ can term-define pairing / formal math / QM** | **Refuted** | Every term in a constants-plus-unary signature depends on at most one variable; no faithful binary pairing is definable, and countable closed terms cannot name uncountably many qubit rays.

 |
| **Target-exact finite homomorphisms survive subtraction** | **Refuted** | Theorem C3a: in any infinite additive group, pigeonhole yields $a\neq b$ with $\tau(a)=\tau(b)$, so $d=a-b\neq 0$ breaks $\tau^{-1}(\tau(r))=\{r\}$ everywhere.

 |
| **Canonical representatives exist without symmetry breaking** | **Split (Char 0 vs. 2)** | In char $0$, $(\ell^1,\ell^2)$ selects the unique $D_4$-invariant barycenter $(1/4,1/4,1/4,1/4)$ on $C_4$. In char $2$, the frustrated $C_4$ switching orbit has zero $D_4$-fixed labellings—a spanning tree or edge order is provably required.

 |

## 3. How the Two Tracks Fit Together

| Dimension | Track A: ONE Rounds 1–6 + Gemini 01–04 | Track B: `fugu-max-ultra` Rounds 1–2 |
| --- | --- | --- |
| **Starting point** | Scoped finite presentations, explicit readouts ($N, B$), explicit constructors ($\Omega$).

 | Bare witnessed distinction $a\#b$ and unary symbols $L, F$.

 |
| **Main achievement** | Concrete, decidable IR + Observational/Constructive NFs + exact collapse/completeness/HNF theorems + R0 adequacy bridge.

 | Pinpointed the exact floor below which nothing emerges: without scope, policy, and multi-input constructors, everything collapses to two-state models or branching unforced choices.

 |
| **Shared convergence** | Both independently prove that **continuation/future policy** (G3 / contextual congruence) and **permission/preservation** (T5 / $H^0, H^1$ trade) cannot be erased into static reports.

 | Same convergence: static quotients break under future contexts (3-state minimal witness), and non-transitive not-apartness blocks a single canonical quotient.

 |
| **Verification status** | Historical model executions + Round 5/ALEPH-C14 Python checks; Gemini 02–04 Python runs transcribed Lean R0 by hand rather than calling `lake build`.

 | Pure hand/proof derivations; Lean and Python snippets in `r01`/`r02` are explicitly unexecuted (`OPEN`).

 |

---