# Mark to Computation — Adversarial Consolidation 001

**Verification boundary & discipline:**

- All 18 attached files (`input_file_6.txt`–`input_file_23.md`) were read and audited. Referenced repository `.lean` files, Rust crates, JSON receipts, and external preprints (including Oct–Nov 2026 ETH claims) are **not** attached and were **not** replayed or compiled; Lean theorem names and counts cited inside the corpus are marked `REPORTED`.
- No Lean compiler was executed in this turn; **all Lean 4 snippets in §J are explicitly UNCOMPILED** (never `CHECKED`).
- All Python finite checks (group action `BS(1,2)`, Rule 90/Lucas/cyclic/$\mathbb{F}_3$, Fourier zero-divisor countermodel, clause-count reconciliation, frustration/MaxCut, 2-qubit QFT table, reversible permutation extension) were executed directly (`CHECKED` strictly for the tested finite instances).
- No files were deleted; §M records dispositions only. This response executes Consolidation Round 001 and does **not** emit the final `mark_to_computation.md`.

**Status labels:** `SUPPLIED`, `ASSUMED`, `DEFINED`, `DERIVED`, `PROVED`, `CHECKED`, `REPORTED`, `IMPORTED`, `CONJECTURED`, `OPEN`, `WITHDRAWN`.

---

## A. Exact Source Coverage Inventory

| File | Original / Role | Bytes | Key Unique Mathematical Content | Actual Status of Claims | Subsumed / Notes |
| --- | --- | ---: | --- | --- | --- |
| `input_file_6.txt` | Adversarial Consolidation 001 prompt | 47,186 | Defines `MTC001`–`MTC014`, 12-chapter plan, Round 001 mandate | `SUPPLIED` | Duplicates pasted prompt |
| `input_file_7.md` | `CHATGPT vs. JEREMY` dialogue | 7,574 | Framing of computation, QFT, Chalmers touchpoints (`QSqrt2I`, `EighthTurnBoundary`) | `REPORTED` / prose | HTML-stripped `"2 2 tape reads"` caused `v0`/`v1` `2²` misread! |
| `input_file_8.md` | `classical_computation_definitions.md` | 11,126 | `glm5.3flash`, `nemotron`, **Kimi K3.1 Pro** (`U1=(H,swap,e)`, 4-map classification, `E(a)=E(b)=r`) | Standard + `PROVED` (Kimi §2–3) | Kimi section is substantive; first two are textbook |
| `input_file_9.md` | `computation_proofs.md` | 48,132 | Written proofs: `COMP-C1`–`C8`, `QCV-*` repair queue/concat/depol/Bloch, `AUTHF-*` terminalizer/reports/`DirectTM`/`TokenCode`, `multiTape_p_transport` | `PROVED` (written) / `REPORTED` (Lean refs) | **Byte-identical to `input_file_11.md`** (`SHA-256: 86edccb557663c0a...`) |
| `input_file_10.md` | Integration plan (`paper.md` + DeepMind QFT) | 24,953 | 2-qubit Omega↔DeepMind QFT bridge, 4-row phase/swap table, `777`-path register, `41` `U0C` + `42` `WDE` ledgers | `CHECKED` (4-row table!) / `REPORTED` (upstream) | Unique: exact DeepMind alignment & QFT controls |
| `input_file_11.md` | `computation_proofs.md` (duplicate) | 48,132 | Identical byte-for-byte copy of `input_file_9.md` | Duplicate | Safe to `RETIRE` once `file_9` retained |
| `input_file_12.md` | Obstruction & WIR-vs-U0 dialogue | 38,783 | `no_invariant_selection`, `occurrence_iff_ends`, `orient_initial`, `D2`/`S2` apartness refs, Rule 1/2 dichotomy | `REPORTED` (Lean refs) + flawed WIR-precedence flip | Both turns overstate absolute precedence (**MTC002**) |
| `input_file_13.md` | `from_first_mark_to_quantum_computing.md` | 8,822 | Scoped bridge: `<>` non-admission, `P`/`NP` unary reach, Cook–Levin, reversible embedding, `BQP` telescoping error | `PROVED` (prose) / `REPORTED` (Lean) | Cleanest concise boundary summary; flags `OWE-54` stale |
| `input_file_14.md` | `from_u0_to_computation_paper.md` (v0.10 + README) | 116,860 | 7-rung survey, `UCode`/`WCodeSuccession`, `ReachCheckerAsReach` (57 marks), `MultiwayCausalInvariance`, `IrreducibilityAndHierarchy`, `AIT`, `SKI`/Landauer `maxFiber`, `QuantumCircuitBridge`, `AlgebrizationQueryEvasion`, `CyclotomicQFT`, `BoundaryProjectionBridge`, **§4.9 Signed tensor reframing** | `REPORTED` (Lean/Python receipts); **§1.1 conflates `<>` = `U0`!** | Contains **critical** §4.9 octonion crossing & `8m-1`/`32m-4` counting compiler |
| `input_file_15.md` | `fugu(1).md` (`What Precedes U0?`) | 11,818 | Unordered-pair 3-state extension `M={[a,a],[b,b],[a,b]}`, unique `T(c)=μ`, `E→D→D` latch, initial-condition caveat | `PROVED` (finite) | Highest-clarity elementary `U0` analysis |
| `input_file_16.md` | `gemini_carbon_high.md` | 7,003 | Accessible summary + 3 sharp questions (depth-equalization cost, Rule 30 charity, deep vs cosmetic Chalmers bridge) | Mostly `REPORTED` / prose | Overstates signed path sums = quantum computation |
| `input_file_17.md` | `p_vs_np_and_eth_from_genesis.md` | 36,647 | Tag colouring (`b=1` vs `b≥2`), 3 sign origins, switching normal form (`2^{ | E | - | V | +c}`), frustration=` | E | -MaxCut`,`Φ_1` dichotomy, `Prop 5.1`(`#4-SAT`),`Conj 4.5`,`Conj 7.1` | `PROVED` (Props 2.1, 3.1, 4.1, 4.3, 5.1*, 6.1) / `REPORTED` (ETH) | *See **MTC019** clause/var fix!* |
| `input_file_18.md` | `pequalnp_and_external_lean_2026_11_24_receipt.md` | 6,266 | Provenance of `pequalnp-proofs` (`2b6fa22c`), `formal-quantum-computation` (`489edc70`), Rust crates | `REPORTED` (provenance) | External metadata; `OWE-51` open |
| `input_file_19.md` | `perplexity_p_np_2026_11_23_receipt.md` | 10,635 | Negative `Q1`–`Q13` web-search receipt + `Q14`/`Q15` disambiguation | `REPORTED` (retrieval) | Low mathematical value; `ARCHIVE` |
| `input_file_20.md` | `u0_to_a_bit.md` | 8,710 | Exact inventory of breaks from `<>` to `Bit`: `inscription_underdetermines_floor`, `3C 3E`, byte-0 1-bit flip, `OmegaOne`, `der_183`, `der_184` widths, `der_9118` | `REPORTED` / `PROVED` (breaks) | Crucial anchor for **MTC001** & `OWE-05` |
| `input_file_21.md` | `v0_review.md` | 39,491 | Editorial review covering `TM0`/1250 marks/3-valued verdict & Authorization factorization barrier | Editorial consolidation | Contains material **dropped** in `v1`; conflates `<>` = `U0` |
| `input_file_22.md` | `v1_review.md` | 41,492 | Editorial review absorbing `fugu(1).md` 3-state extension & presentation invariance | Editorial consolidation | Drops `TM0` & Auth sections; conflates `<>` = `U0` |
| `input_file_23.md` | `witnessed_difference_erasure` v0.6 | 110,358 | `DER-44977`–`44992`: Fano `×5`, `AG(2,3)` `×1`, hyperforest 3-bdy transparency, mod-2/5 blindness, `OProg`, `LinearParsimoniousFin`, planar `k`-fan chords, `OracleTapeBGS`, `ContractionDeriv` + Boolean Shadow, RVW zig-zag expanders, `2^{c(G)}` shortcut, `SizedArr` `2^r` solver, `SparseCountingCompiler`, `BoundaryProjectionBridge` | `REPORTED` (Lean/Python receipts) | Rich core results; `OWE-51` & `OWE-4264` open |

---

## B. Exact Differences Between `v0_review.md` (`input_file_21.md`) and `v1_review.md` (`input_file_22.md`)

1. **Present in `v0_review.md`, DROPPED from `v1_review.md`:**
   - Entire **§2.3** (*Rewriting, `TM0`, bounded vs. unbounded supply*): three-valued bounded-reach verdict (`reachable`/`unreachable`/`bound exceeded`), `1250` TM1 tape marks, `TM2→TM1→TM0` chain, `two marks suffice for coding`, and explicit `OWE-56` blank-supply analysis.
   - Entire **§2.4** (*Authorization and the factorization barrier*): terminalizer soundness/completeness/rejection-soundness/closure, `self_receipt_splits_validity`, physical site separation irrelevance, and `DirectTM`/`TokenCode` round-trip rejections.
2. **Present in `v1_review.md`, ABSENT from `v0_review.md`:**
   - §2.1–2.2 expanded from `fugu(1).md` (`non-selection` proof, 4-map classification of `H`, unordered pairs with repetition `M={[a,a],[b,b],[a,b]}`, unique `T(c)=μ`, one-shot `E→D→D` latch, predecessor-loss cost).
   - §3.2 explicit **Proposition (presentation invariance)**.
   - Adds `Witnessed-Difference Erasure` explicitly to its §1 source list (though neither review deeply absorbs `DER-44977`–`44992`).
3. **Formatting & shared errors in both:**
   - Both identify `<>` directly with `U0` (`DER-01`) — violating `u0_to_a_bit.md` (**MTC001**).
   - Both assert `"U0 and WIR are siblings under A1i"` as a settled precedence verdict without typed comparison maps (**MTC002**).
   - Both fix `"2^2"` to `"2"` reads on Rule 90 without noticing HTML-stripping in `input_file_7.md`, and **neither** proves the `2^popcount(t)` information-theoretic query lower bound (**MTC008**; `v0`/`v1` A3 actually errs in suggesting memoization might beat `2^popcount(t)` on $\mathbb{Z}$!).
   - Both leave raw syntax artifacts (`v0`: backticked `` `$H$` `` and `fibre_descent_vs_fibre_aggregation$:` typo; `v1`: `$DECIDABLE$` / `$DER\text{-}01$` unformatted italics).

---

## C. Missing Mathematical Results Omitted by Both `v0_review.md` and `v1_review.md`

1. **`u0_to_a_bit.md` (`input_file_20.md`):** `inscription_underdetermines_floor`, `3C 3E` frame check (`4/744` passing in `der_9149`), byte-0 1-bit separation, `OmegaOne` seed-edge bit naming, `der_184` distinct width formulas (`k` vs `⌈log₂|α|⌉+1`), and `der_9118` five-field defect-packet reconstruction.
2. **`fugu(1).md` (`input_file_15.md`):** Exact initial-condition witness requirement ($x_0 = E$) to read $D$ as an event record (**MTC005**); `v1` retained the latch table but weakened this qualification.
3. **`p_vs_np_and_eth_from_genesis.md` (`input_file_17.md`):** Tag colouring (`b=1` BFS vs `b≥2` NP-complete, Prop. 3.1), three sign origins (orientation/cancellation/exchange + Prop. 4.1 characters of $S_n$), switching normal form (`2^{|E|-|V|+c}` classes), frustration $= |E| - \mathrm{MaxCut}$ (Prop. 4.3), `Φ_1` coefficient dichotomy (`ℚ/ℤ` LP vs `𝔽_2` NP-hard + `Conj 4.5`), involution cancellation vs free-triangle refutation, and `Prop 5.1` (`#4-SAT` signed-sum reduction).
4. **`from_u0_to_computation_paper.md` §4.9 (`input_file_14.md`):** Octonion 3-bit crossing split $2X = R + C$ (row/col ranks `8` vs `64`, `448/4096` sign-loss entries), `FramedCrossing8` tree vs two-branch cost reversal, and `8m-1` / `32m-4` width-4/width-3 counting compilers.
5. **`witnessed_difference_erasure` v0.6 (`input_file_23.md`):** Punctured Fano `×5`, Fano-free `AG(2,3)` `×1` forced equality, hyperforest 3-boundary transparency (`|B|=4` exact Boolean threshold), mod-2/5 blindness + breached-interior countermodels, `LinearParsimoniousFin`, planar `k`-fan chords + both crossing normalizations (`1,562,500` vs `2,500`), easy-chain `⌈(3/2)^m⌉` affine-cover bound, full two-sided `OracleTapeBGS`, live-port `ContractionDeriv` + Boolean Shadow Theorem, explicit RVW zig-zag expanders `expanderG t` (`37^{6+8t}`), `2^{c(G)}` component shortcut, `SizedArr` `2^r(13n+21m+7)` solver, and `SparseCountingCompiler` (`U=0`, `31·|cs|`, `pinned = #F`).
6. **`computation_proofs.md` (`input_file_9.md`):** Full repair queue dichotomy (`λ ≤ (1-g)μ`), concatenation threshold trichotomy (`p_{k+1} = c p_k^2`, `r < 1 / = 1 / > 1`), level-dependent overhead criterion (`A_k ≤ M^{2^k}`), depolarizing trace-distance decay `(1-p)^t ≤ 1/(1+pt)`, and exact `ℚ`-Bloch decay.
7. **`input_file_10.md`:** DeepMind↔Omega 2-qubit QFT order alignment (`SWAP H0 CS H1` vs `H1 CS H0 SWAP`) and the exact 4-row phase/swap control table (`CHECKED`: `0/16, 6/16, 4/16, 4/16`; probs `1, 1/4, 1/2, 0`).
8. **`input_file_8.md` (Kimi K3.1 Pro):** Alternative symmetry-preserving erasure $E(a)=E(b)=r, E(r)=r$ and reset machine `U1=(H,swap,e)`.
9. **`input_file_14.md` §§1.2, 2.1, 4.3:** `UCode`/`WCodeSuccession` (`noFloor_atMostOne`, `z2_swap_no_stepRec`), 57-mark `ReachCheckerAsReach`, and `AlgebrizationQueryEvasion` (constructive Aaronson–Wigderson Lemma 4.3).

---

## D. Corrections & Audits to `MTC001`–`MTC014`

- **MTC001 (`PROVED`):** *Audit:* `v0_review.md` L47, `v1_review.md` L44, and `from_u0_to_computation_paper.md` §1.1 all equate `<>` with `U0`. *Countermodel:* Constant literal token `t = "<>"` paired with `X = Unit` (`¬Nonempty (Ends Unit)`) vs `X = Bool` (`Nonempty (Ends Bool)`); no `String → Bool` classifier taking only `t` decides `Nonempty (Ends X)` for all `X`. All 9 layers (`literal inscription`, `bytes 3C 3E`, `supplied carrier`, `interpretation`, `two-ended occurrence`, `free involution`, `selected endpoint`, `executable bit`, `instruction`) are distinct. `OWE-05` stays **`OPEN`**.
- **MTC002 (`PROVED`):** Exact separation of structures A–H:
  - A (bare relation) $\subset$ B (irreflexive: `∅` on `{0}` satisfies B, fails C) $\subset$ C (`∃ a b, R a b`: `Prop` only!) $\leftarrow$ D (`(a,b,w : R a b)`: `Type` data; C $\not\Rightarrow$ D constructively without choice!).
  - E (symmetric irreflexive covering edge: every $x$ has a neighbor) $\leftarrow$ F (free involution: `{0,1,2,3}` with `0↔1, 2↔3` satisfies F, fails G!) $\leftarrow$ G (`U0`: single-orbit free involution) $\leftarrow$ H (pointed `U0`: adds $a:H$; G $\not\Rightarrow$ H equivariantly!).
  - `B` does **not** force `G` (`{(0,1)}` on `{0,1,2}` fails symmetry & coverage). `G` yields `E` constructively (`R x y ↔ y = swap x`) without choosing a pole, and yields `D` only after pointing (`G → H → D`). Thus precedence holds **only** relative to a declared map (forgetful vs. selection-requiring), never absolutely.
- **MTC003 (`PROVED`):** `Nonempty (Ends X)` (`Prop`) $\ne$ `Ends X` (`Type`). `DecidableEq X` splits cases *given* a point `a : X` (`Ends.ofLabel`), **never** selects `a` from `∃ a : X, P a` without `UniqueChoice` / `BinarySelection` / `Classical.choice`. Executable equivalence with `Bool` requires `(a : X) + DecidableEq X + one-orbit coverage`; equivariant canonical equivalence with `(Bool, not)` does **not** exist (`no_invariant_selection`).
- **MTC004 (`PROVED`):** See **MTC015** below for the complete finite + infinite transitive $G$-set theorem and `BS(1,2)` 2-to-1 countermodel! Multiple orbits: equivariant maps $G/H_1 \to G/H_2$ correspond to $h\in G$ with $H_1 \subseteq h H_2 h^{-1}$; non-injective equivariant endomorphisms exist on finite $G$-sets iff there exist two distinct orbits $O_1, O_2$ with $\mathrm{Stab}(x_1)\subseteq\mathrm{Stab}(x_2)$ (folding $O_1 \to O_2$!). For `U0` ($H=\{a,b\}$), adjoining a fixed point $r$ is the **unique** (up to equivariant iso) 3-state extension containing $H$ with a non-injective equivariant map (`T(x)=r`, `T²=T`), realized presentationally without naming $r$ separately by `M={[a,a],[b,b],[a,b]}`.
- **MTC005 (`PROVED`):** Histories `h0 = [D]` (0 events) and `h1 = [E, D]` (1 event) and `h2 = [E, D, D]` (2 events) share final state `D`. General observer-fiber criterion: a historical demand $d(\mathrm{hist})$ factors through final state iff constant on final-state fibers. *At least 1 event* needs initial condition $x_0 = E$; *exactly 1 event* fails even with $x_0=E$ (needs a non-absorbing counter/flag); *particular event / order* needs labeled/timestamped event log.
- **MTC006 (`DEFINED`):** Minimal typed computation tuple distinguishing all 10 roles:
  `CompSys := (State, Transf, Rule, Step : State → Rule → Option State, Exec, Hist, Sched, Obs : State → Y, Cost : Exec → Nat, Term : State → Bool)`.
  Rewriting, `TM0`, `OProg`, `SKI`, and `U1=(H,swap,e)` are distinct specializations; irreversibility is **not** required (reversible Toffoli/Fredkin compute universally with clean ancillas).
- **MTC007 (`PROVED`):** Separate alphabet, rule list, configuration set, length bound $L$, step bound $t$, resource bound, unbounded reach, and normal-form reach. Countermodel: `a → aa → b` fails at $L=1$, succeeds at $L=2$. Closed-region negative certificate (`closed_reach`: $\forall w\in S_L,\, \mathrm{succ}(w)\subseteq S_L$) lifts bounded failure to **unbounded** impossibility — exact analogue of CODA invariant obstruction. Reported `TM0`/UTM/halting Lean declarations (`GenesisCompTM`, `GenesisCompUniv`, `ExternalHosts.FixedInterpreter`) remain `REPORTED` (`OWE-56` explicitly imports unbounded blank supply).
- **MTC008 (`PROVED` / `CHECKED`):** Exact Rule 90 formula over $\mathbb{Z}$ verified via Lucas's theorem ($\binom{t}{j}\equiv 1\pmod 2 \iff (j \mathbin{\&} t)=j$, giving $2^{\operatorname{popcount}(t)}$ **distinct** offsets $i-t+2j$). **Adversary repair to `v0`/`v1` A3:** because all $2^{\operatorname{popcount}(t)}$ offsets are distinct on $\mathbb{Z}$, memoization **cannot** lower the query count — flipping any unqueried essential cell preserves the entire query transcript and flips the answer, proving $Q(t) = 2^{\operatorname{popcount}(t)}$ unconditionally for every exact deterministic cell-query predictor (`PROVED`!). *Cyclic collision warning (`CHECKED`):* on $\mathbb{Z}/4$ at $t=2$, $x_{i-2}\oplus x_{i+2}=0$ identically ($Q=0$, not $2$!). See **MTC016** for general $\mathbb{F}_p$-linear CA! Non-additivity (Rule 30/110) breaks the shortcut without proving general hardness.
- **MTC009 (`PROVED`):** Self-inverse linear-time bijection $\phi(x_1,\dots,x_n)=(x_1\oplus\dots\oplus x_n, x_2,\dots,x_n)$ separates parity query complexity **`1`** vs **`n`**, refuting unrestricted sublinear-shortcut invariance under poly-time faithful translations (`Conjecture 7.1` needs explicit `enc + shortcut + dec = o(target)` cost). Poly-time equivalence preserves `P`/`NP`/computability; fails to preserve exact query complexity, constant/sublinear access, exact step count, and amortized cost.
- **MTC010 (`PROVED` / `CHECKED`):** For finite $f:X\to Y$ with $X\ne\varnothing$, minimum auxiliary cardinality of injective $F:X\to Y\times S$ with $\pi_Y\circ F=f$ is $\min |S| = \max_{y\in Y}|f^{-1}(y)|$ (empty $X$: $|S|=0$ suffices, or $1$ if nonempty $S$ required; empty $Y$ forces empty $X$); binary width $\lceil \log_2 \max_y |f^{-1}(y)|\rceil$. For demand-relative retention $d:X\to D$, minimum $|S|$ is $\max_{y\in f(X)} |\{d(x):f(x)=y\}|$ (Paper 1 Prop. 3!). Permutation extension: see **MTC017**! Thermodynamic Landauer $k_B T \ln 2$ is **not** implied by finite fiber cardinality.
- **MTC011 (`PROVED` / `CHECKED`):** Commutative-monoid pushforward $(q_*w)(y)=\sum_{q(x)=y}w(x)$ satisfies $\mathrm{id}_*w=w$, $(r\circ q)_* = r_*\circ q_*$, and $\varphi_*\circ q_* = q_*\circ\varphi_*$ for every monoid hom $\varphi$. Exact no-cancellation condition: see **MTC018** (`zero-sum-free`). Smallest cancellation: `+1 + (-1) = 0` in $\mathbb{Z}$. Ordered non-commutative `List` filter breaks grouped composition (`[0,1,2] ≠ [0,2,1]`).
- **MTC012 (`DEFINED` / `PROVED`):** Finite involutive ring algebra suffices for exact gate matrices, adjoint/norm identities (`U†U = s·I`), Parseval scaling, and period-comb cancellation — **without** $\mathbb{C}$. Separate: (1) ring algebra, (2) involution, (3) normalization (`s^{-1/2}`), (4) positive probability (Born rule), (5) circuit composition, (6) measurement, (7) uniform poly-size families (`BQP`), (8) physical realization. Equalizing branch scale factors requires depth/ancilla padding when branches of differing scale interfere — a real operational cost if depths differ, pure bookkeeping when uniform (`2^k` global).
- **MTC013 (`PROVED` / `CHECKED`):** Weakest sufficient conditions for $F^\dagger F = N I$ ($F_{jk}=\zeta^{jk}$ over commutative involutive ring $R$): (i) $\zeta^* = \zeta^{-1}$ (unit with $\zeta^N=1$), and (ii) for every $0 < d < N$, $(1 - \zeta^d)$ is **left-cancellative (not a zero divisor)** in $R$ (so $(1-\zeta^d)S=0 \Rightarrow S=0$). Fails with zero divisors (**MTC022**, $\mathbb{Z}/15$!). Orthogonality $\ne$ invertibility (needs $N$ invertible in $R$!) $\ne$ normalized unitarity (needs $\sqrt{N}$!) $\ne$ $O(n^2)$-gate circuit synthesis $\ne$ classical $O(n^2)$ output enumeration ($\Omega(2^n)$ output size!). DeepMind vs. Omega 2-qubit order (`H1 CS H0 SWAP` vs `SWAP H0 CS H1`) both give `DFT_4` (`CHECKED`: `0/16`, `P=1`; omit SWAP `6/16, 1/4`; omit CS `4/16, 1/2`; conj CS `4/16, 0`).
- **MTC014 (`PROVED` / `CHECKED`):** Preserves switching normal form (`2^{|E|-|V|+c}` classes), frustration $= |E|-\mathrm{MaxCut}$ (`CHECKED` on `K4`, `C5`, `K23`), `Φ_1` dichotomy (`ℚ/ℤ` LP/TU vs `𝔽_2` NP-hard; `DER-12910` refutes naive torsion-free integrality on $\mathbb{RP}^2$!), and **reconciles clause/variable counts** (**MTC019**). `OWE-51` stays `OPEN`; Oct–Nov 2026 ETH reports stay `REPORTED / UNCHECKED`.

---

## E. New Exact Mathematical Theorems (`MTC015`–`MTC022`)

#### **MTC015 — Transitive $G$-Set Endomorphism Dichotomy & Infinite Countermodel (`PROVED` / `CHECKED`)**

Let a group $G$ act transitively on a nonempty set $X$ (isomorphic to left cosets $G/H$, $H=\mathrm{Stab}(x_0)$), and let $f:X\to X$ be $G$-equivariant.

1. *(Always surjective)* Even for **infinite** $X$, $f$ is surjective (pick $y = g\cdot f(x_0)$; then $f(g\cdot x_0) = y$).
2. *(Injectivity criterion)* Write $f(x_0)=h\cdot x_0$. Well-definedness holds iff $H\subseteq h H h^{-1}$, and $f$ is injective **iff** $h H h^{-1} = H$ ($h\in N_G(H)$).
3. *(Finite corollary)* If $X$ is finite, surjectivity forces injectivity, so **every** equivariant endomorphism of a finite transitive $G$-set is a bijection (subsuming `U0` as $|X|=2, G=\mathbb{Z}/2$!).
4. *(Infinite failure — `CHECKED` in exact `Fraction` arithmetic)* In the Baumslag–Solitar group $BS(1,2) = \mathbb{Z}[\tfrac12]\rtimes\langle 2\rangle$ with $(a,k)(b,l)=(a+2^k b, k+l)$, $H=\mathbb{Z}\times\{0\}$, $t=(0,1)$, the equivariant map $f(gH)=gt^{-1}H$ is well-defined and surjective yet **2-to-1**: $(0,0)H\ne(\tfrac12,0)H$ both map to $(0,-1)H$ (since $t^{-1}Ht = \tfrac12\mathbb{Z}\supsetneq \mathbb{Z}$).

#### **MTC016 — General $\mathbb{F}_p$-Additive CA Query Complexity Theorem (`PROVED` / `CHECKED`)**

For prime $p$, consider the 1D linear CA over $\mathbb{Z}$ given by $x_i(t+1) = (x_{i-1}(t)+x_{i+1}(t))\bmod p$. By Lucas's theorem mod $p$, writing $t = \sum_r d_r p^r$ ($0\le d_r < p$), the exact deterministic single-cell query complexity on arbitrary $\mathbb{Z}\to\mathbb{F}_p$ inputs is
$$Q_p(t) = \prod_r (d_r + 1).$$
At $p=2$ this recovers $2^{\operatorname{popcount}(t)}$; at $p=3, t=3=(10)_3$, $Q_3(3) = (1+1)(0+1) = 2$ (`CHECKED`: $x_3(3)=(x_0+x_6)\bmod 3$). Proof: every offset $i-t+2j$ with $\binom{t}{j}\not\equiv 0\pmod p$ is distinct and essential; flipping an unqueried one preserves transcript and alters output.

#### **MTC017 — Permutation-Extension Theorem for Finite Self-Maps (`PROVED` / `CHECKED`)**

For a finite self-map $f:X\to X$ and finite sink set $S$ with distinguished $s_0\in S$: there exists a **bijection** $\tilde{F}: X\times S \to X\times S$ satisfying $\pi_X(\tilde{F}(x,s_0))=f(x)$ for all $x\in X$ **if and only if** $|S| \ge \max_{y\in X} |f^{-1}(y)|$.
*Proof:* Necessity is **MTC010**. For sufficiency, place each fiber $f^{-1}(y)$ injectively into $\{y\}\times S$; the number of remaining domain slots is $|X|(|S|-1)$, equal to $\sum_{y\in X}(|S|-|f^{-1}(y)|)=|X|\cdot|S|-|X|$ remaining target slots, so any bijection between remainders completes $\tilde{F}$ (`CHECKED` on `f:4→4, max_fiber=3, 12 states`). *(For $f:X\to Y$ with $|X|\ne|Y|$, embed into a common carrier first.)*

#### **MTC018 — Zero-Sum-Free Monoid Cancellation Criterion (`PROVED`)**

For a commutative additive monoid $(M,+,0)$, the property *"for every finite $q:X\to Y$ and $w:X\to M$, $(q_*w)(y)=0 \iff \forall x\in q^{-1}(y),\, w(x)=0$"* holds **if and only if** $M$ is **zero-sum-free**: $\forall a,b\in M,\, a+b=0 \implies a=0\land b=0$.
*Proof:* ($\Leftarrow$) Induction on fiber list length. ($\Rightarrow$) Take $X=\{0,1\}, Y=\{*\}, w(0)=a, w(1)=b$; $a+b=0 \Rightarrow a=b=0$. $\square$

#### **MTC019 — Reconciliation of Degree-3 Signed-Sum `#SAT` Counts (`PROVED` / `CHECKED`)**

For a degree-$\le 3$ polynomial $p$ over $\mathbb{F}_2$ with $n$ variables, $m\ge 1$ monomials, and no constant term:

- **Width-4 (`z_1 := y_1`):** $n+2m-1$ vars, $\le 8m-3$ clauses.
- **Width-4 (`z_1 = y_1` via 2 clauses, `from_u0_to_computation_paper.md` §4.9 exact!):** $n+2m$ vars, $\le 8m-1$ clauses.
- **Width-4 (`z_0 = 0` + $m$ XORs, `p_vs_np_and_eth_from_genesis.md` Prop. 5.1 check):** yields $\le 8m+1$ clauses, **requiring $n+2m+1$ vars** (Prop. 5.1 wrote $n+2m$, off by 1 var for that encoding!).
- **Width-3 (§4.9 exact!):** splitting *every* one of the $\le 8m-1$ width-4 clauses adds $8m-1$ fresh vars and multiplies clause count by $4$, yielding **$n+10m-1$ vars and $\le 32m-4$ clauses** (tighter: splitting only the $\le m$ clauses that actually have width 4 gives $n+3m$ vars and $\le 11m-1$ clauses!).

#### **MTC020 — Causal-DAG Compression Information-Loss Theorem (`PROVED`)**

Let $\mathrm{EvDag}: \mathrm{MPath}(M,s,t)\to \mathrm{CausalDAG}$ quotient sequential traces by Mazurkiewicz commutations of disjoint steps. Exact recovery holds for **endpoint**, **length**, and **event-label multiplicity** (all invariant under `HistoryEqv`); **global execution order** of independent events and **schedule foliation count** are strictly lost (e.g., `swap2Sys` collapses 2 schedules to 1 class; `12012012` collapses 6 to 1). For length-changing rules (`ab→c, d→e` on `abd`), static occurrence indices fail to commute (`pos 2 → pos 1`); causal lifting requires explicit residual-redex transport.

#### **MTC021 — Model-Relative `PEqualsNP` Non-Equivalence (`PROVED`)**

The predicate `PolyTimeClasses.PEqualsNP M pair` is **not** equivalent to standard Turing-machine $\mathsf{P}=\mathsf{NP}$ (`OWE-51`): varying `M` between `fnModel` (all host functions), `oModel diagOracle`, and `StandardTapeClasses.model` (`DER-16233`) gives `True`, `False`, and `OPEN` respectively. Only the instantiation at `StandardTapeClasses.model` (or a poly-time equivalent model) expresses the Clay problem.

#### **MTC022 — Zero-Divisor Obstruction to Finite Fourier Orthogonality (`PROVED` / `CHECKED`)**

The algebraic condition $\zeta^N = 1$ with $\zeta^d \ne 1$ for $0 < d < N$ is **insufficient** for $F^\dagger F = N I$ over rings with zero divisors. In $R=\mathbb{Z}/15$ with involution $\zeta^* = \zeta^{-1}$ ($2^{-1}\equiv 8\pmod{15}$), $N=4$, $\zeta=2$ satisfies $2^4\equiv 1$, $2^2=4\not\equiv 1$, yet $(F^\dagger F)_{0,2}=\sum_{j=0}^3 4^j \equiv 10 \not\equiv 0\pmod{15}$ because $1-4=-3$ is a zero divisor. Replacing $\mathbb{Z}/15$ with the field $\mathbb{F}_5$ restores $F^\dagger F = 4I$ (`CHECKED`).

---

## F. Key Finite Countermodels (Verified in Python)

1. `Unit` vs. `Bool` under literal token `"<>"` (**MTC001**).
2. `{(0,1)}` on `{0,1,2}` (irreflexive, not symmetric/U0) & `{0,1,2,3}` with `0↔1, 2↔3` (free involution, 2 orbits) (**MTC002**).
3. `BS(1,2)` left-coset space: infinite transitive $G$-set with 2-to-1 equivariant map (**MTC015**).
4. Histories `[D]`, `[E,D]`, `[E,D,D]` sharing terminal state `D` (**MTC005**).
5. `a → aa → b` under length bound $L=1$ vs $L=2$ (**MTC007**).
6. Rule 90 on $\mathbb{Z}/4$ at $t=2$: vanishes identically ($Q=0\ne 2$) (**MTC008**).
7. Self-inverse parity bijection `(x₁⊕⋯⊕xₙ, x₂, …, xₙ)`: query cost `1` vs `n` (**MTC009**).
8. `(+1) + (-1) = 0` in $\mathbb{Z}$ and `[0,1,2] ≠ [0,2,1]` in ordered `List` pushforward (**MTC011**).
9. `Z/15`, $N=4$, $\zeta=2$: $(F^\dagger F)_{0,2}=10\ne 0$ (**MTC022**).
10. Length-changing rewrite shift (`ab→c` moves `d` from index 2 to 1) & same-endpoint disjoint paths `[r1,r3]` vs `[r2,r4]` (**MTC020**).
11. Unattached-source/WDE countermodels (`REPORTED`): `fanoBreachedLinear14Nat` (`halfCount=1`), `or2Formula` (3 models unpinned), `swap2Sys` (2 vs 1), `signed_addition_breaks_shadow`, `qft3_without_ct_ne_dft`.

---

## G & H. Minimal Candidate Generating Family & Derivation Map

Rather than 15 disconnected theories, **8 genuine generators** reconstruct the bulk of the retained programme via real theorem transfers (not merely shared type signatures):

| Gen | Shared Mathematical Structure | Results Reconstructed via Actual Theorem Transfer |
| --- | --- | --- |
| **G1** | **Fiber Factorization & Observer-Fiber Obstruction** ($\exists g, g\circ p = d \iff \ker p \subseteq \ker d$) | `MTC001` (token underdetermination), `MTC005` (terminal state $\not\Rightarrow$ history), `MTC008`/`MTC016` (Rule 90 / $\mathbb{F}_p$ query lower bound via flipped unqueried cell!), `MTC009` (parity query separation), `AUTHF` factorization barrier (`self_receipt_splits_validity`), `DER-44985` second-end erasure. |
| **G2** | **Equivariant Symmetry & Action Endomorphisms** ($f\circ g = g\circ f$) | `U0` non-selection (`no_invariant_selection`), `U0` 2-state reversibility, **MTC015** finite transitive invertibility + `BS(1,2)` criterion, `fugu` 3-state minimal extension, `DER-44985` 3-target equivariant sections, `Prop 4.1` characters of $S_n$. |
| **G3** | **Finite Transition Systems & Closed-Region Invariants** | `COMP-C3` 3-valued verdict & unbounded-vs-bounded lift, `COMP-C5`/`C6` `TM0` simulation, `Multiway` commutation, `MTC006` computation interface, `QCV` queue/concat recurrences. |
| **G4** | **Injective / Reversible Dilation** ($\min | S | = \max_y | f^{-1}(y) | $) | `DER-183` reversible embedding, `DER-184` fixed-width coding, `CombinatorAndReversibleBasis` $2^k\le s$ & exact `maxFiber`, **MTC017** permutation extension, Paper 1 Prop. 3 side-information bits! |
| **G5** | **Commutative-Monoid Boundary Pushforward** (`q_* w` + zero-sum-free criterion **MTC018**) | `NP` (`Bool ∨`), `#P` (`Nat +`), `DER-44988` Boolean Shadow (`sigmaNat`), `DER-44980`/`12901` sign cancellation (`Int`), `QuantumCircuitBridge`/`CyclotomicQFT` (`GI`/`Z[ζ_8]`), `BoundaryProjectionBridge` schedule vs class count, `§4.9` octonion $2X=R+C$. |
| **G6** | **Finite Cyclic / Cyclotomic Orthogonality** (`prim_cancel` + `geom_telescope`) | `CyclotomicQFT` (`n=1,2,3` & arbitrary-$N$ `DFT`, Parseval, Shor period comb), `CheapPhases` `Z[ζ_8]`, **MTC022** zero-divisor boundary. |
| **G7** | **Signed-Graph / Cochain Balance & Duality** | `TagColouring` (`b=1` vs `b≥2`), `SignedGraphBalance`, switching normal form (`2^{ | E | - | V | +c}`), frustration $= | E | -\mathrm{MaxCut}$, `Φ_1` LP/torsion dichotomy, `DER-44977` 1-bit erasure threshold. |
| **G8** | **Resource-Relative Simulation & Diagonalization** | `DER-191`/`16233` `P`/`NP` transport, `IrreducibilityAndHierarchy` clocked separation, `AlgebrizationQueryEvasion` Lemma 4.3, `DER-44987` two-sided `OracleTapeBGS`, `DER-44981` cost-model independence, `COMP-C7` halting undecidability. |

*Non-compressible residuals (require dedicated extra axioms):* `OWE-56` (unbounded supply), Born-rule probability/Hilbert normalization, physical Landauer $k_B T \ln 2$, and `OWE-05` mark-to-carrier admission license.

---

## I. Dependency-Ordered Lean Extraction Plan (All `OPEN` / External Refs `REPORTED`)

1. **Layer 0 — Core Constructive Lean (zero Mathlib, zero `Classical.choice`):**
   - `MTC001` (`Unit`/`Bool` underdetermination), `MTC002` (A–H relations & maps), `MTC003` (`Nonempty` vs `Ends`), `G1` (`no_factor_of_collision`), `G4` (`min_sink_lower_bound`, `perm_ext_iff`), `G5` (`pushforward_comp`, `zero_sum_free_iff_no_cancel`, `ordered_list_noncomm`), `G6` (`CyclotomicRing` + `DFT` orthogonality).
   - *Reuse existing reported core:* `PrimitiveDifference`, `UCode`/`WCodeSuccession`, `BooleFromDifference`, `BinaryCoding`, `WordRewriting`, `TuringRewriting`, `StandardTapeClasses`, `DER-44977`–`44992`, `FromU0ToComputation.*` (audit & register the 6 unregistered `fm/lean/Math/Computation/*.lean` files first!).
2. **Layer 1 — Executable Finite Definitions & Exact Witnesses:**
   - `MTC015` 3-state `M` classification + `BS(1,2)` rational witness, `MTC016` Rule 90 / $\mathbb{F}_3$ Lucas checks, `MTC019` clause-count verification, `MTC022` `Z/15` vs `F_5`, `input_file_10.md` 2-qubit QFT 4-row control table.
3. **Layer 2 — Classical / Mathlib-Dependent (Quarantined in `ExternalHosts`):**
   - `Partrec`/`TM2→TM1→TM0` (`FixedInterpreter`, `KleeneEvaluation`), `Equiv.Perm.eq_sign_of_surjective_hom`, general `Fintype` transitive `G`-set bijection, general Cook–Levin / Karp / Khachiyan LP strong duality, complex `U(d)` trace-distance supremum (`QcEntropySink`).
4. **Layer 3 — Open Formalization Obligations (`OPEN`):**
   - Omega↔DeepMind Lean 4.33/4.35 QFT bridge (`input_file_10.md`), length-changing residual-redex causal-DAG transport, general-$n$ recursive QFT gate synthesis, `CModel`↔`StandardTapeClasses` cost bridge, `OWE-51`, `OWE-05`, `Conj 4.5`, `Conj 7.1`.

---

## J. Core Lean 4 Definitions and Proofs — **UNCOMPILED**

*(Pure Lean 4 core — zero Mathlib, zero `sorry`, zero `admit`, zero new axioms, zero Boolean verification flags. **STATUS: `OPEN` / UNCOMPILED** — syntax-reviewed by hand only, NOT compiled!)*

```lean
-- STATUS: UNCOMPILED (Pure Core Lean 4; no Mathlib; no sorry/admit/new axioms)
namespace MarkToComputationCore

-- 1. MTC001: No String -> Bool classifier depending only on "<>" decides Ends inhabitation
structure Ends (X : Type) where
  swap : X → X
  involutive : ∀ x, swap (swap x) = x
  free : ∀ x, swap x ≠ x
  oneOrbit : ∃ a, ∀ x, x = a ∨ x = swap a

theorem inscription_underdetermines_ends :
    ¬ ∃ classify : String → Bool,
        ∀ (X : Type), (classify "<>" = true ↔ Nonempty (Ends X)) := by
  rintro ⟨classify, h⟩
  have hUnit : classify "<>" = true ↔ Nonempty (Ends Unit) := h Unit
  have hBool : classify "<>" = true ↔ Nonempty (Ends Bool) := h Bool
  have eBool : Ends Bool :=
    { swap := Bool.not
      involutive := by intro b; cases b <;> rfl
      free := by intro b; cases b <;> decide
      oneOrbit := ⟨false, by intro b; cases b <;> simp⟩ }
  have hTrue : classify "<>" = true := hBool.mpr ⟨eBool⟩
  rcases hUnit.mp hTrue with ⟨eUnit⟩
  exact eUnit.free () (Subsingleton.elim _ _)

-- 2. G1: Universal Fiber Factorization Barrier (MTC005, MTC008, MTC009, AUTHF)
theorem no_factor_of_collision {X P D : Type}
    (p : X → P) (d : X → D) {x y : X}
    (hp : p x = p y) (hd : d x ≠ d y) :
    ¬ ∃ g : P → D, ∀ z, g (p z) = d z := by
  rintro ⟨g, hg⟩
  have : d x = d y := by rw [← hg x, ← hg y, hp]
  exact hd this

-- 3. MTC015: Every equivariant endomorphism of ANY transitive G-set is surjective
theorem transitive_equivariant_surjective {G X : Type}
    (act : G → X → X)
    (htrans : ∀ x y : X, ∃ g : G, act g x = y)
    (f : X → X)
    (heq : ∀ g x, f (act g x) = act g (f x))
    (x0 : X) :
    ∀ y : X, ∃ x : X, f x = y := by
  intro y
  rcases htrans (f x0) y with ⟨g, hg⟩
  refine ⟨act g x0, ?_⟩
  rw [heq, hg]

-- 4. G5 / MTC018: Commutative additive monoid & zero-sum-free no-cancellation iff
structure CommAddMonoid (M : Type) where
  zero : M
  add : M → M → M
  add_zero : ∀ a, add a zero = a
  zero_add : ∀ a, add zero a = a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a

def ZeroSumFree {M : Type} (cm : CommAddMonoid M) : Prop :=
  ∀ a b : M, cm.add a b = cm.zero → a = cm.zero ∧ b = cm.zero

def listSum {M : Type} (cm : CommAddMonoid M) : List M → M
  | [] => cm.zero
  | x :: xs => cm.add x (listSum cm xs)

theorem zeroSumFree_iff_listSum_zero {M : Type} (cm : CommAddMonoid M) :
    ZeroSumFree cm ↔
      ∀ xs : List M, listSum cm xs = cm.zero ↔ ∀ x ∈ xs, x = cm.zero := by
  constructor
  · intro hz xs
    induction xs with
    | nil => simp [listSum]
    | cons a as ih =>
      constructor
      · intro h
        rcases hz a (listSum cm as) h with ⟨ha, has⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hxa => exact hxa.symm ▸ ha
        | inr hxin => exact (ih.mp has) x hxin
      · intro hall
        have ha : a = cm.zero := hall a (List.mem_cons_self ..)
        have has : listSum cm as = cm.zero :=
          ih.mpr (fun x hx => hall x (List.mem_cons_of_mem a hx))
        simp [listSum, ha, has, cm.add_zero]
  · intro hall a b hab
    have h := (hall [a, b]).mp (by simpa [listSum, cm.add_zero] using hab)
    exact ⟨h a (by simp), h b (by simp)⟩

-- 5. MTC011: Smallest cancellation counterexample in Int
def intAddMonoid : CommAddMonoid Int where
  zero := 0
  add := (· + ·)
  add_zero := Int.add_zero
  zero_add := Int.zero_add
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm

theorem int_not_zeroSumFree : ¬ ZeroSumFree intAddMonoid := by
  intro h
  have h1 : (1 : Int) = 0 := (h 1 (-1) (by decide)).1
  exact (by decide : (1 : Int) ≠ 0) h1

end MarkToComputationCore
```

---

## K. Updated Antibody Register

*(All 17 mandated antibodies + 6 newly discovered during Consolidation 001)*

1. Inscription is not interpretation (`MTC001`).
2. Existence (`Prop`) is not executable data (`Type`) (`MTC003`).
3. Decidable equality is not selection (`MTC003`).
4. Symmetry-preserving extension is not symmetry breaking (`MTC004`).
5. A transition is not an execution (`MTC006`).
6. A final state is not a complete historical record (`MTC005`).
7. Bounded failure is not unbounded impossibility (`MTC007`).
8. Search upper bound is not algorithm-independent lower bound (`MTC007`).
9. Polynomial equivalence is not fine-grained cost equivalence (`MTC009`).
10. Nonlinearity is not hardness (`MTC008`).
11. Signed cancellation is not sufficient for quantum mechanics (`MTC012`).
12. Scaled unitarity is not normalized unitarity (`MTC012`).
13. Matrix orthogonality is not circuit synthesis (`MTC013`).
14. Finite test coverage is not universal proof.
15. Kernel acceptance is not semantic equivalence to an external mathematical problem (`MTC021`).
16. Repository metadata is not proof.
17. Shared terminology is not theorem transfer.
18. **[NEW]** *Unqualified primitive precedence* — never assert `X` precedes `Y` without naming the forgetful/selection map (**MTC002**).
19. **[NEW]** *Finite-to-infinite group action extrapolation* — transitive $\implies$ injective holds for finite $G$-sets, fails on infinite `BS(1,2)` (**MTC015**).
20. **[NEW]** *Infinite-line-to-cyclic-ring CA transfer* — distinct offsets on $\mathbb{Z}$ collide & cancel on $\mathbb{Z}/N$ (**MTC008**).
21. **[NEW]** *Primitive root without non-zero-divisor check* — $\zeta^d\ne 1$ fails $F^\dagger F=NI$ over rings with zero divisors like $\mathbb{Z}/15$ (**MTC022**).
22. **[NEW]** *Counting-reduction clause/var drift* — verify exact `z_1` encoding before quoting `8m±1` / `n+2m±1` bounds (**MTC019**).
23. **[NEW]** *HTML-stripped math & silent consolidation drop* — audit diffs between review versions (`v0` dropped in `v1`!) and raw source before consolidating (`§B`).

---

## L. Updated Open-Obligation Register

| ID | Obligation | Reconciled Status | Conflict / Note |
| --- | --- | --- | --- |
| `OWE-05` | License from literal mark `<>` to `U0` / two-ended carrier | **`OPEN`** | Unclosed in `u0_to_a_bit.md`; never close by definition |
| `OWE-51` | Standard Turing-machine $\mathsf{P}$ vs. $\mathsf{NP}$ | **`OPEN`** | Separate from `PolyTimeClasses.PEqualsNP` (**MTC021**) |
| `OWE-52`, `OWE-53`, `OWE-54`, `OWE-55`, `OWE-57`, `OWE-62`, `OWE-63` | Cook–Levin, Karp, TM cost model, interpreter, `StandardTapeClasses` | `REPORTED` (`DISCHARGED` in DAG, lagging in `atlas_claim_ledger.md`!) | Reconcile lagging ledger; `ExternalHosts` uses `Classical.choice` |
| `OWE-56` | Unbounded fresh-mark / blank-tape supply | `ASSUMED` (`SUPPLIED_HOST_TERMS`) | Not endogenously derived |
| `OWE-58` / `Conj 4.5` | $\Phi_1$ over $\mathbb{Z}/p$ ($p>2$) & torsion 2-complexes | **`OPEN`** (partial `DER-12910`/`16208`) | `rp2_torsion_q_vs_z_gap` refutes naive integrality |
| `OWE-59`, `OWE-60`, `OWE-61` | Real Shannon entropy, uniform `BQP`, complex $U(d)$ trace decay | **`OPEN`** (finite rational slices `REPORTED`) | Beyond discrete finite algebra |
| `OWE-4264` | Authorization-incompleteness DAG custody packet | **`OPEN`** | `32/32` Rust + Lean 4.35 replay `REPORTED` |
| `Conj 7.1` | Quantitative presentation invariance of $o(t)$ shortcuts | **`OPEN`** | Needs explicit `enc + shortcut + dec = o(target)` (**MTC009**) |
| `TFQ-2616`, `TFQ-2617` | Scalable fault-tolerance threshold; `NP` vs `BQP` | **`OPEN`** | — |
| `IMG-02`, `IMG-09` | Infinite Ruliad causal geometry; physical Landauer $k_B T \ln 2$ | **`OPEN`** | Beyond finite discrete bounds |
| **NEW-MTC-1** | Omega↔DeepMind Lean 4.33/4.35 2-qubit QFT bridge + general-$n$ synthesis | **`OPEN`** | `input_file_10.md` blueprint verified at arithmetic level |
| **NEW-MTC-2** | Residual-redex causal-DAG formalization for length-changing rewriting | **`OPEN`** | Missing from `MultiwayCausalInvariance` (**MTC020**) |
| **NEW-MTC-3** | Non-read-once scalar `SupportDeriv`/`CountDeriv` UNSAT expander bounds | **`OPEN`** | Next test flagged in `WDE` v0.6 |

---

## M. Document Retirement Ledger (No Files Deleted)

| File | Unique Math / Provenance | Destination (`mark_to_computation.md` / Lean) | Safe to Retire? | Disposition |
| --- | --- | --- | --- | --- |
| `input_file_11.md` | None (exact SHA-256 duplicate of `input_file_9.md`) | `input_file_9.md` | Yes (after Round 005) | **`RETIRE`** |
| `input_file_8.md` | Kimi §2–3 (`U1`, 4-map class, `E(a)=E(b)=r`) | Ch. 02 + Lean (`U0` extension) | Not yet (absorb Kimi) | **`ABSORB`** |
| `input_file_15.md` | `M={[a,a],[b,b],[a,b]}`, `E→D→D`, $x_0=E$ caveat | Ch. 02–03 + Lean (**MTC004/005**) | Not yet (absorb first) | **`GENERALIZE`** |
| `input_file_20.md` | All `<>→Bit` breaks, `OWE-05` anchor, `der_9148/9149` | Ch. 00 + Lean (**MTC001**) | No — primary anchor | **`KEEP`** |
| `input_file_12.md` | `no_invariant_selection`, `D2`/`S2` apartness refs | Ch. 01 (**MTC002/003**) | Not yet | **`CORRECT`** |
| `input_file_9.md` | `COMP-C1`–`C8`, `QCV-*`, `AUTHF-*`, `DirectTM`/`TokenCode` | Ch. 03, 06, 10, 11 | No — primary proofs | **`ABSORB`** |
| `input_file_13.md` | Concise `P/NP/BQP` scoping | Ch. 07, 10, 11 | Not yet | **`ABSORB`** |
| `input_file_17.md` | `Prop 3.1/4.1/4.3/5.1*/6.1`, switching, `Φ_1`, `Conj 4.5/7.1` | Ch. 07, 08, 09 (**MTC019**) | No — fix `Prop 5.1` first | **`CORRECT`** |
| `input_file_14.md` | `UCode`, `Multiway`, `Rule90`, `AIT`, `SKI`, `QFT`, `§4.9` crossing | Ch. 03–10 (**MTC019/020**) | No — primary corpus (`<>`=`U0` fix!) | **`CORRECT`** |
| `input_file_23.md` | `DER-44977`–`44992` (`Fano`, `AG(2,3)`, `BGS`, `Shadow`, `RVW`, `Sparse#P`) | Ch. 05, 07, 09, 10 | No — primary corpus | **`KEEP`** |
| `input_file_10.md` | DeepMind↔Omega QFT bridge & `777`-path register plan | Ch. 10 + editorial manifest | Not yet | **`ABSORB`** |
| `input_file_7.md` | Framing + Chalmers touchpoints (`QSqrt2I`, `EighthTurn`) | Ch. 10–11 provenance | After Ch. 10 check | **`ARCHIVE`** |
| `input_file_16.md` | 3 critique questions (scale-padding, Rule 30, Chalmers depth) | Ch. 08, 10 | After extraction | **`ARCHIVE`** |
| `input_file_18.md` | External Lean/Rust provenance & licenses | Provenance appendix only | Archive outside narrative | **`ARCHIVE`** |
| `input_file_19.md` | `2026-11-23` negative Perplexity search receipt | Provenance appendix only | Archive outside narrative | **`ARCHIVE`** |
| `input_file_21.md` | `v0_review.md` editorial synthesis | Absorbed into Ch. 00–11 | Not yet (retains §2.3/§2.4!) | **`ABSORB`** |
| `input_file_22.md` | `v1_review.md` editorial synthesis | Rewrite skeleton + Ch. 00–11 | Not yet | **`CORRECT`** |
| `input_file_6.txt` | Consolidation 001 mandate | Process record | After Round 005 | **`QUARANTINE`** |

---

## N. Proposed 12-Chapter Structure for `mark_to_computation.md`

- **00.** Inscription and Admission (`MTC001`, `OWE-05`, `Unit`/`Bool` underdetermination)
- **01.** Primitive Difference (`MTC002`–`003`, A–H lattice, `Prop` vs `Type`)
- **02.** Symmetry and Equivariant Transformation (`MTC004`/`015`, finite transitive theorem, `BS(1,2)`, 3-state `M`, `U1`)
- **03.** Computation, Transition, and Historical Records (`MTC005`–`006`, 10-role tuple, `E→D→D` latch, `UCode`/`WCode`)
- **04.** Composition, Commutation, and Causality (`MTC020`, `Multiway`, residual-redex gap, `HistoryClass` vs schedule)
- **05.** Forgetting, Erasure, and Reversible Dilation (`MTC010`/`017`, `maxFiber`, permutation extension, `DER-44977`–`44979`)
- **06.** Computational Supply and Reachability (`MTC007`, 3-valued verdict, closed-region certificate, `TM0`/UTM, `OWE-56`)
- **07.** Complexity, Encodings, and Presentation Transport (`MTC009`/`021`, `StandardTapeClasses`, `OracleTapeBGS`, `AlgebrizationQueryEvasion`)
- **08.** Prediction, Shortcuts, and Irreducibility (`MTC008`/`016`, `Rule 90` & $\mathbb{F}_p$ query lower bounds, `DTIME`, `AIT`, `expanderG` vs `2^{c(G)}`)
- **09.** Signed Computation and Obstruction Optimization (`MTC011`/`014`/`018`/`019`, pushforward, `zero-sum-free`, switching, frustration=`|E|-MaxCut`, `Φ_1`, `Sparse#P`, `2X=R+C`)
- **10.** Finite Quantum Algebra and Fourier Synthesis (`MTC012`/`013`/`022`, `CyclotomicRing`, `Z/15` boundary, DeepMind 2-qubit bridge, `QCV`/Bloch)
- **11.** Consolidated Limits, Authorization, and Obligations (`AUTHF-*`, `OWE-05`, `OWE-51`, `OWE-4264`, `Conj 4.5`/`7.1`, `REPORTED` ETH quarantine)

---

## O. Five Most Important Unresolved Mathematical Questions

1. **Non-read-once signed vs. nonnegative refutation separation (`NEW-MTC-3`):** Do UNSAT high-treewidth / expander assemblies force super-polynomial size on non-read-once scalar `SupportDeriv`/`CountDeriv` refutations while admitting polynomial-size signed (`ℤ`) or `𝔽_2` cancellation refutations?
2. **Minimum cost of making `U0` computable without exogenous supply (`OWE-05` + `OWE-56`):** Can an internal, finite-growth rule produce fresh distinguishable marks under a closed resource discipline without importing an unbounded blank oracle?
3. **Residual-redex causal-DAG equivalence for length-changing rewriting (`NEW-MTC-2`):** What exact minimal position-transport structure lifts `HistoryEqv` from fixed-length permutations to general semi-Thue systems?
4. **Sharp $\Phi_1$ coefficient boundary (`OWE-58` / `Conj 4.5`):** Where precisely between ordered `ℤ/ℚ` and unordered `𝔽_2` does exact $\Phi_1$ cross from `P` to `NP`-hard on arbitrary 2-complexes (all primes $p>2$)?
5. **Exact presentation-transport invariant for sublinear shortcuts (`Conj 7.1` / `MTC009`):** What exact bidirectional cost-and-access equivalence preserves `Q(t)` and $o(t)$ simulation shortcuts across encodings?

---

## P. Single Strongest Next Research Question

**For a fixed finite-presentation obstruction $(p:X\to P,\, d:X\to D)$ with non-empty colliding fiber, what exact algebraic invariant of the *weight monoid* $M$ and *projection map* $q$ governs the minimum dilation, witness-bit retention, or cancellation structure required to recover $d$ at sub-exponential cost—unifying `DER-44977` (1-bit erasure), `MTC010` (`maxFiber`), `MTC018` (`zero-sum-free`), and `MTC008`/`MTC016` (query complexity) into a single priced-extension theorem?**
