# Research — Projection Obstruction & Progressive TOE Derivation

## Prompts

### Prompt 1 — OP-3.5 & OP-06: Close OP-05 and Original Stationary (R,S,W) Problem

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context. Keep formal proofs, countermodels, finite checks, and open obligations separated. Do not use hype verbs.

Solve:

1. **OP-3.5 — Close OP-05:**
   - State the exact status of the general joint gravitational–quantum obstruction (`NOT DERIVED` unless a new proof is given).
   - State the exact membership conditions for $\mathcal J_Q$ and $\mathcal J_{\rm NS}$ and verify the bounded compatibility theorem from the context.
   - Verify why the PR table is the smallest counterexample when only no-signaling is demanded.
   - Distinguish tidal-label residuals obstructing $\mathcal J_0$ / $\mathcal J_\delta$ from backreaction or quantized geometry.

2. **OP-06 — Restore and close the original stationary $(R,S,W)$ problem:**
   - For finite directed graphs of maps $F_{ij}(x)=R_{ij}x+b_{ij}$ with $R_{ij}=a_j/a_i$, state necessary and sufficient conditions for an original $(R,S,W)$ realization (origin gauge, slope holonomy, relay order, quadratic-signature demands).
   - Give a finite realization algorithm returning $(a_i,S_{ij},W_{ij})$, the complete gauge group, quadratic signature, or a minimal failure certificate.
   - Provide exact finite examples covering: (a) a complete graph, (b) an incomplete four-cycle, (c) $R_{ij}R_{jk}R_{ki}\ne 1$, (d) a hidden-null quadratic obstruction, and (e) a relay-order violation. Do not accept the width-based $(R,S,W)$ substitution.

---

### Prompt 2 — OP-07: Minimal Directional Record Separating Inertial and Twirled Trajectories

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-07 — Minimal directional record separating inertial and twirled trajectories**:

- Exact question: What smallest camera/bearing record distinguishes the inertial realization of OP-02 from its twirled noninertial interpolation with identical $r(t)$ and $\tau(t)$?
- Desired theorem or counterexample: A finite directional certificate or a proof that only a particular class of continuous bearing data suffices.
- Acceptance criterion: Give an explicit bearing sequence $\widehat{\mathbf n}_\theta(s(t))$ contrasted with the inertial bearing, exact sampling points, and a proof that all four scalar channels remain unchanged. Use the corrected acceleration formula from the context.

---

### Prompt 3 — OP-08: Minimum-Cardinality Real / Complex / GPT Discrimination

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-08 — Minimum-cardinality real/complex/GPT discrimination experiment**:

- Exact question: What is the smallest total number of preparation, measurement, and composition procedures needed to distinguish rebit, complex-qubit, and general no-signaling realizations?
- Prerequisites: OP-04, the three-MUB table, and the states $\rho_0,\rho_1$ witnessing failure of real-quantum local tomography.
- Acceptance criterion: Provide minimum procedure counts for each separation with explicit finite tables and realizations or impossibility proofs. Supply separate certificates for local two-level geometry and for composition. State explicitly that local tomography alone does not force complex quantum mechanics.

---

### Prompt 4 — OP-09: Calibration-Invariant Residual for Tidal-Tagged Coherent Trials

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-09 — Calibration-invariant residual for tidal-tagged coherent trials**:

- Exact question: Which residual computed from at least three tidal preparations is invariant under admitted phase and tidal-label reparametrizations and identifies cross-dependence within a stated bounded-drift class?
- Prerequisites: OP-05, calibrated $\phi_\pi^{\rm corr}$, and the exact $\mathcal J_0/\mathcal J_\delta$ obstructions.
- Acceptance criterion: Give an explicit formula, its transformation law, an identifiability theorem, and exact models showing when drift can and cannot be excluded. Keep unbounded drift as an explicit countermodel to mechanism identification.

---

### Prompt 5 — OP-10: One-Loop Transport / Phase Joint Discriminator

Context: experiments/012_gr_sr_gm_bell_aleph_one/paper.md
Models: OR-NEMOTRON-ULTRA, NEMOTRON-ULTRA, OR-FLINT
Chain: false

**AuthorityEffect:** None. Work strictly from the attached `paper.md` context.

Solve **OP-10 — One-loop transport/phase joint discriminator**:

- Exact question: On one closed two-path loop, what is the smallest joint record consisting of a transported-direction mismatch and a coherent-phase table that distinguishes metric transport from fixed flat transport and from arbitrary channel drift?
- Prerequisites: OP-03's holonomy criterion and OP-05's calibrated phase records.
- Acceptance criterion: One explicit loop with $K_{\alpha\beta}\ne I$, fixed quantum channel, and exact phase predictions, together with the flat fixed-transport and adjustable-transport alternatives. State explicitly whether anything beyond kinematic compatibility—and in particular backreaction—has been identified.

---

### Prompt 6 — Cross-Document Audit & Obstruction Synthesis

Context: experiments/012_gr_sr_gm_bell_aleph_one/docs/historical_archive_KEEP/projection_obstruction_research_v003.md, experiments/012_gr_sr_gm_bell_aleph_one/docs/historical_archive_KEEP/two_ships_one_comparison_v000.md
Models: OR-NEMOTRON-ULTRA, OR-FLINT
Chain: true

**AuthorityEffect:** None. Compare the prior stage outputs (Prompts 1–5) against `projection_obstruction_research_v003.md` (SR/GR audited closure, $L^1 \to L^2$ lifts) and `two_ships_one_comparison_v000.md` (unequal histories, CHSH, nonnegative weights & square roots, order-dependent operations).

Deliver:

1. A reconciliation table identifying every claim that agrees, conflicts, or remains unproved across the documents and prior stage outputs.
2. The smallest set of independent mathematical obstructions shared by: (a) SR/GR metric reconstruction, (b) non-splitting / holonomy transport, (c) Bell/CHSH contextuality and $L^1 \to L^2$ lifts, and (d) order-dependent construction histories.
3. Exact countermodels for every conflation found (e.g., curvature vs adjustable flat transport, local tomography vs $\mathbb C$-QM, kinematic compatibility vs backreaction).

---

### Prompt 7 — Candidate Unified Framework ("TOE") Stress-Test & Missing Bridges

Models: KIMI-PRO, OR-DEEPSEEK-1214, OR-DEEPSEEK-1017, OR-HY4-FLASH
Chain: true

**AuthorityEffect:** None. Use all prior stage outputs (Prompts 1–6). Do **not** produce a philosophical essay or hype. Note: if Stage 6 cites `L(s) = 9/8 s + 15/8 sqrt(s^2+16)`, reject it — the centered round-trip delay in `paper.md` is symmetric `L(m) = 2 sqrt(v^2 m^2 + b^2)` (conflation with directed `F(e)`). Also use normalized origin gauge `u_i = h_i / a_i` (`b_{ij}' = b_{ij} + a_j (u_j - u_i)`).

Attempt to construct the tightest defensible mathematical unification linking the Two Ships / Projection Obstruction results into a candidate framework for physics, AND attack it relentlessly:

1. **Exact unified schema:** State the minimum admitted commitments, carriers, comparison relations, and obstruction classes needed to house SR, GR transport, Bell/CHSH contextuality, and order-dependent histories in one structure.
2. **Four-level separation (mandatory):** For every physical ingredient (duration, geometry/metric, gravity/curvature, Lorentz signature, complex Hilbert space, Born rule, entanglement/contextuality, backreaction, constants $c, \hbar, G$), classify separately whether it is:
   - (1) represented mathematically,
   - (2) derived structurally from stated axioms,
   - (3) a testable physical prediction not inserted as an assumption, or
   - (4) empirically established law.
3. **Hostile countermodels:** Construct the smallest countermodel that breaks each proposed unification step (including flat adjustable-transport equivalence, PR-box / Tsirelson gap, real/quaternionic quantum alternatives, and unbounded drift).
4. **Missing bridge & next decisive experiment/proof:** Identify the single sharpest missing bridge (mathematical or operational) blocking derivation of dynamics/backreaction/coupling constants, plus the smallest falsifiable proof or finite Lean 4 check (`import Init`, no `sorry`) worth running next.
