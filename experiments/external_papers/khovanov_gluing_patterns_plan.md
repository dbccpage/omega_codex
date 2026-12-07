# Khovanov Gluing Proof Patterns — Applicability Assessment & Finite Spin-Off Plan

AuthorityEffect: None.

<!-- markdownlint-configure-file { "MD013": false } -->

**Document Status**: Exploratory experiment plan under [`experiments/README.md`](README.md). Nothing here is an Omega Codex theorem or promoted DAG result. Per [`AGENTS.md`](../AGENTS.md), every proposed finite spin-off below is evaluated strictly on its own declared `Terms` (`holds_on`, `supplies_terms`, checked via `Receipt`) and keeps formal distinction, structural obstruction, operational specification, and performed witnessing separate.

---

## 1. Source & Epistemic Fence

- **External Primary Preprint**: `OpenAI · December 4, 2026`, [*Exotic four-spheres detected by Khovanov homology*](https://github.com/openai/math/tree/main/preprints/Exotic-four-spheres-detected-by-Khovanov-homology-December-4-2026) (`build/X-head.tex`, `build/X-prelim.tex`).
- **Companion Gluing Preprint**: `OpenAI · December 4, 2026`, [*Gluing, sweep operators and skein width in dimension four*](https://github.com/openai/math/tree/main/preprints/Gluing-sweep-operators-and-skein-width-in-dimension-four-December-4-2026).
- **Intake Boundary**: Like the earlier external preprints cataloged in [`external_papers/openai_math_review/README.md`](external_papers/openai_math_review/README.md), both manuscripts are **unverified LaTeX preprints with zero Lean formalization**. They are treated strictly as **external research leads (`AuthorityEffect: None`)**, not imported foundations.
- **Independence from Headline SPC Claim**: None of the three finite spin-off slices in Section 4 depend on whether the preprint's smooth 4D Poincaré conjecture claim survives mathematical peer review. Each slice extracts a self-contained algebraic or cohomological proof pattern and tests it independently in exact rational arithmetic and Core Lean `v4.33.0`.

---

## 2. Six Extracted Algebraic Proof Mechanisms

Reading `build/X-head.tex` and `build/X-prelim.tex` identifies six reusable structural moves beneath the 4-manifold topology:

1. **Derived Two-Sided Bar Gluing (`W^{fin} = N_{\mathrm{f}} \otimes^{\mathbf{L}}_{R_{\mathrm{f}}} K_{\mathrm{f}}`)**: Splits a composite space $X_i = Z \cup_Y O$ along a 3-face $Y$, computing the stitched evaluation as a bar tensor over the boundary category/algebra $R_{\mathrm{f}}$ where length-$s$ bar words shift total degree $\delta = h + q$ by $-s$.
2. **Retaining Trivialization Loops Across Cuts**: Even where classical cohomology vanishes ($H^1 = H^2 = 0$), each object keeps an explicit trivialization path of its Thom cocycle $c : M \to K(\mathbb{Z}, 2)$; cutting restricts paths and gluing matches them up to homotopy, retaining closed loops of gauge choices instead of collapsing them prematurely.
3. **One-Sided Projective Holonomy Without Global Extension**: Global local systems on a closed homotopy 4-sphere are trivial, yet $\mathrm{PGL}_2$ knot-exterior holonomies survive locally on $Z$ through the **projectively invariant squared trace**
   $$t(\gamma) = \operatorname{tr}(G)\operatorname{tr}(G^{-1}) = \frac{\operatorname{tr}(G)^2}{\det G}$$
   on opposite-orientation torus pairs, without requiring representations to extend across the glued piece $O$.
4. **Rational-Curve Rigidity vs. Formal-Jet Freedom**: The matching equations allow no non-constant rational curves ($\mathbb{P}^1$, ruling out link-crossing poles) while permitting non-trivial formal $\mathrm{PGL}_2[[u]]$ jet deformations with nonzero differential, keeping powers $1, t, t^2, \dots$ linearly independent.
5. **Cofiber Degree-Floor Non-Killing Bound (`thm:linkbound`)**: After projecting to the charge-$0$ vacuum sector, the cofiber of the vacuum map $R' \to K$ exhibits no negative $\delta$-cohomology after tensoring with $\delta \ge 0$ modules—proving no degree $-1$ boundary produced by gluing $O$ can annihilate a degree-$0$ class of $N$.
6. **Separated-Limit vs. Collision-Limit Horizontal Classes ($\ker \partial$)**: Tracks an invariant horizontal class both to a separated ray ($z_i = \alpha_i / r, r \to 0$, factoring into independent tensor pieces) and to a weight collision ($z_i \to z_j$, where trace factors multiply on the diagonal and **projecting to charge-$0$ before collision differs strictly from projecting after collision** because nonzero charges can cancel at coincidence).

---

## 3. Experiment-by-Experiment Applicability Matrix

| Omega Codex Experiment | Direct Help? | What Transfers (Algebraic Pattern) | What Does **Not** Transfer (Scope Boundary) |
|---|---|---|---|
| **Riemann / Dirichlet GRH** ([`riemann_hypo/README.md`](riemann_hypo/README.md), [`grh-projection/README.md`](riemann_hypo/docs/grh-projection/README.md), [`FREE_MODEL_PROMPT_DAG.md`](riemann_hypo/docs/grh-projection/paragraph_compression/FREE_MODEL_PROMPT_DAG.md)) | **No** | Only a distant structural echo: pre- vs. post-collision charge cancellation parallels signed zero-order cancellation in the GRH endgame numerator. | Does not resolve [`FREE_MODEL_PROMPT_DAG.md`](riemann_hypo/docs/grh-projection/paragraph_compression/FREE_MODEL_PROMPT_DAG.md) (`N1–N7`), $5^{n+1}$ shear blowup ([`QuotientShear.lean`](../fm/lean/Math/NumberTheory/QuadraticForms/QuotientShear.lean)), projector coverage $\alpha$, or varying-CM `ZeroFreeTwist` removal. |
| **MUB(6) & `d = 10`** ([`mub_derivations/README.md`](mub_derivations/README.md), [`extremum-audit`](mub_derivations/kits/extremum-audit/README.md), [`d10-upgrade`](mub_derivations/kits/d10-upgrade/d10_extension/CLAIM_PACKET.md)) | **No** *(very indirect)* | The *rational-curve rigidity vs. formal-jet* pattern loosely parallels local rank/extremum rigidity checks around isolated gauge-fixed solutions. | Smooth 4-manifold skein lasagna homology does not inform finite unitary frames in $\mathbb{C}^6$ or rational phase-box covers ([`fourier-witness.md`](mub_derivations/manuscript/forced-rays/local-replacement/fourier-witness.md)). Existing [`openai_math_review`](external_papers/openai_math_review/README.md) sources (`266-01.pdf`, `266-02.pdf`) remain the direct external reference. |
| **Chalmers & 4D Regge / Holonomy** ([`chalmers/README.md`](chalmers/README.md), [`capstone_contract.md`](chalmers/docs/capstone_contract.md), [`REGGE_WALK.md`](../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md)) | **Indirectly yes** *(algebraic patterns only)* | **Four transferable patterns**: (1) retaining trivialization loops across cuts mirrors `WPath` (`DER-14300..14302`, [`PresentationIdentity.lean`](../fm/lean/Math/WitnessedDifference/PresentationIdentity.lean)) and `Spin(2)` branch choices (`OWE-10710`); (2) projective squared-trace $\operatorname{tr}(G)^2/\det G$ gives an exact, scale-invariant rational holonomy invariant on `Mat2Q` / `B2Matrix` in [`nonabelian_dfm.py`](../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src/gr_l1/domain/cochain/nonabelian_dfm.py); (3) finite cofiber degree-floor bounds suggest a direct certificate that gluing patch $O$ preserves a degree-$0$ detector observable on $Z$ without requiring global flatness across $O$; (4) pre- vs. post-collision charge projection sharpens product vs. coupled filling tests. | Does **not** discharge Chalmers gates `G2` (coupled Regge+matter variation, `OWE-10711`, Slice `S4b`), `G3` (Lorentzian `Spin(2)` transport, `OWE-10710`), `TFQ-1137` (discrete Dirac action invariance), or `G7` (constitutive presence, `OWE-11005`). The preprint works in smooth Euclidean topology over $\mathbb{C}$, not Lorentzian physics. |
| **Projection Obstruction, WDP & Erasure** ([`projection_obstruction/README.md`](projection_obstruction/README.md), [`witnessed_difference_erasure/README.md`](../atlas/archive/007_computation_and_information/000_from_u0_to_computation/witnessed_difference_erasure/README.md)) | **Yes** *(strongest conceptual match)* | The paper exemplifies why coarse reports ($\pi_1$, $H_*$, global local systems) suffer split fibers while lifted gluing complexes + cofiber degree bounds prove distinctions survive gluing. Its planar-cobordism bar gluing also aligns structurally with functorial boundary pushforward (`DER-44992`) and planar operad gluing ([`SymmetricGateQuotient.lean`](../fm/lean/Math/CategoryTheory/SymmetricGateQuotient.lean)). | Preprint proofs rely on characteristic-0 derived categories and infinite-dimensional completions rather than constructive finite `Terms` in Core Lean. |
| **Finite-to-Continuum** ([`hamilton_noether_sources/ana_000_to_continuum/README.md`](hamilton_noether_sources/ana_000_to_continuum/README.md)) | **Yes** *(cautionary boundary)* | Clarifies scope fences: manifolds sharing all classical algebraic invariants (even homeomorphism via Freedman) can remain non-diffeomorphic, showing how much extra gluing/smooth `Terms` a finite discrete complex would need before claiming continuum smooth equivalence. | Cannot be imported as a constructive theorem; depends on Freedman's theorem, topological Schoenflies, and smooth topology. |
| **Factoring / `rsabreak`** ([`rsabreak/paper.md`](rsabreak/paper.md)) | **No** | None. | Unrelated domain. |

---

## 4. Scoped Action Plan (Three Small Finite Spin-Off Slices)

### 4.1 Explicit Do-Not-Pursue Fence

Do **not** spend tokens or compute trying to apply this Khovanov gluing preprint to `riemann_hypo`, `mub_derivations`, or `rsabreak`. Keep active work in those directories focused on their real open targets ([`FREE_MODEL_PROMPT_DAG.md`](riemann_hypo/docs/grh-projection/paragraph_compression/FREE_MODEL_PROMPT_DAG.md) `N1–N7`, Chalmers Slice `S4b`, and `d10-upgrade`).

### 4.2 Spin-Off Slice 1 — Exact Projective Squared-Trace Holonomy Readout (`REGGE_WALK` / `nonabelian_dfm`)

- **Question**: On `2 × 2` invertible rational holonomy matrices (`Mat2Q` / `B2Matrix` in [`nonabelian_dfm.py`](../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/src/gr_l1/domain/cochain/nonabelian_dfm.py)), when does the projective squared-trace $t(G) = \operatorname{tr}(G)^2 / \det G \in \mathbb{Q}$ provide a strictly cleaner gauge- and scalar-invariant loop observable than $(\operatorname{tr} G, \det G)$ alone?
- **Exact `Terms` & Implementation**: Zero-float `fractions.Fraction` helper computing $t(G)$ strictly for $\det G \neq 0$, verifying projective scaling invariance $t(\lambda G) = t(G)$ ($\lambda \in \mathbb{Q}^\times$) and conjugation invariance $t(P G P^{-1}) = t(G)$.
- **Defeating Controls**:
  - Must reject singular matrices ($\det G = 0$) with an explicit typed refusal rather than returning a default scalar.
  - Must pair with an orientation-reversal control ($G \neq G^{-1}$, linking to the non-involutory return test in [`REGGE_WALK.md`](../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md)) showing that $t(G) = t(G^{-1})$ **forgets loop orientation**, so $t(G)$ cannot replace full oriented word multiplication where orientation matters.
- **Explicit Non-Claim**: Does not discharge `TFQ-1137` or construct $\mathrm{Spin}^+(1,3;\mathbb{Q}(i))$ Dirac invariance.

### 4.3 Spin-Off Slice 2 — Finite Cofiber Non-Killing Bound for Patch Gluing (`REGGE_WALK` / Chalmers `G6`)

- **Question**: Can a minimal finite chain-complex lemma analogous to `thm:linkbound` certify when gluing a boundary patch $O$ to an interior piece $Z$ along interface $Y$ preserves a degree-$0$ observable class on $Z$, **without** assuming a flat global extension across $O$?
- **Formal Distinction (`Core Lean v4.33.0`, $\le \{\mathrm{propext}, \mathrm{Quot.sound}\}$) + Zero-Float Python Control**:
  - Model finite $\mathbb{Z}$-graded cochain/DG modules $N$ (for $Z$) and $K$ (for $O$) over an interface subalgebra $R'$ ($R' \hookrightarrow K$ with cofiber $C = K / R'$) on finite integer vectors (no derived completions or Mathlib).
  - Prove: if the relevant shifted cofiber has no degree $-1$ cohomology classes ($H^{-1}(N \otimes C) = 0$ under declared degree-floor `Terms`), the gluing map $H^0(N \otimes R') \to H^0(N \otimes K)$ is injective—protecting degree-$0$ distinctions from being killed by boundary terms in $O$.
- **Defeating Controls**:
  - Construct a finite countermodel violating the degree floor (an explicit degree $-1$ class in $C$ whose boundary equals a nonzero degree-$0$ class in $N$) showing exact collapse when the `Terms` fail.
  - Relate directly to the hollow vs. filled triangle gluing check in [`REGGE_WALK.md`](../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/REGGE_WALK.md) (*Gluing detection, repair, and loss*).

### 4.4 Spin-Off Slice 3 — Pre- vs. Post-Merge Conservation-Charge Control (`projection_obstruction` / `u0_decision_memory`)

- **Question**: Formalize the two-limit charge-projection lesson from Section 2 item 6 as an explicit finite witness for [`projection_obstruction/README.md`](projection_obstruction/README.md) and [`u0_decision_memory/README.md`](0_u0_u1_genesis_results/u0_decision_memory/README.md).
- **Witness Design**: Build a small finite two-component system $(A, B)$ carrying integer charges $(c_A, c_B)$ where $c_A = +1, c_B = -1$:
  - **Pre-merge zero projection** ($c_A = 0 \wedge c_B = 0$) rejects $(+1, -1)$ immediately, preserving component neutrality;
  - **Post-merge zero projection** ($c_A + c_B = 0$) accepts $(+1, -1)$ because opposite charges cancel upon merge, creating a split fiber relative to component-level validity.
- **Four-Layer Hygiene**: Separate the formal equivalence/split-fiber proof (`ZeroEquivalence` / `warrantsAt_iff` pattern), structural obstruction (cancelling charges on collision diagonal), operational specification (pre- vs. post-merge check order), and performed Python/Lean replay receipt.

---

## 5. Sequencing & Promotion Criteria

Per [`experiments/README.md`](README.md), nothing inside `experiments/` counts as an Omega Codex result until it lands in `dag/`, `fm/lean/`, or `code/rust/` with an independent `Receipt`:

1. **Order of Execution**: Start with **Slice 3** (cheapest, directly reinforces `projection_obstruction` and agentic report-fiber controls in `0_u0_u1_genesis_results`), then **Slice 2** (smallest Lean `v4.33.0` core theorem + negative control for finite gluing), then **Slice 1** (small `nonabelian_dfm.py` exact-rational extension if helpful for `REGGE_WALK` / `chalmers` readouts).
2. **Minimum Done Criteria per Slice**:
   - Explicit `Terms` header (`holds_on`, `supplies_terms`, excluded scope, and strict `AGENTS.md` `Terms` wording).
   - At least one positive finite witness **and** one explicit defeating countermodel/refusal control.
   - Zero-float exact verification script (`python3 -B`) and, for Slice 2, a self-contained Core Lean `v4.33.0` check (`≤ {propext, Quot.sound}`, zero `sorry`, zero custom `axiom`) verified before any DAG node proposal.
