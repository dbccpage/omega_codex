# Program: what would constitute a genuinely new finding here — steps, gates, and falsifiers

**Date:** 2026-08-05
**AuthorityEffect:** `None`
**Status:** research programme. Nothing below is a result; every row is an obligation with an exit test.
**Scope discipline:** this document plans work about **what a declared finite carrier can certify**. It takes no position on the physics of any device and holds no experimental data. Per `docs/majorana_claim_boundary.md`, the strings *Majorana solver*, *hardware solution*, *Microsoft fix*, and *quantum speedup* are banned from outputs, and that ban applies to everything this programme produces.

---

## 0. The thesis, stated so it can be wrong

The working intuition is: *quantum mechanics is not a magic spell; it is a representation over the $\ell^1$ world.* That intuition is **partly a theorem, partly already-known, and partly the interesting open question.** Separating those three is the whole job — because the known part is where a claim gets refuted in public, instantly, by anyone in the field.

| Part | Status | Consequence for us |
|---|---|---|
| Probabilities, mixtures, and measurement statistics are $\ell^1$ objects; trace norm is $\ell^1$ | established, ours already uses it | not a finding |
| Free-fermion / matchgate circuits — which is what Majorana **braiding alone** generates — are classically simulable in polynomial time | **established in the literature** (see §1) | claiming it as new is an immediate refutation |
| Where exactly the $\ell^2$ (amplitude/interference) structure becomes *necessary* in a **measurement-based** protocol | **genuinely open** | this is the only place a shock can come from |

So: "quantum computing without a quantum computer" is, for the braiding-only sector, **already the consensus position** — it is precisely why a topological roadmap needs magic-state injection to reach universality. A finding must be located strictly downstream of that fact.

---

## 1. What would NOT be a finding (refutation-proofing — read before writing anything public)

Each row below is something a reviewer will raise in the first five minutes. Every one must be pre-conceded in any output.

| Would-be claim | Why it fails |
|---|---|
| "We classically simulated Majorana braiding" | Braiding Majorana zero modes generates a finite subgroup of the Clifford group; Clifford circuits are classically simulable (Gottesman–Knill), and free-fermion/matchgate circuits are polynomial-time simulable (Valiant; Terhal–DiVincenzo; Knill; Bravyi–Kitaev). Known since the early 2000s. |
| "Topological QC with Ising anyons isn't universal" | Standard. It is the stated reason magic-state distillation is on every topological roadmap. |
| "GF(2) parity classification is polynomial" | Gaussian elimination. Already our own C16. |
| "$\ell^1$ beats $\ell^2$ on the parity carrier" | **Not well-formed.** Over GF(2) on $\{0,1\}$ entries $\lVert v\rVert_p^p=\operatorname{wt}(v)$ for every $p$; the two minimisations are identical at every Betti number. Already our non-claim #10 / paper N7. |
| "Our cohomological classifier beats a dense eigensolve" | Different questions — a parity class versus a spectrum. Already our non-claim #12. |
| "Device X's Majoranas are not real" | We hold no experimental data. Out of scope by construction, and unprovable from a declared carrier. |

**Citation obligation (blocking).** Every reference in the table above is stated from memory and **must be pulled and verified** (`/lib-literature-lookup`) with exact author/venue/year before appearing in any public object. Do not publish any of them on this document's authority.

---

## 2. What we actually have (assets, measured)

| Asset | Where | State |
|---|---|---|
| Homology-correct tetron carriers, $\dim H^1 = 0,1,2$ | `carriers/surface_carrier.py`, `crates/omega_majorana/src/tetron.rs` | measured, mutation-killed, Rust↔Python parity by golden fixture |
| GF(2) trichotomy, polynomial | `src/gf2_terminalizer.rs::classify` | 17 ms/residual at torus $6\times6$ |
| $\Phi_1$ = min-weight coset representative | `src/harmonic.rs::l1_harmonic_projection` | **brute-force Gray code, budget $2^{22}$**, honest `exact: bool` |
| Code distance, per-class weights | `harmonic.rs::code_distance` | torus $\min(r,c)$; $3\times4$ classes $3,4,7$ |
| Exact rational $\ell^1$ projection **with dual certificate** | `crates/omega_solvers/src/exact_weighted_l1_lp.rs` | **new today** — simplex over $\mathbb{Q}$, Bland's rule, differential-tested |
| Typed refusal discipline, `AuthorityEffect: None` everywhere | whole crate | enforced by sealed types |

---

## 3. Defects to fix before building anything on top

Non-negotiable; each is a wrong-answer risk, not a tidiness item.

| # | Defect | Evidence | Action |
|---|---|---|---|
| D-1 | **Drifting fork.** `omega_engines::quantum::majorana_gf2_terminalizer` redefines `GF2ScheduleStatus` and `GF2Matrix`; `omega_majorana/src/lib.rs:15` claims it "re-exports this crate" — it does not (no dependency; 101 differing lines) | survey, this session | Delete the fork or make it a true re-export. Two divergent status enums in one workspace is a latent contradiction. |
| D-2 | **Silent overflow.** `Cyclotomic16Element` is `[i64; 8]`; deep braid words can overflow with no signal. Python's face uses `fractions.Fraction` and is strictly better | `gf2_terminalizer.rs:260` | Move Rust to `BigRational`/`BigInt`, or add checked arithmetic that refuses. An exact-algebra claim on an overflowing type is false. |
| D-3 | Stale path claims in `lib.rs` (`omega_engine_py/omega_majorana` does not exist); deprecated `terminalize` still named in the paper | survey | Repoint; paper should cite `classify`. |
| D-4 | `qm_212` is an **unregistered orphan** — absent from `paper_map.md`, `qm_series_paper_map.md`, `qm_atlas.md` | `gap_audit_qm_coda_foc_po.md:286` | Register it. An unregistered paper is not navigable estate. |

---

## 4. Tier 1 — the certified-exactness bridge (deliverable, low risk)

**The problem.** Over GF(2), $\Phi_1([r]) = \min_\alpha \operatorname{wt}(r + d_0\alpha)$ is minimum-weight coset representative = **syndrome decoding**: NP-hard in general. Our search is $2^{\operatorname{rank} d_0}$ Gray-code steps with a budget; past the budget we report an **upper bound** and honestly refuse to call it a minimum (`exact: false`, `TypedHarmonic` → `ClosedResidual`). That ceiling is what keeps larger tetron arrays uncertified.

**The move.** Relax to $\mathbb{Q}$ and solve the weighted-$\ell^1$ projection **exactly**, with the dual witness — which is precisely what `exact_weighted_l1_lp` now does. The LP optimum is a **certified lower bound** on the GF(2) minimum weight. Combine:

$$
\text{LP lower bound } \;\le\; \Phi_1^{\mathrm{GF(2)}} \;\le\; \text{best found by capped search}.
$$

When the two coincide, the capped search is **certified exact without exhausting the coset**. When they do not, the certified **gap** is itself a reportable invariant.

> **Honesty:** this is LP relaxation of decoding — a known technique in coding theory (LP decoding, Feldman et al.; verify before citing). The contribution here is *not* the relaxation. It is the integration: an exact rational dual certificate, on a declared carrier, inside a typed-refusal chain that reports the gap instead of hiding it.

**Steps**

1. `T1-S1` Adapter: `ChainComplexGf2` → `(map_rows, weights)` over $\mathbb{Q}$, lifting $d_0$'s GF(2) entries to $\{0,1\}\subset\mathbb{Q}$. Refuse (typed) on shape mismatch.
2. `T1-S2` Compute the LP lower bound with its dual witness; replay through `Phi1Functional::verify_exact_certificate`.
3. `T1-S3` Extend `L1HarmonicProjection` with `lower_bound: BigRational` and `certified_exact_by_bound: bool`; **never** overwrite the existing `exact` flag's meaning.
4. `T1-S4` Promote to `TypedHarmonic` when bound = found weight, *citing which mechanism certified it* (exhaustion vs. bound-match). The receipt must distinguish them.
5. `T1-S5` Sweep the tetron family; report, per instance: coset size, budget, found weight, lower bound, gap, and which instances became certifiable that previously were not.

**Exit test.** At least one carrier where the coset exceeds the budget, the LP bound matches the found weight, and the certificate replays — i.e. a *new* exact certification the old path could not produce. **If the bound is loose on every instance, Tier 1 has failed** and must be reported as such.

**Known failure mode to check first:** the LP relaxation of a $\{0,1\}$ problem is often *strictly* loose (fractional optimum). §Measured note: our own 30-edge fixture already produced $v^\ast = 15/2$ — a fractional optimum — which is exactly the regime where the bound will **not** match an integer weight. Expect this. Report the fraction of instances where it does match; do not assume it is large.

---

## 5. Tier 2 — detector adequacy (the real scientific target)

This is where a finding of genuine interest to any experimental team lives, and it is a **mathematical** statement about protocols, not a physical claim about devices.

**The shape.**

> **Theorem template (discrimination obstruction).** Let $M$ be the measurement map of a declared protocol — the linear map from the declared state/parameter space to the tuple of quantities the protocol actually measures. If there exist two hypotheses $h_{\text{top}} \neq h_{\text{triv}}$ with $M h_{\text{top}} = M h_{\text{triv}}$, then no analysis of the protocol's data discriminates them: the difference lies in $\ker M$. Any published discrimination therefore rests on an assumption $A$ **not** carried by $M$, and $A$ must be declared.

This is precisely our existing vocabulary: the surviving difference is an **unmeasured residual**, and the verdict is `DETECTOR_INADEQUATE` — "the object exists but the available witness cannot decide it." The estate already types this outcome; what is missing is an instance bound to a real protocol's declared observables.

**Why it could land.** The discrimination of topological zero modes from trivial/partially-separated Andreev bound states is *the* live methodological controversy in the field. A crisp, exact, finite $\ker M$ statement — with the discriminating assumption named — is a contribution to methodology that does not require us to hold any experimental data or to assert anyone is wrong.

**Steps**

1. `T2-S1` **Literature freeze.** Pull the actual protocols and their declared observables (`/lib-literature-lookup`). At minimum: the interferometric single-shot parity readout already cited in `qm_212` (Aghaee et al., *Nature* 2025 — the paper's sole Microsoft citation), plus the topological-gap-protocol line and its published critiques. **No modelling until the observable list is sourced and frozen.**
2. `T2-S2` Build $M$ as a declared finite carrier: what is measured, at what resolution, under what declared assumptions. Every entry cites a source line. An observable we cannot source does not enter $M$.
3. `T2-S3` Compute $\ker M$ exactly (rational, our existing exact row reduction).
4. `T2-S4` Search for a hypothesis pair inside $\ker M$ that is *physically admissible under the protocol's own stated model* — this is the hard step and the one that can fail honestly.
5. `T2-S5` If found: state the discriminating assumption $A$ explicitly. If not found: **that is also a publishable result** — it says the protocol's declared observables *do* separate the hypotheses, which is a positive methodological finding.

**Refusal condition (binding).** If we cannot source a protocol's observables precisely enough to build $M$ without guessing, **the programme stops at T2-S1 and says so.** A $\ker M$ computed from an invented $M$ is theatre, and would be the single most damaging thing this programme could produce.

---

## 6. Tier 3 — the $\ell^1$ thesis, made falsifiable

**Sharpened statement.**

> For a declared measurement-based protocol $P$ on a finite carrier, either (a) $P$'s certified outputs are reproducible by an exactly-simulable $\ell^1$ (classical stochastic) model on that carrier, in which case **$P$ does not certify quantum computational advantage — regardless of whether the underlying physics is topological**; or (b) some step of $P$ provably leaves that sector, and we exhibit the step.

This is the honest form of "QM computing without a QM computer." Note what it does *not* say: it does not say the physics is classical. It says a **protocol** may fail to certify what it is taken to certify — a claim about evidence, not about nature. That is the same distinction this estate enforces everywhere else, and it is what makes the statement defensible.

**Where the $\ell^1$/$\ell^2$ boundary actually sits** — and it is not on the parity carrier:

- On GF(2) parity data, $\ell^1$ and $\ell^2$ coincide identically. The thesis has **no content there** (non-claim #10).
- The boundary lives in the **real-valued** statistics: interference is the non-$\ell^1$ resource (estate: `qm_061`, `qm_208`; the $\ell^1$/$\ell^2$ readout boundary). Any Tier-3 work must be done on a real-valued carrier, not on the parity complex.

**Steps**

1. `T3-S1` Identify, from the frozen protocol of T2-S1, every step whose certified output is a *statistic* (ℓ¹) versus one requiring *amplitude coherence* (ℓ²).
2. `T3-S2` For the ℓ¹-only fragment, exhibit an explicit classical model reproducing the certified outputs, at exact rational arithmetic.
3. `T3-S3` For the remainder, either exhibit the coherence requirement or admit the fragment is undetermined.
4. `T3-S4` State the result in form (a) or (b) above, with the fragment boundary explicit.

**Falsifier.** If a protocol step demonstrably requires non-Clifford, non-matchgate structure, Tier 3 returns (b) and the "without a quantum computer" reading is **refuted for that protocol**. That outcome must be reported with the same prominence as (a).

---

## 7. Sequencing, and the honest odds

| Order | Work | Risk | If it lands |
|---|---|---|---|
| 1 | §3 defect fixes (D-1, D-2) | none — pure correctness | prerequisite for trusting anything downstream |
| 2 | Tier 1 bridge | low; may be *loose* rather than wrong | raises the certified ceiling; a real, checkable engineering result |
| 3 | Tier 2 T2-S1 literature freeze | **gating** — may refuse | determines whether Tier 2/3 are possible at all |
| 4 | Tier 2 discrimination | high | the genuine methodological finding |
| 5 | Tier 3 protocol fragment | high, depends on Tier 2 | the sharpest statement of the thesis |

**Honest odds, stated up front.** Tier 1 is likely to produce a real but modest result. Tier 2 is where something genuinely new could appear, and it is gated entirely on whether we can source declared observables precisely enough — a documentation problem, not a mathematics problem. Tier 3 is downstream of Tier 2 and cannot start earlier. **The probability that a shock comes from the parity algebra alone is low**, because that sector is well understood and our own fences already say so. The leverage is in *evidence adequacy*, not in the algebra.

---

## 8. Standing rules for this programme

1. Every claim carries a type and a scope; `AuthorityEffect: None` throughout.
2. No physical claim about any device, ever, from a declared carrier.
3. Citations verified before use — no reference propagates on this document's authority.
4. A refusal is a valid terminal and gets reported with the same prominence as a positive result.
5. A capped search is an upper bound and is never called a minimum.
6. Before any public object: `/thanatos-public-claim-bs-firewall` and `/rgb-public-math-post-gate`, and the banned-string check in `docs/majorana_claim_boundary.md`.
7. If the programme's honest outcome is "the existing methodology is sound," we publish that.

`AuthorityEffect: None`
