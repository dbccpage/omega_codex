# ANA-001: $S(n)$ / $S^n$ — Canonical Definition, Reports, Counting, and Arithmetic Extensions

- **Level ID:** `ANA-001`
- **Status:** `DRAFT / SUITE DOCS & LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.lean) houses the integrated 9-module `SnPresentation` Lake package built from former `education/lean4/`, [`SnArithmetic.lean`](lean4/SnArithmetic.lean), [`SnKernel.lean`](lean4/SnKernel.lean), [`SnRenewal.lean`](lean4/SnRenewal.lean), and [`SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) under `leanprover/lean4:v4.35.0`, `Init`-only; archived suite modules remain in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) with `code/` unpacking still pending)
- **Depends On:** None as a proof. The previous paper is [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md). Reading order is not a proof dependency. `OWE-05` stays `OPEN`. Reusable arithmetic lives in `fm/lean/Aleph`, not in the suite zip.
- **Canonical Reading Path:** [Cosmos Index](../README.md) · Previous: [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) · Next: [`ANA-002-MSSN`](../ANA-002-MSSN/paper.md) · Ledger: [`paper_claim_ledger.md`](paper_claim_ledger.md)
- **Holds On (Terms):** The integrated `SnPresentation` library in [`lean4/`](lean4/lakefile.lean) is pinned to `leanprover/lean4:v4.35.0` (`Init`-only for §§1–6; `propext` and `Quot.sound` where noted). The archived suite receipt inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) was compiled with Lean `4.33.0`. Value and expression representations are the declared carriers (`Tally`, `BalInt`, `SnGauss`, `SnGaussRat`), together with the declared `(task, allowed reports, comparison class, cost measure)` policies. Comparison and sameness follow the canonical `(C, S)` notation ([`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md), [`../CANONICAL_ALEPH_ALIGNMENT.md`](../CANONICAL_ALEPH_ALIGNMENT.md)). The certified-step kernel (`Step`, `History`, `S_additive`, `separated_no_obstruction`, `EndogenousRegime`, and erasure boundary controls) is compiled and axiom-audited in [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`lake build SnKernel`, `leanprover/lean4:v4.35.0`, `18` declarations with `[]` axioms and `first_minimal_lift_step` with `[propext]`; `0 sorryAx`, `0 Classical.choice`). The `Q-08` minimal-terms renewal package (`Tower`, `LengthSeparating`, `TowerExpressible`, `Unit` mark obstruction, and 3-term independence) is compiled in [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`15` audited declarations: `2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`), and the `Q-09` declared finite prohibition/withdrawal/readmission calculus is compiled in [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) (`29` audited declarations: `22` `[]`, `7` `[propext, Quot.sound]`; `0 sorryAx`, `0 Classical.choice`). Section 7's classical analytic appendix separately uses Lean `4.35.0` + Mathlib `56a005855e`.
- **Source Suite Artifacts:** [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) · [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) · [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md) · [`docs/signed_sum_audit.md`](docs/signed_sum_audit.md)
- **Education Strand:** [`education/`](education/README.md) *(relocated from `education/002_sn/`, `166` files)*
- **AuthorityEffect:** None.

---

## 1. Canonical Definition of $S^n$, `S(n)` vs. `MSS-N` Boundary, and Four-Layer Separation

`ANA-000` remains Pre-Genesis. **`ANA-001` settles the canonical definition of $S^n$ / `S(n)`** independently of any mathematical structure subsequently constructed with it: it does not depend on arithmetic, sets of possible worlds, topology, geometry, probability, cochains, observers, or an ambient space of states, all of which are potential products of construction rather than prerequisites. Across `ANA-001`, every construction keeps three counts strictly separate:

1. **Number of distinct values/distinctions** required by the task.
2. **Number of glyph types** in the permitted alphabet.
3. **Number of glyph occurrences** (word length) in an expression.

### 1.1 Foundational Commitments & Scope Independence

We distinguish what is primitive, what is constructed, and what Lean supplies as its metatheory:

| Primitive commitment | Meaning |
|---|---|
| Admission | Something is admitted. |
| Anti-admission | An admission is explicitly prohibited or withdrawn, with these two actions distinguished. |
| Comparison (`C`) | Admitted presentations can enter into a comparison. |
| Sameness (`S`) | A comparison can satisfy a criterion of sameness. |
| Non-sameness (`¬ S`) | A witnessed failure of that criterion. |
| Demand | A distinction or construction is required. |
| Obstruction (`O`) | Admitted structure cannot sustain a specified requirement. |

Demand is not treated as an inevitable consequence of admission. There is no primitive observer, clock, location, numerical distance, ambient carrier, or global state.

### 1.2 Before $S^n$: Opaque Inscription, First Admission, and `(C, S)` Non-Sameness

The ground inscription is opaque, not a container possessing an empty interior:

$$
\boxed{\langle\rangle}
$$

It is not identified with $0$, $\varnothing$, $\bot$, or `Empty`. Lean's `Empty` can model the absence of admitted data, but it does not establish that this mathematical representation is literal nothingness. The existing Genesis notes separate the opaque inscription, its encoding, and the admitted regime ([`docs/sn.md`](docs/sn.md)).

The first admission is primitive rather than deduced from nothing:

$$
\langle\rangle \rightsquigarrow \langle A\rangle.
$$

At this stage, $A$ is an admitted mark—not necessarily a number, object, point, proposition, state, or algebraic generator.

Given appropriately admitted arguments, comparison is written $C(A, B)$, sameness is $S(C(A, B))$, and witnessed non-sameness is $\neg S(C(A, B))$. With the additional diagonal receipt $S(C(A, A))$, we obtain:

$$
\boxed{S(C(A, A)) \land \neg S(C(A, B)) \Longrightarrow A \neq B.}
$$

This keeps witnessed non-sameness distinct from carrier distinctness, matching the mirror investigations ([`docs/mirror_erasure_mss_prompts.md`](docs/mirror_erasure_mss_prompts.md)). In Lean (uncompiled candidate form matching compiled `MirrorWitnessTransport.presentation_ne_of_receipts` in [`lean4/MirrorWitnessTransport.lean`](lean4/MirrorWitnessTransport.lean), `Aleph.RelationLabels.ne_of_noSameness`, and `Aleph.Teaching.related` in [`0.0.0.0.6.TeachingInterface.lean`](../../../../fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean)):

```lean
def Same {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    (a b : X) : Prop :=
  S (C a b)

theorem distinct_of_receipts
    {X V : Type}
    (C : X → X → V)
    (S : V → Prop)
    {a b : X}
    (self : Same C S a a)
    (apart : ¬ Same C S a b) :
    a ≠ b := by
  intro h
  cases h
  exact apart self
```

No metric, numerical zero, Boolean comparison, symmetry, or transitivity is required; host equality and negation remain explicit metatheoretic dependencies.

### 1.3 First Obstruction (`O`) and the Two Governing Rules

Difference alone is insufficient; continuation operates from a conflict between what is distinguishable and what is required to be distinguishable. Let $r$ be a report and $q$ a need. Then:

$$
\boxed{O(a, b) := S_R(C_R(r_a, r_b)) \land \neg S_Q(C_Q(q_a, q_b)).}
$$

That is, what the presentation treats as the same, the demand requires to be different. Under the equality specialization,

$$
O(a, b) := r(a) = r(b) \land q(a) \neq q(b), \qquad O(a, b) \Longrightarrow \nexists f : q = f \circ r,
$$

which is the primitive form of Projection Obstruction (`Aleph.Obstruction.O` and `O_blocks_factors` in [`0.0.0.0.3.Obstruction.lean`](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean)): not a contradiction in the existence of $a$ and $b$, but a failure to satisfy the demand through that report alone.

Two governing rules govern response to an obstruction:

- **Rule I — Remove obstruction:** Attempt to satisfy the demand through already admitted structure.
- **Rule II — Construct structure:** If the demand cannot be satisfied using already admitted structure, admit sufficient additional structure at minimum permitted cost.

Every structural lift requires two independent evidential commitments:

$$
\underbrace{\text{This construction suffices}}_{\text{witness of sufficiency}}
\qquad
\underbrace{\text{Every cheaper permitted construction fails}}_{\text{witness of necessity}}
$$

Failure to discover a cheaper construction is not a witness of necessity.

### 1.4 Canonical Definition of $S^n$, Additive Law Under Retention, and Local Minimum $m_{\mathcal A, c}$

Let $P_n$ denote a locally admitted presentation reached through witnessed construction, and let $g(P_n)$ denote its admitted primitive glyph stock. We reserve:

$$
\boxed{S^n := g(P_n)}
$$

for the numerical glyph count. For a demand $\nu$ and a declared class of lawful responses $\mathcal A$, define:

$$
\mathcal F(P_n, \nu) = \left\{ L \in \mathcal A : L \text{ preserves protected distinctions and satisfies } \nu \right\}.
$$

For a response $L$, let $\delta_g(L)$ be the number of new primitive glyphs admitted. Then:

$$
\boxed{k_n = \min_{L \in \mathcal F(P_n, \nu)} \delta_g(L)}
\qquad\text{and, under glyph retention,}\qquad
\boxed{S^{n+1} = S^n + k_n.}
$$

This additive law of $S^n$ is not a single numerical sequence independent of construction history; different demands, response grammars, and prior admissions can produce different sequences. Along a witnessed history $h$, $S(h) = g(\operatorname{end}(h))$, and $S^n$ is shorthand for this quantity along a particular history.

More broadly, **`S(n)` is an obstruction-guided development of presentations** rather than a single unparametrized numerical recurrence (see [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md)):

- Separate the stage presentation $P_n$ (its grammar, operations, readout, and retained commitments), its glyph stock $g_n = g(P_n)$, and the extension increment $\delta_n = k_n$ (so $g_{n+1} = g_n + \delta_n$ under retention; while $S^n = g(P_n)$ names stock, $P_n$ keeps its own symbol).
- For a fixed starting presentation $P$, demand $\nu : X \to Y$, permitted response class $\mathcal A$, and cost $c$, define the local minimum $m_{\mathcal A, c}(P, \nu) = \inf \{ c(L) : L : P \rightsquigarrow P',\; L \in \mathcal A,\; P' \text{ resolves } \nu \} \in \mathbb N \cup \{\infty\}$. Fixing $P$ avoids replacing an obstructed report with an unobstructed one of the same budget (`a, b, c` 3-case control in [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md#c-minimization-must-fix-the-actual-starting-presentation)), and separating glyph, word-length, observation, and tool costs reflects `one_glyph_words_exceed_identity_capacity` and `zeroCost_can_gain_report_information` in [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean).
- **Source-version and analytic boundary notes:** The integrated [SnArithmetic module](lean4/SnArithmetic.lean) assigns ANA-001 to S(n) on Lean 4.35.0. The canonical reusable statements are listed in the [Aleph crosswalk](../canonical_aleph_claim_crosswalk.tsv). The [archived suite notes](docs/ANA-001_Sn.md) describe the earlier package. The analytic appendix uses an imported critical-line result. [MirrorWitnessTransport](lean4/MirrorWitnessTransport.lean)

Across `ANA-001` §§1–6, every construction separates four layers:
1. **Formal distinction:** `IsApart`, `Tally`, `BalInt`, `SnGauss`, `SnGaussRat`, `HasCapacity`, and `LawfulLift`.
2. **Structural obstruction:** `cm_fa_drop_report_only_singleton` and `cm_fa_drop_report_empty` in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean), `ch03_empty_stage_blocks_zero_cost_to_unit`, `{0, 1, 3}` self-counting counterexample, `ReportBoundary` collision theorems, `snGaussRat_no_sqrt_two`, and `heron_step_residual` at `x = 1/10`.
3. **Operational specification:** explicit encoders/decoders across §7 of [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) (delimited 2-glyph vs. fixed-width vs. separator-based policies) and `PacketContracts.LicensedLift`.
4. **Performed witnessing:** `verify.py` finite Python checks (`7` groups in `verification/receipt.json` inside `ANA-001_Sn_Suite.zip`, including singleton omission and `x = 1/10`), plus the local `Init`-only `SnPresentation` Lake build in [`lean4/`](lean4/lakefile.lean).

### 1.5 Zero Glyph Cost vs. Structural Growth, Symbol Table, and `S(n)` vs. `MSS-N` Boundary

Zero glyph cost does not imply zero structural growth. Consider $\Gamma = \{A\}$:

| Admitted grammar | Distinguishable expressions | Glyph stock |
|---|---|---:|
| Atomic marks only | $A$ | 1 |
| Concatenation | $A, AA, AAA, \ldots$ | 1 |
| Parenthesized application, with punctuation treated as metanotation | $A,\ A(A),\ A(A(A)),\ \ldots$ | 1 |

The glyph stock is unchanged while expressive capacity changes, so:

$$
\boxed{k_n = 0 \not\Longrightarrow P_{n+1} = P_n.}
$$

Nor does $k_n = 0$ imply that the operation used was already admitted; an operation can itself require a structural admission without introducing another primitive glyph (`one_glyph_words_exceed_identity_capacity` and `zeroCost_can_gain_report_information` in [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean)). This yields the following disambiguated notation:

| Symbol | Meaning |
|---|---|
| $C$ ($C_R, C_Q$) | Comparison map (`X → X → V`) |
| $S$ ($S_R, S_Q$) | Sameness predicate (`V → Prop`) |
| $S^n = S(h) = g_n$ | Primitive glyph stock along witnessed history $h$ (with `Step` / generative rule) |
| $P_n$ | The admitted presentation |
| $\Lambda_n$ | Admitted operations |
| $\mathcal E_n$ | Admitted expressions and constructions |
| `MSS-N` | The expressive development and its witnessed history, in the foundational sense (distinct from the `ANA-002-MSSN` specification atlas below) |

**Strict Separation from `MSS-N` (`ANA-002-MSSN`):** Inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip), `Framework.lean` uses the phrase "MSS-N framework" locally for its single-step `HasCapacity`/`LawfulLift` stage bounds. Across the canonical Cosmos ladder, however, **`S(n)`** (`ANA-001-SN`) and **`MSS-N`** (`ANA-002-MSSN`) are strictly distinct tracks: `S(n)` studies stage-indexed capacity, finite counting, report collisions (`ReportBoundary`), and arithmetic carrier extensions (`Tally -> BalInt -> Z[i] -> Q(i)`), whereas `MSS-N` (`ANA-002-MSSN`) is the externally designed 101-row specification atlas (`TFQ-0528..0535`, Ascent Triad, EBNF grammars, `MssnObstructionDetector`, and finite-horizon `SameReportTree`), with `MSS-2 != S(2)`.

### 1.6 Certified-Step Lean Kernel (`lean4/SnKernel.lean`, Compiled & Axiom-Audited, `Q-10` Discharged)

To bind an obstructed presentation, its demand, the chosen response, and the sufficiency, necessity, and Rule-I-priority proofs into one record, [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`import SnArithmetic`, namespace `SnKernel`) compiles and axiom-audits the certified-step kernel (`Pol` names `Policy P` so `C` remains reserved for comparison):

```lean
-- Compiled in lean4/SnKernel.lean (leanprover/lean4:v4.35.0, Init-only)
structure Step {g : Nat}
    (P : Stage g)
    (N : Demand P)
    (Pol : Policy P) where
  a : P.Case
  b : P.Case
  obstruction : O N a b
  move : Response P
  sufficient : Feasible N Pol move
  necessary : ∀ r, Feasible N Pol r → move.fresh ≤ r.fresh
  priority : (∃ r, Feasible N Pol r ∧ Pol.internal r) → Pol.internal move

def S_hist {First : Prop} {g : Nat}
    {P : Stage g}
    (_ : History First P) : Nat :=
  g

theorem S_additive
    {First : Prop}
    {g : Nat}
    {P : Stage g}
    (h : History First P)
    (N : Demand P)
    (Pol : Policy P)
    (s : Step P N Pol) :
    S_hist (History.advance h N Pol s) = S_hist h + s.move.fresh := rfl
```

The `priority` field enforces Rule I before Rule II (`rule_one_blocks_unnecessary_fresh_glyph`), preventing introduction of new structure when existing resources suffice. Concrete witnesses include `first_minimal_lift_step` (`g = 1 → 2`, `move.fresh = 1`, `[propext]`) and `zero_glyph_growth_step` (`move.fresh = 0`, `[]` axioms, `zero_glyph_growth_gains_distinction`). No rule asserts that a successor necessarily exists; every successor in a certified history must carry evidence.

In this formalization, histories are indexed externally using `Nat`, glyph slots are counted using `Fin`, the operational obstruction calculus is specialized to equality (`EqO`, alongside general `RelO` and `relO_blocks_respecting_factor`), and grammar/operation-preservation policies remain explicit inputs rather than derived structures. Those are metatheoretic modeling decisions rather than admissions of arithmetic or global identity into the native Cosmos. Compiling [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`lake build SnKernel`, exit `0`) discharges `Q-10` (`18` audited declarations with `[]` axioms and `first_minimal_lift_step` with `[propext]`; `0 sorryAx`, `0 Classical.choice`) while targeting `Q-01` through `Q-03` without closing them:

| Component | Status |
|---|---|
| Comparison (`C`) and witnessed non-sameness (`¬S(C(·,·))`) | Compiled in `SnKernel` (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`, `[]`), `MirrorWitnessTransport`, & `Aleph.Teaching` / `Aleph.RelationLabels` |
| Report obstruction (`RelO`, `EqO`, `O`) and failed descent | Compiled in `SnKernel` (`relO_blocks_respecting_factor`, `eqO_blocks_factor`, `[]`) & `Aleph.Obstruction` (`O`, `RelWitness`, `O_blocks_factors`) |
| Local presentation, demand, sufficiency/necessity/priority (`Step`), `S_additive`, finite `History` | Compiled in `SnKernel` (`lake build SnKernel`, `[]`; `first_minimal_lift_step` `[propext]`; targets `Q-01..Q-03`, `Q-10` discharged) |
| Countermodel to necessary continuation (`separated_no_obstruction`, `separated_no_step`) | Compiled in `SnKernel` (`[]` axioms) |
| Endogenous renewal (`Q-08`) | Compiled in [`lean4/SnKernel.lean`](lean4/SnKernel.lean) & [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`Tower`, `LengthSeparating`, `TowerExpressible` force `NovelSummary ∧ RenewAt` and unbounded `FreshChain`; `mark_carrier_blocks_renewal` blocks `LengthSeparating ∧ TowerExpressible` on `Unit`; 3-term independence checked); derivation from `<>` stays `OPEN` |
| General anti-admission calculus (`Q-09`) | Formalized for one declared finite calculus in [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) (`withdrawal_reversible_prohibition_permanent`, `run_preserves_closed`, `run_keeps_protected`, `run_accounting`, `demand_erasure_is_not_satisfaction`; `0 sorryAx`, `0 Classical.choice`) |

### 1.7 Origin of the Generator, Countermodel to Continuation, Candidate Renewal, and Anti-Admission

Suppose we have admitted two distinguishable presentations $A$ and $B$ and a witnessed irreflexive relation $R(A, B)$. Does $A, B \rightsquigarrow A, B, C$ follow? Consider a two-case presentation:

$$
X = \{A, B\}, \qquad r = \operatorname{id}_X.
$$

For every need $q : X \to Q$, $r(a) = r(b) \implies a = b \implies q(a) = q(b)$, so:

$$
\boxed{\forall q,\quad \nexists a, b : O_{r, q}(a, b).}
$$

The presentation has witnessed difference yet has no report obstruction for any need on those same cases. In [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`[]` axioms):

```lean
-- Compiled in lean4/SnKernel.lean (does not depend on any axioms)
theorem separated_no_obstruction (N : Demand separated) :
    ¬ ∃ a b, O N a b := by
  rintro ⟨a, b, h⟩
  exact h.2 (congrArg N.need h.1)
```

Primitive difference does not entail indefinite continuation, nor does removing an obstruction automatically produce another obstruction (`separated_no_step`, `self_containing_repertoire_halts`). Either a further consequence of the primitive commitments is derived or a renewal principle is explicitly admitted.

**Candidate origin of natural numbers & `Q-08` narrowing (reporting the retained repertoire):** Begin with no admitted report, require a report of that absence, admit $A$, and retain $A$. Because the repertoire being reported has changed, require an adequate report of the changed repertoire. Under appropriate retention, distinguishability, and renewal terms:

$$
\langle\rangle \rightsquigarrow \langle A\rangle \rightsquigarrow \langle A, B\rangle \rightsquigarrow \cdots
$$

Here the act of reporting changes what must subsequently be reported. Against [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) (`FirstAdmission`), [`lean4/SnKernel.lean`](lean4/SnKernel.lean) and [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) establish the exact `Q-08` terms-to-obstruction chain (`0 sorryAx`, `0 Classical.choice`):

1. **Pre-renewal collision boundary (`SnKernel.lean`, `[]` axioms):** `first_admission_forces_eqO_on_constant_report` shows that any `FirstAdmissionSystem` satisfying `T_report ∧ T_retain ∧ T_distinct ∧ T_renew` induces an `EqO` obstruction against a 1-slot constant report (`first_admission_four_term_independence_bundle` packages the four single-term omission countermodels). In an abstract `EndogenousRegime` (with no `Nat` in `R` or `M`), `minimal_renewal_forces_fresh_report` shows `NovelSummary E L ∧ RenewAt E L` forces `r_new ∉ L`, `minimal_renewal_forces_obstruction_on_collapse` yields `EqO` upon report collision, and `cm_drop_novel_summary_self_containing` drops `NovelSummary` on `[0, 1, 3]`.
2. **Three minimal renewal terms (`SnRenewal.lean`):** Isolating (1) `Tower E L` (retention coherence: each admitted element denotes the summary of the prefix at admission), (2) `LengthSeparating E` (the summary tells repertoires of different lengths apart), and (3) `TowerExpressible E` (`∀ L, Tower E L → RenewAt E L`), `tower_novel` derives `NovelSummary E L` from (1)+(2), `renewal_package_forces_novel_and_renew` yields `NovelSummary E L ∧ RenewAt E L` at every tower stage, `renewal_unbounded` yields pairwise-distinct `FreshChain` towers of every finite `Nat` length, and `package_supplies_first_admission` constructs a `FirstAdmissionSystem` meeting all four terms of `SnArithmetic`.
3. **Bare-mark obstruction & three-term independence (`SnRenewal.lean`):** On any subsingleton carrier—and specifically on the `Unit` mark presentation (`mark_carrier_blocks_renewal`, `subsingleton_blocks_renewal`)—`LengthSeparating` and `TowerExpressible` cannot both hold. Three witness regimes check independence of each term while the other two hold: `mark_sustains_first_step_only` drops `TowerExpressible` (term 3), `mark_const_renews_without_novelty` drops `LengthSeparating` (term 2), and `cm_drop_tower` on `[0, 1, 3]` drops `Tower` (term 1). Therefore `<>` / `Unit` alone does not supply those terms, uniqueness of the 3-term package is not shown, and deriving renewal from bare $\langle\rangle$ stays `OPEN` (`Q-08`).

**Anti-admission, prohibition/withdrawal/readmission calculus (`Q-09`), and the additive law:** If anti-admission can erase previously admitted glyphs, surviving glyph counts need not be additive; we must distinguish $g_{\mathrm{admitted}}$ from $g_{\mathrm{surviving}}$:

$$
g_{\mathrm{surviving}}' = g_{\mathrm{surviving}} + g_{\mathrm{new}} - g_{\mathrm{erased}}.
$$

The additive $S^n$ law above covers the retention-preserving branch (`retention_branch_additive` in `SnKernel.lean`, `erasure_breaks_monotonicity`). For one declared finite universe of glyphs (`Spec G`), [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) formalizes the four-status (`absent`, `admitted`, `withdrawn`, `prohibited`), four-event (`admit`, `withdraw`, `prohibit`, `readmit`) ledger with typed refusals (`Refusal`, leaving the ledger unchanged on refusal), establishing on those declared rules:
- `withdrawal_reversible_prohibition_permanent` and `readmit_zero_fresh`: a withdrawn glyph with admitted dependencies can be readmitted at zero fresh-glyph cost, whereas a prohibited glyph remains prohibited across every `Event` sequence.
- `run_preserves_closed` and `run_keeps_protected`: every admitted glyph keeps its dependencies admitted, and an admitted protected glyph stays admitted.
- `admit_live`, `withdraw_live`, `readmit_live`, `prohibit_live`, and `run_accounting`: per-event `live` counts obey `SnKernel.surviving`, and `live + retired ≤ fresh` holds across every run.
- `demand_erasure_is_not_satisfaction` and `satisfaction_needs_admitted_witness`: withdrawing a demand (`DemandState.withdrawn`) never satisfies it, and satisfaction requires an admitted glyph witness (`bool_run_receipt` and `bool_refusals` check a 2-glyph dependent trace). This formalizes one declared finite calculus (`Q-09`) without claiming uniqueness across alternative erasure rules.

**Complete proposed generative cycle:**

$$
\boxed{
\begin{gathered}
\text{Admission}\\
\downarrow\\
\text{Comparison } (C)\\
\downarrow\\
\text{Witnessed non-sameness } (\neg S(C(\cdot,\cdot)))\\
\downarrow\\
\text{Demand and obstruction } (O)\\
\downarrow\\
\begin{cases}
\text{Remove obstruction},\\
\text{Minimally extend structure},\\
\text{Stuck}.
\end{cases}
\end{gathered}
}
$$

Alongside these three outcomes sits the distinct epistemic state **unresolved**: failing to find a lawful response does not establish that none exists. Neither indefinite progression nor an initial numerical sequence is assumed, and the formal construction introduces successive local presentations with witnessed transitions rather than a completed totality.

**Remaining foundational problem (`Q-08`):**

$$
\boxed{\text{Under what minimal terms does an admission generate an unavoidable new demand?}}
$$

---

## 2. Stepwise Transitions (`Terms` Stated at First Need)

Every transition below states **(1) old report, (2) failed demand, (3) counterexample exposing failure, (4) proposed change with extra `Terms` at first need, and (5) argument that the change works**.

| Transition | (1) Old Report | (2) Failed Demand | (3) Counterexample Exposing Failure | (4) Proposed Change (`Terms` at First Need) | (5) Argument That the Change Works |
| --- | --- | --- | --- | --- | --- |
| **T1. First Reports & Empty Stage** (`SnArithmetic.FirstAdmission`) | Single report on an empty repertoire (`cZero`) or empty starting expression type `Empty`. | Retain the initial report with its original meaning while simultaneously reporting a renewed count (`cOne`) on the retained repertoire, or lift `Empty` into an inhabited `Expr` via `LawfulLift`. | `cm_fa_drop_report_only_singleton` (one-element carrier fails only `Report`; `Retain`, `Preserve & Distinguish`, and `Renew` hold). `cm_fa_drop_report_empty` (empty carrier fails both `Report` and `Renew`). `cm_fa_drop_retain_external` fails only `Retain` and does not state that `T_report` of the empty carrier equals itself. `ch03_empty_stage_blocks_zero_cost_to_unit` blocks a zero-cost total forgetting map from an inhabited `Expr'` into `Empty`. | **First-need `Terms`:** All four first-admission terms (`Report`, `Retain`, `Preserve & Distinguish`, `Renew`) on a supplied carrier; separate initial-admission contract replacing total `Expr' -> OldExpr` forgetting from `Empty`. | Under all four terms, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. |
| **T2. Consecutive Counting Tower** (`Counting`) | Arbitrary finite repertoire `R : List Tally` and its count `repCount R`. | Guarantee that every repertoire's count `repCount R` lies outside `R`, forcing continual growth. | The repertoire `{0, 1, 3}` has `repCount {0, 1, 3} = 3`, which is already a member of `{0, 1, 3}`. | **First-need `Terms`:** Consecutive preserved construction (`tower n` containing `{0, ..., n - 1}`) and natural-number structure (`empty`, `extend`, separation, injectivity, generation). | `repCount_tower`, `tower_mem_iff`, and `not_mem_tower` show `n ∉ tower n` for the consecutive preserved tower while `{0, 1, 3}` remains an explicit boundary witness against unrestricted growth claims. |
| **T3. Stage Capacity & `SubsetSchedule` Fence** (`Framework`, `TowerPolicies`) | Unconstrained numerical field `glyphCount : Nat` or uncapacitated `Expr` with arbitrary schedule counts. | Certify an exact minimum added-glyph cost when resolving `Fin (n + 2)` distinctions from `n + 1` glyphs, or bound arbitrary schedules by `2^S - S`. | `zeroGlyphStage` resolves `Bool` identity at `glyphCount := 0`; `oracle_sum_cheat_blocked_by_zeroCost_surj` shows `E -> E ⊕ (E × Y)` cheats without `zeroCost_surj`; arbitrary schedules fail `2^S - S` outside the subset-naming rule. | **First-need `Terms`:** `(task = Fin (n + 2) separation, allowed reports = injective codes into Fin (cap g), comparison class = LawfulLift with zeroCost_surj & cap(g) = g, cost = addedGlyphs)`; restrict `SubsetSchedule` explicitly to its declared subset-naming family. | `ch03_counting_forces_minimal_lift` attains cost `1` on `Fin (n + 1) -> Fin (n + 2)` under `cap(g) = g` via pigeonhole; `SubsetSchedule` bounds hold cleanly inside its declared subset-naming family (`TowerPolicies.lean`) without overclaiming general `S(n)` schedules. |
| **T4. Arithmetic Carrier Ladder** (`Integers`, `GaussianIntegers`, `GaussianRationals`) | `Tally` (`N`), then `BalInt` (`Z`), then `SnGauss` (`Z[i]`), then `SnGaussRat` (`Q(i)`). | Solve `a + x = b` (`-1` missing from `N`), `x^2 + 1 = 0` (`i` missing from `Z`), `2z = 1` (`1/2` missing from `Z[i]`), or `x^2 = 2` / Heron contraction (`sqrt(2)` missing from `Q(i)`). | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, and Heron `x = 1/10 -> H(x) = 201/20` (residual grows from `199/100` to `39601/400`). | **First-need `Terms`:** Quotient equivalence `(a, b) ~ (c, d) ↔ a + d = c + b` with explicit inverse data in `bInt_sufficient` (rather than `I_inv` alone); chosen root `i^2 + 1 = 0`; nonzero denominators (`SnGauss` integral domain); explicit norm/order/completion terms left outside `Q(i)`. | Each extension supplies the missing algebraic solution while 2-glyph prefix encodings (`Counting`, `Integers`, `GaussianIntegers`, `GaussianRationals`) show that carrier extension alone does not force larger glyph alphabets without a restricted syntax policy. |
| **T5. Report Collisions vs. Witness-Carrying Decoders** (`ReportBoundary`, `TowerPolicies`) | 1-bit colliding report `q : X -> Bool` (`q(x) = q(y) = 0`) while `A(x) != A(y)`. | Recover `A` by post-processing `q` alone (`d ∘ q`), or mistake `SigmaRepImage` for report-only recovery. | Running pair `(x, y)` embedded in `ReportBoundary` (`q(x) = q(y) = 0`, `A(x) != A(y)`); `witness_carrying_image_has_decoder` decodes only because `SigmaRepImage` stores the original input witness. | **First-need `Terms`:** Equality kernel fiber constancy (`∀ x y, q x = q y -> A x = A y`) or an explicit separating coordinate `(q, c)` separating `{x, y}` (`ReportBoundary.lean`). | `ReportBoundary` gives constructive factorization through the equality kernel iff `A` is constant on every `q`-fiber; `witness_carrying_image_has_decoder` is fenced as a stronger input package rather than report-only recovery. |

---

## 3. Running Discriminating Example `(x, y)` at `S(n)`

Transporting the Pre-Genesis pair `(x, y)` from [`ANA-000-PREGEN`](../ANA-000-PREGEN/paper.md) into `ANA-001-SN`:

- **Embedding into `ReportBoundary`:** Map `x` (licensed/live) and `y` (unlicensed/servo) to two inputs colliding under a 1-bit report `q(x) = q(y) = 0`, while the protected answer requires `A(x) != A(y)`.
- **Shared Old Report `R`:** `q(x) = q(y) = 0` (also invariant under swapping `{x, y}` in `CarrierBoundary.lean`).
- **Obstruction (`ReportBoundary.lean`):** Any post-processing `d ∘ q` returns `d(0)` on both `x` and `y`, failing `A(x) != A(y)`. Coarsening `q` cannot remove the collision, and storing `(q x, x)` (`SigmaRepImage.witness_carrying_image_has_decoder`) alters the input interface rather than decoding from `q` alone.
- **Required Repair (`Terms`):** Either add a separating coordinate `c` with `c(x) != c(y)` (for `cap(g) = g` and one-glyph-per-answer `g1_exact_threshold`, distinguishing `n` answers requires `>= n` glyph types) or switch to a declared multi-occurrence word policy (`2`-glyph delimited encoding, costing extra word length instead of fresh glyph types).

---

## 4. Explicit `(Task, Allowed Reports, Comparison Class, Cost Measure)` Bounds & Five-Field Claim Cards

Every minimum or lower bound in `ANA-001` carries its full quadruple:

| Bound / Result | Task | Allowed Reports | Comparison Class | Cost Measure |
| --- | --- | --- | --- | --- |
| `first_four_terms_force_second_distinct_report` | Report empty repertoire then retained-repertoire count | Supplied report carrier under the 4 `FirstReports` terms | Carriers satisfying `Report`, `Retain`, `Preserve & Distinguish`, `Renew` | Distinct report elements (`>= 2`) |
| `ch03_counting_forces_minimal_lift` | Separate `Fin (n + 2)` from `Fin (n + 1)` | Injective codes under `HasCapacity cap` (`cap(g) = g`) | Admissible `LawfulLift`s with `zeroCost_surj` & `Resolves` | `addedGlyphs : Nat` (`= 1`, attained) |
| `g1_exact_threshold` (`docs/ANA-001_Sn.md` §7 Policy 1) | Distinguish `n` distinct answers | Exactly one glyph per answer (`word length = 1`) | Total injections `Fin n -> Alphabet` | Alphabet size `|Alphabet| >= n` |
| `g3_binary_width_lower_bound` (`lean4/SnArithmetic.lean`) | Distinguish `n` answers at fixed width `L` | Fixed-width binary words `Fin L -> Bool` (2-glyph alphabet) | Injections `Fin n -> (Fin L -> Bool)` | Word length `L >= ceil(log_2 n)` (lower bound; matching encoder constructs optimum) |
| `listRep_injective` / `one_glyph_words_exceed_identity_capacity` ([StageCapacityControls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean)) | Distinguish `m` values by length | Length-distinguished 1-glyph words (`a, aa, aaa`) | Unary word encoders (excluded from `HasCapacity id`) | Alphabet size `1` (word length unbounded) |
| `faithful_iff_proper`, `single_edge_minimum_two`, `c5_minimum_three` ([FiniteReportWidth](../../../../fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean)) | Separate demanded pairs `D(x, y)` | Finite proper colorings of demand graph `D` | Report maps satisfying `D(x, y) -> q(x) != q(y)` | Chromatic number (`2` on edge, `3` on 5-cycle `C5`) |
| Canonical coarsest refinement `q*(x) = (q(x), nu(x))` | Preserve fixed start `q` and resolve `nu` | Quotient-factoring reports `r` (`q = f o r`, `nu = g o r`) | Refinements anchored at the actual starting `q` | Realized image size `|im r| >= |im(q, nu)|` |
| 2-glyph prefix encoders (`docs/ANA-001_Sn.md` §7 Policies 2, 5, 7, 9) | Injectively encode `Tally`, `BalInt`, `SnGauss`, `SnGaussRat` | Variable-length delimited words | Prefix-free encoders over `{0, 1}` | Alphabet size `2` (word length unbounded) |
| `SubsetSchedule` (`TowerPolicies.lean`) | Track backlog on subset-naming family | Declared initial seed `S_0` and subset-naming transitions | `SubsetSchedule` family only (fails arbitrary schedules) | Backlog `2^S - S` |

### Five-Field Claim Cards (`ANA001-DEF-01`, `ANA001-FR-01`, `ANA001-FRM-01`, `ANA001-CNT-01`, `ANA001-ALG-01`, `ANA001-RB-01`)

#### Canonical `(C, S)` Obstruction-Guided Definition & Separated-Carrier Countermodel (`ANA001-DEF-01`)
- **Statement:** Under the `(C, S)` comparison-and-sameness discipline, $S(C(a, a)) \land \neg S(C(a, b)) \Longrightarrow a \neq b$ (`distinct_of_receipts`), and `RelO` / `EqO` block descent (`relO_blocks_respecting_factor`, `eqO_blocks_factor`). Defining $S^n := g(P_n)$ with $S^{n+1} = S^n + k_n$ (`S_additive`) under glyph retention separates glyph stock from structural growth (`zero_glyph_growth_step`, $k_n = 0 \not\Longrightarrow P_{n+1} = P_n$), while $X = \{A, B\}, r = \operatorname{id}_X$ supplies a countermodel showing witnessed difference does not generate an obstruction for every need (`separated_no_obstruction`, `separated_no_step`). Under `EndogenousRegime` (`SnKernel`, `SnRenewal`), `(Tower, LengthSeparating, TowerExpressible)` yields `NovelSummary ∧ RenewAt` and unbounded `FreshChain` towers (`renewal_package_forces_novel_and_renew`, `renewal_unbounded`), while subsingleton/`Unit` carriers block `LengthSeparating ∧ TowerExpressible` (`mark_carrier_blocks_renewal`). On a declared finite glyph universe (`SnAntiAdmission`), withdrawal is reversible at zero fresh cost while prohibition is permanent, dependencies/protected glyphs are preserved, `live + retired ≤ fresh`, and demand erasure is not satisfaction.
- **Holds On (Terms):** Declared comparison `C`, sameness `S`, report `r`, need `q`, permitted response class $\mathcal A$, protection commitments, retention-preserving transitions (or declared finite `Spec G` event rules for prohibition/withdrawal/readmission), and `(Tower, LengthSeparating, TowerExpressible)` when invoking `SnRenewal`.
- **Extends / Discharges:** Unifies `ANA-000` `(C, S)` vocabulary with `ANA-001`'s $(P_n, g_n, \delta_n, m_{\mathcal A, c})$ formulation, discharges `Q-10` via [`lean4/SnKernel.lean`](lean4/SnKernel.lean), narrows `Q-08` via [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean), and formalizes one declared finite `Q-09` calculus via [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean).
- **Counterexamples / Excluded Scope:** `separated_no_obstruction`, `separated_no_step`, `mark_carrier_blocks_renewal`, `mark_sustains_first_step_only`, `mark_const_renews_without_novelty`, and `cm_drop_tower` / `cm_drop_novel_summary_self_containing` refute automatic continuation from `<>` / `Unit` or when any renewal term fails; `apart_without_diagonal_no_distinct` blocks `a ≠ b` without `Same C S a a`; `Q-08` (deriving renewal terms from bare `<>`) stays `OPEN`, and `SnAntiAdmission` does not assert uniqueness across alternative erasure calculi.
- **Proof and Receipt Pointers:** Compiled [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`18` `[]`, `1` `[propext]`), [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`), [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) (`22` `[]`, `7` `[propext, Quot.sound]`) under `leanprover/lean4:v4.35.0` (`Init`-only, `0 sorryAx`, `0 Classical.choice`); [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) (`FirstAdmission`); [`lean4/MirrorWitnessTransport.lean`](lean4/MirrorWitnessTransport.lean) (`presentation_ne_of_receipts`); `Aleph.Teaching.related` / `Aleph.RelationLabels.ne_of_noSameness`, `Aleph.Obstruction.{O, O_blocks_factors}`, and `StageCapacityControls.{one_glyph_words_exceed_identity_capacity, zeroCost_can_gain_report_information}`; [`paper_claim_ledger.md`](paper_claim_ledger.md) (`ANA001-DEF`).

countermodel: The two-case presentation $X = \{A, B\}$ with $r = \operatorname{id}_X$ admits witnessed difference yet satisfies $\forall q, \nexists a, b : O_{r, q}(a, b)$ (`separated_no_obstruction`, `separated_no_step`). On the `Unit` mark carrier (`mark_carrier_blocks_renewal`), `LengthSeparating` and `TowerExpressible` cannot both hold; dropping any one of the three renewal terms yields `cm_drop_tower` (`[0, 1, 3]`), `mark_const_renews_without_novelty`, or `mark_sustains_first_step_only`.
obstructs: Inferring unconditional continuation or indefinite generation from bare `<>` / witnessed difference alone, equating zero fresh-glyph cost ($k_n = 0$) with unchanged presentation structure ($P_{n+1} = P_n$), or treating demand withdrawal as satisfaction.

#### First-Report Separation & Empty-Stage Lift Obstruction (`ANA001-FR-01`)
- **Statement:** Under all four first-admission terms on a supplied carrier, `first_four_terms_force_second_distinct_report` forces two distinct reports `r1 ≠ r0`, with the retained report still labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier `cm_fa_drop_report_only_singleton` fails only the report term; retain, distinct, and renew hold. The empty carrier `cm_fa_drop_report_empty` fails both the report term and the renew term. The retain omission `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. A zero-cost `LawfulLift` does not carry an empty expression stage to `Unit` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
- **Holds On (Terms):** Supplied report and label carriers with `cZero ≠ cOne`, in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) namespace `FirstAdmission`.
- **Extends / Discharges:** Keeps the empty carrier as the double failure of report and renew, and uses the one-element carrier to isolate the report term; hands off initial-admission specification to Open Question 1.
- **Counterexamples / Excluded Scope:** Does not construct the initial carrier from nothing (`ANA-000` `OWE-05` stays `OPEN`) and does not claim the 4-term bundle is globally shortest across alternative formulations.
- **Proof and Receipt Pointers:** `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external`, and `ch03_empty_stage_blocks_zero_cost_to_unit` in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §3; [`paper_claim_ledger.md`](paper_claim_ledger.md) (`ANA001-FR`, `ANA001-FRM`).

countermodel: A one-element carrier emitting no initial report satisfies `Retain`, `Preserve & Distinguish`, and `Renew` (`cm_fa_drop_report_only_singleton`). The empty carrier fails both report and renew (`cm_fa_drop_report_empty`). Any inhabited `Expr'` blocks a zero-cost forgetting map into `Empty` (`ch03_empty_stage_blocks_zero_cost_to_unit`).
obstructs: Reading `FirstReports` as constructing a carrier from emptiness, or reusing `LawfulLift`'s total-forgetting map unchanged for initial admission.

#### Attained Cost-One Stage Lift & `SubsetSchedule` Boundary (`ANA001-FRM-01`)
- **Statement:** Under `cap(g) = g` and `zeroCost_surj`, `ch03_counting_forces_minimal_lift` attains exact added glyph cost `1` for lifting `Fin (n + 1)` to `Fin (n + 2)` while preserving prior expressions. Separately, `SubsetSchedule` bounds (`2^S - S`) apply only within the declared subset-naming family (`TowerPolicies.lean`).
- **Holds On (Terms):** Task = resolve `Fin (n + 2)`; allowed reports = `HasCapacity (fun g => g)`; comparison class = admissible `LawfulLift`s with `zeroCost_surj`; cost = `addedGlyphs` (and `SubsetSchedule` assumptions for `2^S - S`).
- **Extends / Discharges:** Separates `Framework.lean` stage capacity from `MSS-N` (`ANA-002-MSSN`) and keeps `ch03_bridge_tower_exact_obstruction`'s arbitrary-to-canonical transport explicitly open (Open Question 2).
- **Counterexamples / Excluded Scope:** `oracle_sum_cheat_blocked_by_zeroCost_surj` blocks smuggled `E ⊕ (E × Y)` capacity; `zeroGlyphStage` resolves `Bool` at `glyphCount = 0` when `HasCapacity` is absent; `SubsetSchedule` fails for arbitrary schedules outside its subset-naming family.
- **Proof and Receipt Pointers:** `Framework.lean`, `TowerPolicies.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§5, 8.

countermodel: Without `HasCapacity`, `glyphCount = 0` resolves `Bool` (`zeroGlyphStage`); without `zeroCost_surj`, `E ⊕ (E × Y)` resolves demands at cost `0`; outside the subset-naming family, schedules need not follow `2^S - S`.
obstructs: Promoting `ch03_counting_forces_minimal_lift` to arbitrary uncapacitated stages or promoting `SubsetSchedule` (`S(n+1) <= 2^{S(n)}`) to a general law for all symbol systems.

#### Consecutive Counting Tower vs. Arbitrary Repertoires (`ANA001-CNT-01`)
- **Statement:** In the consecutive preserved `Tally` construction (`tower n`), `repCount (tower n) = n` and `n ∉ tower n` (`repCount_tower`, `not_mem_tower`). For arbitrary repertoires, self-membership of the count can already hold (`{0, 1, 3}` has `repCount = 3 ∈ {0, 1, 3}`).
- **Holds On (Terms):** `Tally` inductive type (`empty`, `extend`), `Nodup` repertoire lists, and consecutive preserved admission (`Counting.lean`).
- **Extends / Discharges:** Refutes unrestricted "self-counting always forces growth" claims; establishes `g1_exact_threshold` for 1-glyph-per-answer encodings alongside 2-glyph variable-length encoders.
- **Counterexamples / Excluded Scope:** `{0, 1, 3}` refutes unrestricted non-membership; 2-glyph prefix coding refutes any assumption that growing value domains automatically force larger glyph alphabets.
- **Proof and Receipt Pointers:** `Counting.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§4, 7.

countermodel: `{0, 1, 3}` has count `3` already inside `{0, 1, 3}`; variable-length unary prefix coding encodes all of `Tally` using only `2` glyph types.
obstructs: Inferring unbounded alphabet growth or forced new distinctions from arbitrary repertoires or value extensions without fixing syntax and capacity policies.

#### Arithmetic Extension Ladder & Heron Non-Contraction (`ANA001-ALG-01`)
- **Statement:** The constructive ladder `Tally -> BalInt -> SnGauss -> SnGaussRat` adjoins additive inverses, `i` (`i^2 + 1 = 0`), and nonzero inverses (`1/2`), with `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image`, and `snGaussRat_no_sqrt_two` witnessing carrier absences, and `heron_step_residual` proving `(H(x))^2 - 2 = (x^2 - 2)^2 / (4 x^2)` for `x != 0`.
- **Holds On (Terms):** Explicit quotient constructions (`Integers.lean`, `GaussianIntegers.lean`, `GaussianRationals.lean`, and [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean)), explicit inverse data in `bInt_sufficient` (separate from `I_inv`), and nonzero `x ∈ Q(i)`.
- **Extends / Discharges:** Replaces overbroad zero-new-glyph impossibility names with exact image-absence theorems; separates algebraic identity from analytic convergence.
- **Counterexamples / Excluded Scope:** At `x = 1/10`, `H(1/10) = 201/20` and `|H(x)^2 - 2|` increases from `199/100` to `39601/400`; `Q(i)` contains no `sqrt(2)` and does not supply `R_Cauchy` or `C`; `TowerProfiles.zetaAt` is an arbitrary integer map with zero analytic/RH content.
- **Proof and Receipt Pointers:** `Integers.lean`, `GaussianIntegers.lean`, `GaussianRationals.lean`, `TowerProfiles.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §§6, 9.

countermodel: `x = 1/10` yields `H(1/10) = 201/20`, increasing the residual from `199/100` to `39601/400`; 2-glyph prefix encodings represent `BalInt`, `SnGauss`, and `SnGaussRat` without adding glyph types.
obstructs: Reading `heron_step_residual` as convergence, reading `I_inv` as already providing constructive inverse data, or conflating carrier extension with fresh glyph necessity.

#### Report Factorization & Running Pair `(x, y)` Collision (`ANA001-RB-01`)
- **Statement:** On `ReportBoundary.lean`, a decoder `d` with `A = d ∘ q` on the realized image exists iff `A` is constant on every `q`-fiber (`q(x) = q(y) -> A(x) = A(y)`). On the transported running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)`, no post-processing of `q` recovers `A`.
- **Holds On (Terms):** Realized `q`-fibers and equality kernel of `q` (`ReportBoundary.lean`); separated from `SigmaRepImage` (`witness_carrying_image_has_decoder`) and swap-invariant readers (`CarrierBoundary.lean`).
- **Extends / Discharges:** Removes missing legacy shadow-factorization wrappers via six direct self-contained proofs; passes the `(x, y)` collision directly to `ANA-002-MSSN` and `ANA-003-GEN`.
- **Counterexamples / Excluded Scope:** `SigmaRepImage` stores `x` inside the input and therefore does not solve report-only decoding; swap-invariance blocks swap-invariant classifiers (`CarrierBoundary.lean`) while leaving equivariant targets admissible.
- **Proof and Receipt Pointers:** `ReportBoundary.lean`, `CarrierBoundary.lean`, `TowerPolicies.lean` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md) §8.

countermodel: Running pair `(x, y)` with `q(x) = q(y) = 0` and `A(x) != A(y)` fails every decoder `d ∘ q`; bundling `x` in `SigmaRepImage` bypasses the report-only interface rather than solving it.
obstructs: Recovering dropped distinctions by post-processing `q` or treating `witness_carrying_image_has_decoder` as report-only recovery.

---

## 5. Disposition of Earlier & Suite Results

| Result / Item | Status | Notes |
| --- | --- | --- |
| `OWE-05` external semantic license (`ANA-000`) | `OPEN` | `ANA-001` begins from supplied carriers/terms and does not derive them from `<>`. |
| `DER-04` (`MirrorNonIdentification`) | `QUALIFIED` | Two supplied assignments compared; `CarrierBoundary.lean` keeps invariant vs. equivariant readers distinct. |
| `TFQ-0520` (Postnikov `S(n)` identification) & `SnCarrier` formula | `REFUTED` | `snPi0 0 != snPi0 1` and `SnCarrier` mismatch against `1 + g + 3g^2` (tracked in [`ANA-003-GEN`](../ANA-003-GEN/paper.md) §3.3). |
| `SubsetSchedule` (`2^S - S`) | `QUALIFIED` | Bounded strictly to the declared subset-naming family (`TowerPolicies.lean`); fails for arbitrary schedules. |
| `heron_step_residual` | `QUALIFIED` | Algebraic identity only; `x = 1/10` witnesses non-contraction. |
| `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | `QUALIFIED` | Renamed to reflect carrier absence rather than general glyph impossibility (2-glyph prefix codes exist). |
| `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external` | `PRESERVED` | Integrated in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean). The one-element carrier fails only the report term. The empty carrier fails both report and renew. The retain omission fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| `ANA001-DEF-01` certified-step `(C, S)` kernel, renewal terms, and anti-admission calculus (`SnKernel.lean`, `SnRenewal.lean`, `SnAntiAdmission.lean`) | `COMPILED` (`Q-10` `DISCHARGED`; `Q-09` `FORMALIZED` for declared `Spec G`; `Q-08` `OPEN` from `<>`) | Compiled under `leanprover/lean4:v4.35.0`, `Init`-only (`0 sorryAx`, `0 Classical.choice`): `SnKernel` (`18` `[]`, `1` `[propext]`), `SnRenewal` (`2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`), `SnAntiAdmission` (`22` `[]`, `7` `[propext, Quot.sound]`). |
| `ANA-001` Open Questions `Q-01..Q-07` | `OPEN` | Initial admission from `Empty`, arbitrary-stage transport in `ch03_bridge_tower_exact_obstruction`, multi-stage assembly, rival grammar lower bounds, `bInt_sufficient` vs `I_inv`, realized-report representative selection, and analytic completion (`docs/ANA-001_Sn.md` §11). |
| `ANA-001` Open Questions `Q-08..Q-10` | `OPEN` (`Q-08`); `FORMALIZED (DECLARED FINITE CALCULUS)` (`Q-09`); `DISCHARGED` (`Q-10`) | `Q-08` narrowed in [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`mark_carrier_blocks_renewal` shows `<>` / `Unit` does not supply `LengthSeparating ∧ TowerExpressible`); `Q-09` formalized for one declared finite `Spec G` calculus in [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean); `Q-10` discharged by [`lean4/SnKernel.lean`](lean4/SnKernel.lean). |

---

## 6. Verification Summary & Next Priorities

Inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip), `verification/receipt.json` records a `PASS` run under Lean `4.33.0` (`-DwarningAsError=true`): `14` Lean modules (`12` substantive + `2` aggregates), `416` explicit public theorems (`201` empty axioms, `39` `propext`, `42` `Quot.sound`, `134` both; `0` custom/`sorryAx`/`Classical.choice`), `492` Lean-generated support constants (`908` audited total), and `7` passed finite Python check groups (`verify.py`). Separately, [`lean4/`](lean4/lakefile.lean) integrates the 9-module `SnPresentation` Lake package (`SnSyntax.lean`, `SnCarrier.lean`, `SnTheorems.lean`, `SnOffImage.lean`, `MirrorWitnessTransport.lean`, [`SnArithmetic.lean`](lean4/SnArithmetic.lean), [`SnKernel.lean`](lean4/SnKernel.lean), [`SnRenewal.lean`](lean4/SnRenewal.lean), and [`SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean)) under `leanprover/lean4:v4.35.0` (`Init`-only, zero `sorryAx`, zero `Classical.choice`, zero custom axioms). Specifically: `lake build SnKernel` audited `19` declarations (`18` `[]`, `1` `[propext]`, discharging `Q-10`), and `lake build SnRenewal SnAntiAdmission` exited `0` with zero warnings across both new files, auditing `15` declarations in `SnRenewal` (`2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`) and `29` declarations in `SnAntiAdmission` (`22` `[]`, `7` `[propext, Quot.sound]`), while [`code/`](code/.gitkeep) and [`code/test/`](code/test/.gitkeep) await unpacked placement from [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip).

**Next Mathematical Slice Targets** ([`docs/sn_definition_and_review_notes.md` §7](docs/sn_definition_and_review_notes.md#7-source-version-drift-and-next-mathematical-slice)):
1. Keep `(P_n, g_n, delta_n, m_{A,c})` notation aligned with the integrated header of [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean), which assigns `ANA-001` to `S(n)` on `leanprover/lean4:v4.35.0`.
2. Define a single certified demand-response record (starting presentation, demand, permitted responses, preservation terms, resolving witness, and lower-bound certificate).
3. Connect obstructed starting stages directly to their canonical repairs (`Q-02`).
4. Assemble a finite multi-stage development tracking domain transport and retained obligations (`Q-03`), targeting the local optimality form: *"This obstruction, at this presentation, is resolved by this lawful extension, and every cheaper permitted response fails."*
5. Investigate whether any weaker or alternative terms outside `(Tower, LengthSeparating, TowerExpressible)` can arise beyond the `Unit` mark (`Q-08`), and integrate `SnAntiAdmission.Spec` events with `SnKernel.Step` histories if a unified mutable-stage calculus is desired beyond the declared finite `Q-09` model.

---

## 6.1 Canonical scope for the arithmetic and the grammar

`S(n)` in this paper is the stage presentation: how many distinctions the task demands, how many glyph types the alphabet allows, and how many glyph occurrences a word uses. It is not `MSS-N`. A local minimum fixes the starting presentation, the permitted responses, the comparison, and the cost. An encoder that leaves the need unchanged is not a repair, and a repair is not thereby minimal.

`empty_expr_no_lawful_lift_to_unit` says an `Empty` expression stage has no `LawfulLift` onto a stage whose expression type is `Unit`, because `forget` would have to send `()` into `Empty`. That is the first-admission boundary of this contract. It is not a glyph-cost lower bound.

`ch03_counting_forces_minimal_lift` takes one `n` and one `repS : Fin (n + 2) → Fin (n + 1)` and, under `HasCapacity id`, exhibits one `EvolutionStep.minimalLift` with `k = 1`. It does not say that every policy has added glyph cost 1.

On the declared grammar, `L_item_minimum` and `F_item_minimum` attain item count 2, and `L_lex_minimum` and `F_lex_minimum` attain lex cost `(2, 1)`. `L_tied_minimum` attains item count 2 at every positive form arity, and those regimes are not one isomorphism class. The sealed count of three `L` classes and five `F` classes is a bounded executable result under `max_items = 2` and `max_arity = 2`. It was not replayed in this session. It is not an unrestricted Lean enumeration, and it is not a consequence of the S(n) arithmetic ladder.

`neg_one_not_in_tally_image` says this tally embedding misses minus one. It is not a lower bound over all encoders. `heron_step_residual` is an identity in the constructed `Q(i)`. The source comment denies contraction and convergence. Questions `Q-01` through `Q-07` stay `OPEN`. The signed-prime-sum appendix below is external to the ladder. Its cited replay files are not in this checkout.

The running obstruction pattern is equal report and unequal need. The counting lift above is a different contract. It is not the Pre-Genesis indexed pair.

## 7. A signed prime sum at modulus one

*(Separate classical analytic appendix; does not alter the `0 Classical.choice` scope of §§1–6.)*

**Statement** The centered prime sum at modulus one is uniformly bounded for every real cutoff $u\ge0$. With $G(v)=e^{-v^2/4}/\sqrt{4\pi}$ the result is

$$
D(u)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}G(u-\log n)
-\int_1^\infty \frac{G(u-\log x)}{\sqrt x}\,dx,
\qquad \sup_{u\ge0}|D(u)|<\infty .
$$

**Holds On (Terms)** We use the zeta specialization of Alpöge’s proof of Dirichlet GRH, in Sernau’s compact edition (Lean `4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, endpoints `riemannHypothesis` and `riemannZeta_eq_zero_re` in `grh-compact/src/Main.lean`, standard axioms `propext`, `Classical.choice`, and `Quot.sound`). This classical analytic scope is separate from the archived §§1–6 `ANA-001` `S(n)` suite (`0 Classical.choice`). The imported conclusion places every nontrivial zeta zero on $\Re s=1/2$. The remaining analytic inputs are the Gaussian explicit formula and the classical zero count with multiplicity.

The arithmetic saving in the imported proof enters earlier. Two estimates of the same Gram covolume cancel a common height and give `star_inequality`, $m\,\mathrm{remainder}\le (\log b)^2\,\mathrm{budget}$. The choice of scale and an estimate on a window turn this into a one-sided bound $x^{-1/2+8\varepsilon}$ for the proof’s normalized `primeError` at all sufficiently large $x$, for its admissible parameters and $0<\varepsilon<1/100$. The analytic criterion converts that bound into nonvanishing to the right of $1/2$. We use its zeta consequence here. [Covolume comparison, scale and nonvanishing in Lean](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/New/Main.lean#L117-L204)

**Discharges / Extends** Write each distinct nontrivial zero as $\rho=1/2+i\gamma$ with multiplicity $m_\rho$. The explicit formula gives, uniformly for $u\ge0$,

$$
D(u)=-\sum_{\rho}m_\rho e^{-\gamma^2}e^{i\gamma u}+O(e^{-u}).
$$

Each phase has modulus one. The number of zeros up to height $T$, counted with multiplicity at both signs, is $O(T\log(2+T))$ for $T\ge2$. Hence $\sum_\rho m_\rho e^{-\gamma^2}<\infty$, which gives the uniform bound. In particular $\int_N^{N+1}|D(u)|^2\,du=O(1)$ on **every** integer window $N\ge0$. The appendix derives the corresponding bounds for the signed additive shifts and the Möbius sum.

**Counterexamples / Excluded Scope** The laboratory’s independent route asks whether a direct estimate from the prime weights recovers boundedness without invoking the critical-line theorem. A finite divisor test cannot establish such an estimate.

countermodel: Beyond any finite set of probed primes, replace $\log p$ by $2^{-p}\log p$ at each power of $p$. All probed divisor identities survive, while the prime-only mass stays bounded.

obstructs: Agreement on finitely many probes cannot identify the genuine weights throughout an unbounded range of cutoffs.

**Lean / Rust / Receipt Pointers** Separate scope from the §§1–6 `S(n)` archive receipt above; the recorded Rust kernel comparison checks the five public critical-line endpoints against Mathlib (`propext`, `Classical.choice`, `Quot.sound`). The Gaussian formula and its window consequences are derived here in prose. Checked theorem and terms: `experiments/riemann_hypo/docs/grh-replay.md` (not present in this checkout); Rust kernel receipt: `experiments/riemann_hypo/docs/grh-rust-replay.json` (not present in this checkout); [Explicit formula, estimates and counterexamples](docs/signed_sum_audit.md).

---

## 8. Claim-Hygiene Summary

1. **What it supports:** The Aleph statements named in [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv) for empty-expression refusal, one counting lift under `HasCapacity id`, the declared grammar minima, the tally-image gap, and the Heron identity, together with the compiled `(C, S)` certified-step kernel in [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`19` audited declarations, discharging `Q-10`), the `Q-08` 3-term renewal package and `Unit`-mark obstruction in [`lean4/SnRenewal.lean`](lean4/SnRenewal.lean) (`15` audited declarations: `2` `[]`, `1` `[propext]`, `12` `[propext, Quot.sound]`), and the `Q-09` declared finite prohibition/withdrawal/readmission calculus in [`lean4/SnAntiAdmission.lean`](lean4/SnAntiAdmission.lean) (`29` audited declarations: `22` `[]`, `7` `[propext, Quot.sound]`), all under `leanprover/lean4:v4.35.0` (`Init`-only, `0 sorryAx`, `0 Classical.choice`). `MSS-N` stays a different track. §7 stays an external appendix.
2. **What it does not support:** Derivation of `ANA-000` carriers from emptiness, general positive-glyph lower bounds across unrestricted encodings, `SubsetSchedule` bounds outside its subset-naming family, convergence of Heron iteration, constructive `0 Classical.choice` status for §7, local unpacked execution inside [`code/`](code/.gitkeep), any derivation of `(Tower, LengthSeparating, TowerExpressible)` or `NovelSummary`/`RenewAt` from bare `<>` (`Q-08`), uniqueness of the 3-term renewal package, or uniqueness of the declared `SnAntiAdmission` calculus across alternative erasure rules.
3. **Narrowest defensible claim:** The crosswalk gives the canonical Lean statements and their declared terms. Under `leanprover/lean4:v4.35.0` (`Init`-only), `SnArithmetic.lean` establishes the first-report countermodels, `SnKernel.lean` establishes the `(C, S)` certified-step kernel and `separated` countermodel (`Q-10` discharged), `SnRenewal.lean` establishes the `(Tower, LengthSeparating, TowerExpressible)` renewal implications and `Unit` obstruction (`Q-08` still open from `<>`), and `SnAntiAdmission.lean` establishes the declared finite `Spec G` prohibition/withdrawal/readmission properties (`Q-09`); `Q-01` through `Q-08` remain open, and the identification `MSS-2 = S(2)` remains refuted.
4. **Next test needed:** Unpack [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) into `code/`, run `verify.py --lean <lean>` locally, and address `Q-01` (initial admission without unchanged total forgetting), `Q-02` (stage-to-canonical repair transport), and `Q-08` (whether alternative renewal terms exist beyond the `Unit` mark).
