# ANA-001-SN Claim Ledger

- **Level ID:** `ANA-001`
- **Status:** `ARCHIVE RECEIPT RECORDED / LEAN4 INTEGRATED` ([`lean4/`](lean4/lakefile.lean) integrates the 5 `SnPresentation` modules from former `education/lean4/`, `SnArithmetic.lean`, and [`SnKernel.lean`](lean4/SnKernel.lean); archived suite modules remain in [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip); cross-linked to [`../CLAIM_LEDGER.md`](../CLAIM_LEDGER.md))
- **AuthorityEffect:** None.

Active mathematical owners are the Aleph rows in [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv). The zip and `SnPresentation` entries below are historical. `Q-01` through `Q-09` stay `OPEN`; `Q-10` is `DISCHARGED` by [`lean4/SnKernel.lean`](lean4/SnKernel.lean). `MSS-2 = S(2)` stays refuted. Reading order is not a proof dependency.

**Notation Fence (`C` and `S`):** Comparison and sameness use `C` and `S` (never `D` and `Z`), matching [`../ANA-000-PREGEN/paper.md`](../ANA-000-PREGEN/paper.md) and [`../CANONICAL_ALEPH_ALIGNMENT.md`](../CANONICAL_ALEPH_ALIGNMENT.md). Bare `S`, `S_R`, and `S_Q` denote sameness predicates; `S(n)`, `S^n`, and `S(h)` (`S_hist` in candidate Lean snippets) denote staged glyph stock and development.

---

## 1. Module & Claim Inventory (`Anomalon/ANA001/`)

Counts below come from `verification/receipt.json` inside [`docs/ANA-001_Sn_Suite.zip`](docs/ANA-001_Sn_Suite.zip) (Lean `4.33.0`, `-DwarningAsError=true`, `416` explicit public theorems + `492` Lean-generated support constants = `908` audited; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms; `verify.py` SHA-256 `6855f498382208e20fe2101d613ebd7ff2e879e740272d6eef090eef0b40a0c9`):

| Claim Band | Unified Spine ID | Owner Module | Key Theorems / Countermodels | Recorded Axiom Footprint | Rust Entry Point / Parity | Notes / Scope Terms |
| --- | --- | --- | --- | --- | --- | --- |
| `ANA001-PRE` | `AC-00-06` | `Prelude.lean` | `IsApart` | None | `MISSING: Lean apartness interface only; finite check in ANA-001_Sn_Suite.zip` | Constructive apartness relation interface. |
| `ANA001-FR` | `AC-01-01` | [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) `FirstAdmission` | `first_four_terms_force_second_distinct_report`, `cm_fa_drop_report_only_singleton`, `cm_fa_drop_report_empty`, `cm_fa_drop_retain_external`, `cm_fa_drop_distinct_rebind`, `cm_fa_drop_renew_one_shot` | None | `MISSING: Python finite_checks.first_admission in verify.py` | Four terms force `r1 ≠ r0` with the retained report labelled `cZero` and the renewed report labelled `cOne`. The one-element carrier fails only the report term. The empty carrier fails both report and renew. The retain omission fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| `ANA001-FRM` | `AC-01-02` | `Framework.lean` | `HasCapacity`, `LawfulLift`, `empty_expr_no_lawful_lift_to_unit`, `ch03_counting_forces_minimal_lift` | None / `propext` | `MISSING: Python finite controls in verify.py & test_chunk2_sn_endogenous.py` | Attained cost-1 lift on canonical `Fin (n+1) -> Fin (n+2)` under `cap(g) = g`; arbitrary-stage transport stays open (`Q-01`, `Q-02`). |
| `ANA001-CNT` | `AC-01-03` | `Counting.lean` | `Tally`, `repCount_tower`, `tower_mem_iff`, `not_mem_tower`, `{0, 1, 3}` counterexample, `g1_exact_threshold`, 2-glyph unary encoder | None / `propext` / `Quot.sound` | `MISSING: Python finite_checks.repertoire_self_counting in verify.py` | Consecutive preserved construction; `{0, 1, 3}` blocks unrestricted self-counting growth claim. |
| `ANA001-INT` | `AC-01-04` | `Integers.lean` | `BalInt`, `bInt_sufficient`, `neg_one_not_in_tally_image`, 2-glyph & 3-glyph encodings | None / `propext` / `Quot.sound` | `engine_kernel::exact` (`BigInt`/`BigRational` substrate) | Resolves `a + x = b`; `bInt_sufficient` takes explicit inverse data rather than deriving it from `I_inv` (`Q-05`). |
| `ANA001-GI` | `AC-01-05` | `GaussianIntegers.lean` | `SnGauss` (`Z[i]`), `imaginary_unit_not_in_integer_image`, `2z != 1`, 2-glyph & 4-glyph encodings | None / `propext` / `Quot.sound` | `engine_wdp::genesis_realification_adapter` | Chosen root `i^2 + 1 = 0`, norm multiplicativity, integral domain; excludes `1/2`. |
| `ANA001-GR` | `AC-01-06` | `GaussianRationals.lean` | `SnGaussRat` (`Q(i)`), zero-divisor countermodel, `half_not_in_gaussian_integer_image`, `snGaussRat_no_sqrt_two`, `heron_step_residual`, 2-glyph & 5-glyph encodings | `propext` / `Quot.sound` | `engine_kernel::square_root_enclosure` + Python `x = 1/10` check | Resolves nonzero division; algebraic `heron_step_residual` separated from convergence (`x = 1/10` grows residual; `Q-07`). |
| `ANA001-TP` | `AC-01-07` | `TowerPolicies.lean` | `CertifiedStage`, `witness_carrying_image_has_decoder`, `SubsetSchedule` bounds & lookahead tie controls | None / `propext` / `Quot.sound` | `MISSING: Python checks in verify.py & test_capacity_pigeonhole_and_frugal_backlog` | Retraction vs. total forgetting map separation; `SubsetSchedule` (`2^S - S`) scoped strictly to its subset family. |
| `ANA001-CB` | `AC-01-08` | `CarrierBoundary.lean` | `swap_is_S2_automorphism`, `swapInvariant_classifier_cannot_separate` | None | `MISSING: Finite control in ANA-001_Sn_Suite.zip` | Fixes invariant-classifier naming; equivariant maps remain admissible where target carries matching swap. |
| `ANA001-RB` | `AC-01-09` | `ReportBoundary.lean` | `shadow_collision_blocks_total_decoder`, `shadow_quotient_descent_iff_fiber_invariance`, `shadow_coarsening_cannot_repair_collision`, `shadow_derived_augmentation_cannot_repair_collision` | None / `Quot.sound` | `engine_wdp::genesis_report_runtime::{evaluate, Decision::Collision}`; `engine_wdp::question_preserving_encoding::check` | Replaces legacy wrappers using equality kernel on realized reports (`Q-06`). |
| `ANA001-OPT` | `AC-01-10` | `PacketContracts.lean`, `TowerProfiles.lean` | `LicensedLift` packet check, `delta_tower_zeta_family_no_authority` (`zetaAt`) | None / `propext` | `MISSING: Optional Lean contracts only` | Isolated under `Anomalon.ANA001.Optional`; establishes no analytic zeta or RH claim (`Postnikov` refutation in `GenesisAtlas.Ch03`). |

---

## 1a. Canonical `(C, S)` Definition & Compiled Certified-Step Kernel (`ANA001-DEF`, `lean4/SnKernel.lean`)

The canonical $S^n$ definition in [`paper.md`](paper.md) §1.1–§1.7 is implemented and axiom-audited in [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`lake build SnKernel`, `leanprover/lean4:v4.35.0`, `Init`-only, `0 sorryAx`, `0 Classical.choice`, discharging `Q-10`). Metatheoretic modeling choices in `SnKernel`—external `Nat` history indexing, `Fin` glyph-slot counting, equality specialization `EqO` alongside `RelO`, and explicit policy/grammar inputs—are not admissions of arithmetic or global identity into the native Cosmos.

| Claim ID | Topic / Construction | Compiled Owner (`lean4/SnKernel.lean` & Counterparts) | Axiom Footprint (`#print axioms`) | Scope & Open Obligations |
| --- | --- | --- | --- | --- |
| `ANA001-DEF-01a` | `(C, S)` comparison, sameness, and `distinct_of_receipts` (`S(C(a, a)) ∧ ¬S(C(a, b)) → a ≠ b`) | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`Same`, `distinct_of_receipts`, `apart_without_diagonal_no_distinct`); [`lean4/MirrorWitnessTransport.lean`](lean4/MirrorWitnessTransport.lean) (`presentation_ne_of_receipts`); [`0.0.2.1.4.RelationLabels.lean`](../../../../fm/lean/Aleph/0.0.2.1.4.RelationLabels.lean) (`ne_of_noSameness`); [`0.0.0.0.6.TeachingInterface.lean`](../../../../fm/lean/Aleph/0.0.0.0.6.TeachingInterface.lean) (`related`) | None (`[]`) | No metric, numerical zero, symmetry, or transitivity required; host equality and negation explicit. |
| `ANA001-DEF-01b` | Report obstruction (`RelO`, `EqO`, `O`) and failed descent | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`RelO`, `relO_blocks_respecting_factor`, `EqO`, `eqO_blocks_factor`); [`0.0.0.0.3.Obstruction.lean`](../../../../fm/lean/Aleph/0.0.0.0.3.Obstruction.lean) (`O`, `RelWitness`, `O_blocks_factors`, `relWitness_blocks_decoder`) | None (`[]`) | `EqO r q a b` blocks `f : R → Q`; `RelO` blocks sameness-respecting descent. |
| `ANA001-DEF-01c` | Certified `Step` record (`Pol : Policy P`, `sufficient`, `necessary`, `priority` for Rule I before Rule II), `History First P`, `S_additive`, and minimal lift | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`Step`, `History`, `S_hist`, `S_additive`, `rule_one_blocks_unnecessary_fresh_glyph`, `first_minimal_lift_step`) | None (`[]`) for `S_additive` & `rule_one_blocks_unnecessary_fresh_glyph`; `[propext]` for `first_minimal_lift_step` | `Q-10` discharged; targets `Q-01`..`Q-03` without closing them; no axiom asserts a successor exists. |
| `ANA001-DEF-01d` | Zero glyph cost vs. structural growth (`k_n = 0 ⊬ P_{n+1} = P_n`) | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`zero_glyph_growth_step`, `zero_glyph_growth_gains_distinction`); [`0.1.5.5.1.StageCapacityControls.lean`](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`one_glyph_words_exceed_identity_capacity`, `zeroCost_can_gain_report_information`) | None (`[]`) | Zero fresh glyphs can still resolve a previously obstructed demand. |
| `ANA001-DEF-01e` | Countermodel to unconditional continuation from primitive difference (`X = {A, B}`, `r = id_X`) | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`separated`, `separated_no_obstruction`, `separated_no_step`, `self_containing_repertoire_halts`) | None (`[]`) | Witnessed difference holds while `∀ q, ¬ ∃ a b, O N a b` and `Step separated N Pol → False`. |
| `ANA001-DEF-01f` | Endogenous renewal boundary (`EndogenousRegime`, `NovelSummary`, `RenewAt`) & `FirstAdmission` bridge | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`first_admission_forces_eqO_on_constant_report`, `minimal_renewal_forces_fresh_report`, `minimal_renewal_forces_obstruction_on_collapse`, `cm_drop_novel_summary_self_containing`, `first_admission_four_term_independence_bundle`); [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) `FirstAdmission` | None (`[]`) | `NovelSummary ∧ RenewAt` forces `r_new ∉ L`; `[0, 1, 3]` refutes dropping `NovelSummary`; deriving `NovelSummary` / `RenewAt` from `<>` stays `OPEN` (`Q-08`). |
| `ANA001-DEF-01g` | Anti-admission & erasure accounting (`g_surviving' = g_surviving + g_new - g_erased`) | [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`surviving`, `retention_branch_additive`, `erasure_breaks_monotonicity`) | None (`[]`) | Retention branch matches `S_additive`; general prohibition/withdrawal/readmission calculus stays `OPEN` (`Q-09`). |

---

## 2. Renamed / Corrected Claims in This Revision

| Previous Upload Name / Issue | Updated Name / Fix in `ANA-001_Sn_Suite.zip` | Reason |
| --- | --- | --- |
| Empty-carrier omission example for term 1 | `cm_fa_drop_report_only_singleton` and `cm_fa_drop_report_empty` in [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) | The empty carrier fails both the report term and the renew term. The one-element carrier isolates the report term: retain, distinct, and renew hold. `cm_fa_drop_retain_external` fails only retain and does not state that `T_report` of the empty carrier equals itself. |
| Empty-stage premise in lift example | `empty_expr_no_lawful_lift_to_unit` | Replaces untenable start premise with total-forgetting obstruction into `Empty`. |
| Three zero-new-glyph impossibility names | `neg_one_not_in_tally_image`, `imaginary_unit_not_in_integer_image`, `half_not_in_gaussian_integer_image` | Actual theorems witness absence from earlier value carriers, not impossibility across all encodings. |
| Unmarked input-carrying decoder | `witness_carrying_image_has_decoder` | Clarifies decoder reads bundled input rather than reconstructing from report alone. |

---

## 3. Open Frontier Obligations (`ANA-001`)

1. **`Q-01` Initial admission transition:** Connect empty expression carrier admission to later refinement without reusing an unchanged total forgetting map.
2. **`Q-02` Obstruction-to-repair transport:** Relate arbitrary obstructed stages to the canonical repaired stage in `ch03_bridge_tower_exact_obstruction`.
3. **`Q-03` Multi-stage evolving system:** Assemble finite stages, inclusions, demand transport, and capacity certificates into one tower excluding stationary blind towers.
4. **`Q-04` Rival grammar/reader lower bounds:** Quantify over competing encoders/readers to establish positive fresh-glyph minima for sign, `i`, and fraction policies.
5. **`Q-05` Constructive inverse extraction:** Align `bInt_sufficient` assumptions with `I_inv` or extract inverse operations constructively.
6. **`Q-06` Realized-report quotient decoding:** Supply explicit representative/output assumptions on actual realized reports without bundling input witnesses.
7. **`Q-07` Separated analytic completion (future level):** Formalize seed, norm/order, and convergence bounds separately from the `Q(i)` algebraic identity.
8. **`SnArithmetic.lean` header:** [`lean4/SnArithmetic.lean`](lean4/SnArithmetic.lean) assigns `ANA-001` to `S(n)` on the pinned toolchain `leanprover/lean4:v4.35.0`, in agreement with [`paper.md`](paper.md) and [`docs/ANA-001_Sn.md`](docs/ANA-001_Sn.md). The first-admission theorems named in `ANA001-FR` are proved in that file.
9. **`Q-08` Endogenous renewal (origin of the generator):** Narrowed by [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`minimal_renewal_forces_fresh_report`, `cm_drop_novel_summary_self_containing`, `first_admission_forces_eqO_on_constant_report`): `NovelSummary ∧ RenewAt` forces `r_new ∉ L`, while `[0, 1, 3]` fails `NovelSummary`. Deriving `NovelSummary` and `RenewAt` (or minimal terms generating them) from bare `<>` stays `OPEN`.
10. **`Q-09` General anti-admission / erasure calculus:** Formalize prohibition vs. withdrawal (`g_surviving' = g_surviving + g_new - g_erased`, extending the boundary check `erasure_breaks_monotonicity` in [`lean4/SnKernel.lean`](lean4/SnKernel.lean)), readmission rules, dependent admissions, surviving protected commitments, and the rule excluding demand erasure from automatically counting as demand satisfaction.
11. **`Q-10` Certified-step kernel compilation & axiom audit (`DISCHARGED`):** Compiled and axiom-audited in [`lean4/SnKernel.lean`](lean4/SnKernel.lean) (`lake build SnKernel` under `leanprover/lean4:v4.35.0`, `Init`-only, `18` declarations with `[]` axioms, `first_minimal_lift_step` with `[propext]`; `0 sorryAx`, `0 Classical.choice`, `0` custom axioms).

## 3a. Review-Note Bindings (`docs/sn_definition_and_review_notes.md`)

Cross-references cataloged in [`docs/sn_definition_and_review_notes.md`](docs/sn_definition_and_review_notes.md) (source review of commit `370f215ab3a57705c43fc4b6fc60e21d65e5dc09`):

| Topic / Control | Lean / DAG / Prose Owner | Scope / Parity Note |
| --- | --- | --- |
| Fixed-width binary word length vs. 2-glyph alphabet | `SnArithmetic.lean` (`g3_binary_width_lower_bound`, line 1204) | Lower bound on bit positions `L` (`2^L < n`); matching encoder gives attained optimum. |
| 1-glyph length-coded words vs. `HasCapacity id` | [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`listRep_injective`, `one_glyph_words_exceed_identity_capacity`) | Shows 1-glyph words (`a, aa, aaa`) encode `Fin m` injectively while violating `HasCapacity id`. |
| Zero glyph cost with new report information | [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`zeroCost_can_gain_report_information`) | Separates glyph stock `g = 2` from observation/procedure information (`q(x) = false` -> `q'(x) = x`). |
| Graph-coloring minimum width & `EvolutionStep` | [finite report widths](../../../../fm/lean/Aleph/0.2.1.3.0.FiniteReportWidth.lean) and [stage capacity controls](../../../../fm/lean/Aleph/0.1.5.5.1.StageCapacityControls.lean) (`faithful_iff_proper`, `single_edge_minimum_two`, `c5_minimum_three`, `EvolutionStep`) | Demand graph edges force chromatic bounds (`2` on edge, `3` on `C5`); `eliminate` / `minimalLift` / `stuck` mirror `{0, k>0, inf}`. |
| Two boxed governing laws | [`tfq_0510_sn_two_boxed_laws.md`](../../../../dag/derivations/05_mssn_sn/tfq_0510_sn_two_boxed_laws.md) | Design requirements on continuation requests and response grammars; no general enforcing Lean checker yet. |
| Physics E20 observer completion (`V = Q^3`) | [`tfq_0526_sn_e20_observer_completion.md`](../../../../dag/derivations/05_mssn_sn/tfq_0526_sn_e20_observer_completion.md) | Written mathematical example (`ker(V/B -> W/q(B)) ~= K/(K cap B)`); no Lean or Rust verification in that strand yet. |
| Agentic protected-answer transport | [`tfq_0519_sn_protected_answer_transport.md`](../../../../dag/derivations/05_mssn_sn/tfq_0519_sn_protected_answer_transport.md) | Separates record recovery, protected-answer compatibility, new-demand resolution, and transition preservation. |

## 4. Analytic appendix at modulus one

| Result | Terms and status |
| --- | --- |
| Sharp dyadic sum | Exact signed Möbius tail and Mellin zero-detection implication in the appendix; the classical RH consequence $B(x)=O(\sqrt{x}\log^2(2x))$ from $\psi(x)-x$ is not re-derived in the appendix, and a direct prime-side derivation from this tail remains open here. |
| Gaussian-centered sum | Prose derivation of the exact growth exponent $\sup_\rho\Re\rho-1/2$ using the zeta functional equation, partial fractions and zero counting. The checked critical-line theorem (`riemannHypothesis`, `riemannZeta_eq_zero_re`, axioms `propext`, `Classical.choice`, `Quot.sound`) sets the exponent to zero. The endpoint gives $D(u)=O(1)$, bounded unit-window energy for every $N\ge0$, and the two localized estimates. |
| Positivity | A smooth compactly supported test refutes the prime-only inequality in the appendix. On the checked critical-line theorem, the zero side of the completed Weil form becomes a sum of nonnegative squares for admissible tests (classical consequence outside the appendix's conditional section); a direct arithmetic positivity derivation remains a separate question. |

The [signed-sum appendix](docs/signed_sum_audit.md) gives the Gaussian derivations, the corrected Vaughan identity, the counterexamples, and the scope of the finite and quotient-height receipts. The Lean counts in §1 belong to the archived suite (`0 Classical.choice`).
