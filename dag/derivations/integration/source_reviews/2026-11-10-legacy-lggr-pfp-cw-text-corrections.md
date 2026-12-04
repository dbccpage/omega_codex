# DAG node text corrections (LGGR / PFP / CW integration, wave A, slice A10)

Date: 2026-11-10. Scope: the `title` and `statement` fields of seven existing nodes in `dag/derivation_dag.json` (DER-51, DER-47, TFQ-0601, TFQ-0608, TFQ-0326, IMG-05, TFQ-0549) and the two mirrored lines of one derivation paper. No status, bucket, edge, Lean file or receipt of these nodes was changed. The nodes have no `notes` field, so the scope notes are appended to `statement`.

Sources: verifier findings from the audit of local_green_global_red_lggr@0b026fac77076df047bcc77f2dfd6533d9e91f11, proposal_fidelity_protocol_pfp@8050c66900899771766f33e8f5fdd200b7dd9120 and the Cognitive Warfare repository @15df75f8c153e30a7f5902447fef7e310ed10b2d (plan and unit maps in `dag/derivations/integration/legacy_2026-11-10/`). Each defect was confirmed against the node's `artifacts.lean_file` before the edit; file and line references below are to the Omega tree at the base commit a1d892f.

Two new statements point at wave A nodes: TFQ-0601 and TFQ-0608 name the node of slice A07 and TFQ-0326 names the node of slice A02. If the DER ids move at merge time these three references move with them.

Checks after the edit: `python3 scripts/validate_derivation_dag.py` passes; no forbidden claim-hygiene word and no dangling node reference; `git diff` on `dag/derivation_dag.json` removes only the title and statement lines listed here, the DERIVED bucket count and one list-closing line of DER-94 (slice A09 appends its check there).

Not changed, and still carrying the old wording: the derivation papers that mirror the other six statements (`dag/derivations/06_wdp/der_47_wdp_root_gauge_normalization_spanning_tree.md`, `dag/derivations/06_wdp/tfq_0549_wdp_degree_k_torsion_balance.md`, `dag/derivations/03_finite_obstruction/tfq_0326_*.md`, `tfq_0601_*.md`, `tfq_0608_*.md`) and the generator scripts that hold the same strings (`scripts/generate_wdp_derivation_papers.py`, `scripts/author_m4_papers.py`). They are outside this slice's listed targets and need a separate approval.

Observed while checking, not edited: in `lean4/ProjectionObstruction/Presheaf/StrictCompletion.lean:31` `diamond_path_independence` returns its own hypothesis; the title of TFQ-0682 says "unconditional" while `regge_bianchi_identity_unconditional` takes `h_linear`; the first sentence of TFQ-0601 (kept from the old text) speaks of saturated chains, while `StrictCompletion.lean` states existence and uniqueness of the composite for one composable pair (lines 16 and 22) and the identity, chain and diamond laws of a given `StrictCompletion` structure (lines 62, 68, 75, 89).

Independent review: a reviewer that did not write the texts checked every clause of the new titles and statements against the Lean files. Its first verdict was REFUTED on one clause of TFQ-0549 (the text said `rp2_column_sum_even` carries the statement that a single-triangle indicator is not an integer coboundary; the theorem states only that the column sums are even). That clause and three wording points (TFQ-0608 "one checked theorem", the DER-53 sentence, the additivity hypothesis in TFQ-0601) were corrected; the texts below are the corrected ones. DER-51, DER-47, TFQ-0326 and IMG-05 were confirmed without change, DER-47 on all 16 theorem descriptions.

## DER-51

Lean file: `fm/lean/Math/WitnessedDifference/Obstruction.lean`

Evidence: `fm/lean/Math/WitnessedDifference/Obstruction.lean:26` defines `abbrev Q1 (d0) := Quot (Repair d0)` with the docstring "The repair quotient `Q1 = C1 / im d0`"; line 45 defines the descended closure map `kappa : Q1 d0 -> C2`; line 66 defines `abbrev H1 ... := {q : Q1 d0 // kappa ... q = 0}`; line 77 `kappa_exact_sequence` states four conjuncts: the inclusion `H1 -> Q1` is injective, its image is the kernel of `kappa`, zero closure charge means every representative is closed, and `kappa` maps onto `im d1`. The old text called the quotient `H1` and wrote the sequence as `ker(kappa) = im(d0)`; neither matches the file. Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:operads/patterns/helpful/markdown/HP_MD_005_induced_cochain_quotient.md` lines 25-27 ("The quotient cochain space is `C1/im(d0)`", "`d1` descends to `bar(d1): C1/im(d0) -> C2`", "First cohomology is `H1 = ker(d1)/im(d0) = ker(bar(d1))`"). The derivation paper `dag/derivations/06_wdp/der_51_wdp_obstruction_cohomology_and_weak_strong_duality.md` mirrors the title (line 75) and the statement (line 83) and was changed in step; its line endings stay CRLF.

Old title:

> Witnessed-Difference Repair Quotient H^1 = C^1 / im(d0), Exact Sequence ker(kappa) = im(d0), Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm

New title:

> Witnessed-Difference Repair Quotient Q^1 = C^1 / im(d0), First Cohomology H^1 = ker(kappa), Exact Sequence 0 -> H^1 -> Q^1 -> im(d1) -> 0, Weak/Strong L1-Linfinity Duality, and Filled-Triangle Operator Norm

Old statement:

> In fm/lean/Math/WitnessedDifference/Obstruction.lean, constructs the Classical.choice-free Lean-core port of the WDP cohomological obstruction calculus: defines the repair equivalence relation Repair d0 and first cohomology quotient H1 d0 = Quot (Repair d0) (mk_repair), shows well-definedness of the coboundary d1 on H1 under d1 o d0 = 0 and the exact sequence ker(kappa) = im(d0) via Quot.ind (kappa_well_defined, kappa_mk, kappa_exact_sequence), establishes cleared-denominator closure-ratio bounds, weak L1-Linfinity duality <z, phi - d0 u> <= ||z||_infty ||phi - d0 u||_1, and strong duality optimality of matching dual certificates (closure_ratio_le_opnorm, closure_ratio_nonneg, closure_charge_le_opnorm_mul_phi, closure_ratio_bound_of_infimum, closure_ratio_signature, sumOver_nil, sumOver_cons, sumOver_add, sumOver_le, mul_le_weight_mul_qabs, dual_certificate_lower_bound, matching_certificate_is_optimal), verifies the filled-triangle exactness, optimal dual witness z = (1, 1, 1), minimum gauge residual Phi_1 = 1, operator norm ||d1||_{1->1} = 1, and induced passive observer norm (tri_d1_d0, tri_dual_annihilates, tri_dual_bounded, tri_dual_pairing, tri_residual_lower_bound, tri_residual_at_witness, tri_closure_charge, tri_dual_linf, tri_closure_ratio, tri_d1_row, tri_d1_row_bounded, tri_d1_opbound, tri_d1_opnorm_least, filled_triangle_signature, observer_passivity_of_infimum, induced_observer_norm_largest_passive, observer_exact_class_stays_exact).

New statement:

> In fm/lean/Math/WitnessedDifference/Obstruction.lean, constructs the Classical.choice-free Lean-core port of the WDP cohomological obstruction calculus: defines the repair equivalence relation Repair d0 and the repair quotient Q1 d0 = Quot (Repair d0), that is C^1 / im(d0) (mk_repair), shows that the closure map d1 descends to kappa : Q1 -> C2 under d1 o d0 = 0 (kappa_well_defined, kappa_mk), defines the first cohomology H1 as the subtype of Q1 on which kappa vanishes, and establishes via Quot.ind the exactness of 0 -> H1 -> Q1 -> im(d1) -> 0: the inclusion of H1 into Q1 is injective, its image is ker(kappa), a class has zero closure charge exactly when every representative is closed, and kappa maps onto im(d1) (kappa_exact_sequence), establishes cleared-denominator closure-ratio bounds, weak L1-Linfinity duality <z, phi - d0 u> <= ||z||_infty ||phi - d0 u||_1, and strong duality optimality of matching dual certificates (closure_ratio_le_opnorm, closure_ratio_nonneg, closure_charge_le_opnorm_mul_phi, closure_ratio_bound_of_infimum, closure_ratio_signature, sumOver_nil, sumOver_cons, sumOver_add, sumOver_le, mul_le_weight_mul_qabs, dual_certificate_lower_bound, matching_certificate_is_optimal), verifies the filled-triangle exactness, optimal dual witness z = (1, 1, 1), minimum gauge residual Phi_1 = 1, operator norm ||d1||_{1->1} = 1, and induced passive observer norm (tri_d1_d0, tri_dual_annihilates, tri_dual_bounded, tri_dual_pairing, tri_residual_lower_bound, tri_residual_at_witness, tri_closure_charge, tri_dual_linf, tri_closure_ratio, tri_d1_row, tri_d1_row_bounded, tri_d1_opbound, tri_d1_opnorm_least, filled_triangle_signature, observer_passivity_of_infimum, induced_observer_norm_largest_passive, observer_exact_class_stays_exact).

## DER-47

Lean file: `fm/lean/WitnessedDifference/RootGaugeNormalization.lean`

Evidence: `fm/lean/WitnessedDifference/RootGaugeNormalization.lean` works on `abbrev Table (V) := V -> V -> Int` (line 14), with `potential root e x := if x = root then 0 else e x root` (line 17) and `normal root e x y := e x y - potential root e x + potential root e y` (line 19). Its 16 checked theorems are at lines 24, 27, 33, 39, 43, 48, 53, 59, 71, 89, 110, 113, 129, 180, 204 and 214. A grep for `tree`, `chord` and `spanning` in the file returns nothing, and no theorem states uniqueness of the potential. The gauge is the star at one root of a complete table, not a spanning tree of a graph. Legacy source for the correct wording: the same PFP pattern file as DER-51 and unit PFP-05 of the integration maps (`dag/derivations/integration/legacy_2026-11-10/units/PFP-05.map.json`).

Old title:

> Witnessed-Difference Rooted Spanning-Tree Gauge Normalization, Fundamental Cycle Basis, and Unique Tree-Zero Gauge Representative

New title:

> Witnessed-Difference Root-Star Gauge Normalization on Complete Integer Tables, Shift Invariance, and Finite Obstruction Certificate

Old statement:

> In fm/lean/WitnessedDifference/RootGaugeNormalization.lean, establishes rooted spanning-tree gauge normalization for 1-cochains, shows that every 1-cochain is gauge-equivalent via a unique rooted 0-cochain potential to a normalized 1-cochain vanishing on all spanning-tree edges, and shows that fundamental chords capture the exact gauge-invariant cycle holonomy.

New statement:

> In fm/lean/WitnessedDifference/RootGaugeNormalization.lean, on complete tables e : V -> V -> Int (every ordered pair, loops included) with a chosen root: the potential reads the column into the root and is zero at the root (potential_at_root, potential_after_shift); the normal form e x y - p x + p y is invariant under every gauge shift e x y + g x - g y (normal_after_shift), vanishes on the column into the root at non-root points (normal_column_at_nonroot), keeps loops, two-way sums and three-term round sums (normal_preserves_loops, normal_preserves_two_way_sums, normal_preserves_round_sums) and is idempotent (normal_is_idempotent); two tables have equal normal forms iff they differ by a gradient, and the normal form is zero iff the table is an exact gradient (equal_normal_iff_gradient_difference, zero_normal_iff_exact_gradient); pullback along any map commutes with shifts, and re-normalization after pullback does not depend on the source root (pullback_shift, renormalize_after_pullback); on tables over Nat below n with root 0 the normal form vanishes iff loops, ascending two-way sums and ascending three-term cycles vanish, iff the table is an exact gradient there (finite_obstruction_certificate_complete, finite_zero_normal_iff_exact_gradient); raising two tables by one potential changes their excess by a gradient and keeps its normal form (raising_changes_excess_by_gradient, raising_preserves_normal). The gauge is the star at one root of a complete table: the module has no spanning tree, tree edge, fundamental chord or cycle basis, and it does not state uniqueness of the potential.

## TFQ-0601

Lean file: `lean4/ProjectionObstruction/Presheaf/StrictCompletion.lean`

Evidence: `lean4/ProjectionObstruction/Presheaf/StrictCompletion.lean` has nine checked theorems (lines 16, 22, 31, 39, 62, 68, 75, 89, 159); a grep for `delta` and `curvature` in the file returns nothing. The identity delta_2 K = 0 is `regge_bianchi_identity_unconditional` at `lean4/ProjectionObstruction/Curvature/ReggeBianchi.lean:26`, which takes the hypothesis `h_linear : forall u v, r10 (u - v) = r10 u - r10 v` on Int-valued maps (node TFQ-0682). Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/covering_edge_descent_claim_ledger.md` row PO001-C11 ("Theorem 3.6: Unconditional Operator Cocycle Identity").

Title: unchanged.

Old statement:

> Every covering-edge assignment extends to a unique strict functorial completion on saturated chains, with composition curvature cochain K satisfying delta_2 K = 0.

New statement:

> Every covering-edge assignment extends to a unique strict functorial completion on saturated chains. This node's module (ProjectionObstruction.Presheaf.StrictCompletion) declares no curvature cochain: the identity delta_2 K = 0 for the composition curvature K is carried, on Int-valued restriction systems whose lowest restriction r_{1,0} respects subtraction, by TFQ-0682 (ProjectionObstruction.Curvature.ReggeBianchi, regge_bianchi_identity_unconditional) and, in quad-restriction form under the same hypothesis on r_{B,A}, by DER-120 (quad_delta2_curvature_eq_zero).

## TFQ-0608

Lean file: `lean4/ProjectionObstruction/Curvature/CurvedDerivation.lean`

Evidence: `lean4/ProjectionObstruction/Curvature/CurvedDerivation.lean:69` `delta2_delta1_eq_commutator_core` takes `h_cancel` (lines 72-78), which is the goal after `dsimp`; the proof at line 82 is `exact h_cancel`. The module's receipt lists this one theorem. The additive derivation is in the new `lean4/ProjectionObstruction/Curvature/CurvatureCochain.lean` (`delta2_delta1_eq_commutator_of_additive`, `cancel_hypothesis_of_additive`). DER-53 holds four `obl_r03_*` theorems (`fm/lean/Math/WitnessedDifference/DiscreteGaussBonnet.lean:151`, 160, 176, 187) that separate the tetrahedral d1 cochain curvature from the equilateral Regge vertex deficit in integer sixth-turn units; they do not concern the delta_2 delta_1 identity, and the new text says so. Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:papers/non_pfp/004_from_covering_edge_descent_complexes_to_functorial_presheaves_and_coherence_defects/lean4/CurvedDerivation.lean` (`delta2_delta1_eq_commutator`, with additivity hypotheses and `abel`) and the claim ledger rows PO001-C12 and PO001-C16.

Title: unchanged.

Old statement:

> In a relational spacetime complex, curvature concentrates on codimension-2 bones, where holonomy deficit angles generate projection friction.

New statement:

> In a relational spacetime complex, curvature concentrates on codimension-2 bones, where holonomy deficit angles generate projection friction. Scope note: this node's Lean module (ProjectionObstruction.Curvature.CurvedDerivation) carries one checked theorem, delta2_delta1_eq_commutator_core, whose hypothesis h_cancel is its own goal after unfolding, so on its own it carries no identity. The derivation of delta_2 delta_1 t = [K, t] from additivity of two maps over Int is carried by DER-120 (delta2_delta1_eq_commutator_of_additive, cancel_hypothesis_of_additive). That additive cochain identity is not a statement about a Regge deficit: DER-53 separates the tetrahedral d1 cochain curvature from the combinatorial Regge vertex deficit (its four obl_r03 theorems), and no deficit angle and no spacetime reading is derived here.

## TFQ-0326

Lean file: `lean4/ProjectionObstruction/DualWitness/WeakDuality.lean`

Evidence: `lean4/ProjectionObstruction/DualWitness/WeakDuality.lean:13` `weak_duality_bound (dual primal : Int) (h_weak : dual <= primal) : dual <= primal := h_weak`. `lean4/ProjectionObstruction/DualWitness/DiscreteLinearSystem.lean:60` declares `weak_duality` as a field of `DualWitnessCertificateCore`. The derivation is in the new `lean4/ProjectionObstruction/DualWitness/GeneralCertificate.lean` (`weak_duality_of_box_cocycle`). Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:papers/non_pfp/001_l1_native_cohomology/lean4/l1c_general_certificate.lean` (`general_finite_certificate_optimality`, `dot_le_weighted_l1_norm`).

Title: unchanged.

Old statement:

> The quotient space Q^1 = C^1 / im(d_0) inherits an exact seminorm Phi_1([H]) = min_T ||H - d_0 T||_{1,w} satisfying weak duality.

New statement:

> The quotient space Q^1 = C^1 / im(d_0) inherits an exact seminorm Phi_1([H]) = min_T ||H - d_0 T||_{1,w} satisfying weak duality. Scope note: in this node's module (ProjectionObstruction.DualWitness.WeakDuality) weak_duality_bound has the form dual <= primal -> dual <= primal, and the weak_duality field of DualWitnessCertificateCore is supplied by whoever builds a certificate. The derivation of dual <= primal from box feasibility and the cocycle condition is carried by DER-115 (weak_duality_of_box_cocycle, DualWitnessCertificateCore.ofBoxCocycle).

## IMG-05

Lean file: none (IMAGINED node)

Evidence: No Omega module derives an obstruction in dimension 6. Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:pfp/infrastructure/yaml/modes/mode_18_mub6_moduli_variety/contract.yaml` rule 3 keeps the complete-set question in dimension 6 "bounded as an open problem" and its winning condition checks candidate triads only; integration units PFP-40 (`mub6-open-bound`), PFP-07 (`mub6-pattern-claims`, a one-line assertion without data that a 4th basis is excluded) and PFP-55 (`mub6-fourier-no-quartet-open`) record the same status. Three mutually unbiased bases exist in dimension 6; whether a fourth exists is open.

Title: unchanged.

Old statement:

> Derive composite system tensor products, finite Weyl-Heisenberg clock-and-shift operators, mutually unbiased bases (including prime-power constructions and dimension-6 obstructions), and non-factorizable joint states.

New statement:

> Derive composite system tensor products, finite Weyl-Heisenberg clock-and-shift operators, mutually unbiased bases (including prime-power constructions; in dimension 6 the existence of 4 MUBs is open), and non-factorizable joint states.

## TFQ-0549

Lean file: `fm/lean/Math/WitnessedDifference/WdpBatch2.lean`

Evidence: `fm/lean/Math/WitnessedDifference/WdpBatch2.lean:408-411` (docstring of `rp2_delta1_double_right_inverse`) says "`H²(RP²; Int) = 0`" and "over `Int`, `δ¹` has a right inverse `(1/2) * rp2DoubleRightInvTable`". The theorem at line 412 decides `rp2Delta1Table * rp2DoubleRightInvTable = 2 * I_10`; `(1/2) * R` is not an integer matrix. `rp2_column_sum_even` (line 423) decides that every column sum of the table is even; `rp2_no_integral_repair_for_single_triangle` (line 437) states `rp2TotalBoundary h != 1` for the definition at line 430, which no theorem ties to the table. Legacy source: `PFP@8050c66900899771766f33e8f5fdd200b7dd9120:workflows/tasks/certified_challenges/c019_h2_obstruction_extension/CHALLENGE.md` line 29 ("Integral extension can fail even when rational extension succeeds: H²(K; Z) can have torsion. For RP², H²(RP²; Z) = Z/2 (Hatcher 2002)."). The Lean docstring is not edited in this slice: the edit changes the source hash, so it needs a new receipt (wave B, slice B12).

Title: unchanged.

Old statement:

> Higher-degree difference operators enforce combinatorial conservation laws and expose non-orientable topological torsion obstructions. Degree-2 nilpotence holds algebraically and $\mathbb{R}P^2$ exhibits a strict half-integer vs integer repair gap.

New statement:

> Higher-degree difference operators enforce combinatorial conservation laws and expose non-orientable topological torsion obstructions. Degree-2 nilpotence holds algebraically and $\mathbb{R}P^2$ exhibits a strict half-integer vs integer repair gap. Correction note: the docstring of rp2_delta1_double_right_inverse in fm/lean/Math/WitnessedDifference/WdpBatch2.lean reads the decided table identity delta^1 * R = 2 * I_10 as H^2(RP^2; Int) = 0 with a right inverse over Int. That reading is false: the identity gives the right inverse (1/2) R over the rationals only, and H^2(RP^2; Int) = Z/2. On the mod-2 side the module states that every column of the 10 x 15 table of delta^1 has an even sum (rp2_column_sum_even) and that the defined total rp2TotalBoundary h differs from 1 for every integer 1-cochain h (rp2_no_integral_repair_for_single_triangle); no theorem ties rp2TotalBoundary to the table, so the reading that a single-triangle indicator is not an integer coboundary rests on an argument the module does not state. The theorem statements are unaffected; the docstring edit is deferred to a later slice because it changes the receipt hash.
