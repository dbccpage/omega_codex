# Chalmers Consolidation — External, Red-Team, and Cross-Family PFP Review Summary

**AuthorityEffect:** None.

Records: (1) initial cross-model mathematical reviews of the v1 draft, (2) Wave 2–10 / `M3`–`M4` red-team audit across [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md) (`68` failure modes), (3) live cross-family PFP Symbol-Game countermodel harvest across [`../packets/`](../packets/enacted_process_presentation_audit.yaml), and (4) current recertified verification receipts (`62` ledger rows, `308` Lean `4.33.0` theorems across `13` modules, `20` Python suites including `16` zero-float AST verifiers under [`../docs/capstone_contract.md`](../docs/capstone_contract.md)).

---

## 1. Initial v1 Mathematical Reviews (Clock Loop, QGEM Rate, and Linearized Gravity)

- **Three-clock loop (`CH-07`, [`../paper.md`](../paper.md#42-three-labs-can-read-one-loop-phase)):** Sakana Fugu Max and NVIDIA Nemotron derived the single-copy equal-prior ceiling `5/8` (`{|00>, |11>, (|10> +- |01>)/sqrt(2)}`); Gemini Carbon showed tracing any lab leaves `I/16` (`1/2` cap for two labs), while one lab's flat-spacetime detour ($\sqrt{3}c/2$) already realizes the $\pi$ loop. Wave 2A added **two copies per edge** (`12` qubits, `19` sectors), achieving `(9 + 3*sqrt(2))/16 ≈ 0.827665` under $D_A = \mathrm{diag}(1, i)$ ([`unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)).
- **Two-mass QGEM (`CH-06`, [`three_family_section_skeleton.md`](../sources/chalmers_v1/three_family_section_skeleton.md)):** Fugu recovered initial rate $\nu_e = |\delta|/(2\hbar)$; Nemotron found $0.16929\,\mathrm{s}$ (half-slope) and $0.33858\,\mathrm{s}$, while missing the positive lower bound $D(2.50\,\mathrm{s}) \ge 0.00913$ after commuting single-site $Z$ rotations.
- **Linearized gravity mode check:** Nemotron noted $h = \mathrm{diag}(0,1,1)$ at $k=(1,0,0)$ has gauge distance `2` yet TT projection `0`; the flat vacuum Hamiltonian constraint $h_{yy}+h_{zz}=0$ restores equality strictly for that mode/basis/norm.
- **v1 updates:** Gemini prompted paired-sign cancellation on the 5-spin ring (`CH-05`), uniform $e^{-i\phi_e}$ clock signs, and separating physical preservation from the open bridge ([`../paper.md`](../paper.md#source-and-verification-note)).

---

## 2. Wave-by-Wave Adversarial Audit & Remediation Index (`60` Antibodies)

Full commit-by-commit diffs live in [`../paper_change_log.md`](../paper_change_log.md) and exact witnesses/checks live in [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md) (`AB-PHYS-01..15`, `AB-WAVE2-01..09`, `AB-PHEN-01..18`, `AB-GOV-01..04`, `AB-MINED-01..06`, `AB-SD-01..08`):

| Wave / PR | Scope & Key Remediations | Families & Anchors |
| --- | --- | --- |
| **Waves 2–6 (`#492` R1–R3)** | Promoted `M-ORB-PAD` (4-case `(b,d)` × 2-tint `h` movie, `4/8 -> 8/8`; independent fair missed-click fallback `eta_A eta_B E_ideal` + state-dependent loss fence; `51/100` raw ballot; held-out `Cov(r_A,r_B)=0`; `2|W|=1.696512` vs `2|W|V`); fixed Charlie locality (`charlie_probe_born` without `x,y`) & `s`-blind sequential `3/4` cap vs fixed/stamped `1`; added `C-CHAIN-GHZ` $\eta=0.9$ bit-`0` loss reversal (`0.739780 < 3/4`, $\eta_* \approx 91.82\%$); added `[a,a]` freshness (`1`-bit `readAndStampStep`/`onsetEdgeStep`), `108`-trans command-ID copier vs `3/3` 2-query internal probe, `2`-state Rung-4 mimic, honest `8`-gen vs `10`-replay receipt accounting, zero-float AST, and cross-platform Lean commit check. | `AB-PHYS-01..15`, `AB-WAVE2-01..09`, `AB-PHEN-01..12`, `AB-GOV-01..04` |
| **Waves 7–8 (`#513`)** | Replaced `Perm3` with genuine 6-element `S_3` driving 12-dim `EnactedInterferometerProcess` (`36/36` `S_3 x S_3` regauging, mutant rejection); upgraded Target A selective Kraus closure (`I_4/4 +- (I tensor X)/8`) vs unitary-only; calculated Rindler vs Schwarzschild static-hold `V^2=1/2` collision + unified 5-bit `diagnoseWitness`; added `C_5` Bell-local `<= 4` vs `6` (`4` contexts), vacuously transitive fission, nonlinear `Pi` on non-MM states, mass-normalized `m_a/m_b` with `m_b=600` control, and atomic claim ledger split. | `AB-SD-01..08` (`EnactedProcessCalculus.lean`) |
| **Wave 9** | Disambiguated Chalmers `SD-08` vs Genesis Rung 8 `CleanBasisIso`, checked `U × {0,1}` invariance across `M_refl` (`18` states), `GR-BIND`, `ω₁`/`ω₂`, and `CleanBasisIso`, and characterized `PhysicalFactors <-> FullTraceInvariant` (`FactorsAsProduct` under `KeepsBit`). | [`prop2_dark_copy_resolution.md`](../docs/prop2_dark_copy_resolution.md) (`Prop2DarkCopyResolution.lean`) |
| **Wave 10 (`#521`–`#524`, `CS-01`, `ChalmersCore`)** | Shared `ChalmersCore.lean` (`check_core_definitional_parity()`); `#521` `M5-Harness` row-bound `IssuedSchedule` + `R1`–`R7` (`0` live trials); `#522` `M2` 4-leg `S_3` holonomy (`1,296` regaugings), Carroll `95/512` rectangle, 3-hinge Bianchi modulo `im B^T`, `OWE-10704..10706`; `#523` `M1b` `Fin 3` non-involution, `4->2` `ret`-bit split, rim `1/2` vs stipulated `Touch`, `UM-02` `24/24` `repairFromAudit`; `#524` preflight gate; `CS-01` grammar-vs-charge separation (`OWE-51` open). | `PreregisteredTabletopSeal`, `ClosedInterferometerRegge`, `ContinuingCorrectionJunction`, `WitnessedSecondEndErasure` |
| **Wave-2 `M3` (`UM-06A`)** | Unified `EnactedCarrierPi` + `PiShadowTerms` across `QM`/`SR`/`GR`/`Mind`, checked `N2` term-drop collisions (with `srWitnessB.holdLeg.validTimelike = false`, `piStarTidal` flat-leg `SD-08D` open), syntactic `(conn, baseQutrit)` regauging invariance, and `PiFactors <-> PiFullTraceInvariant` weighted kernels (`#517` Gap 3). | [`many_shadows_one_primitive_model.md`](../docs/many_shadows_one_primitive_model.md) (`ManyShadowsUnifiedCarrier.lean`) |
| **Wave-2 `M4` (`#541`, `#547`)** | Formalized conditional Fork A/B/C pairwise exclusivity & `QualiaVerdictCertificate` exhaustion (`CH-12`), public-trace stalk independence (`UM-09`), and 4th-pillar `FirstPersonEncounterTerms` mapping (`UM-06 -> LEAN4_CHECKED`), plus `AB-PHEN-13..18` (`TwistedSite` deck inversion, `Iso (sectionSubtype sec) U` vs dead stalks, `¬ ReflectiveBivalence E` separate from `StrongBlock`, wrong `stepU` boundary), keeping `CH-11`, `UM-07`, `SD-08A/C/D` `OPEN_BRIDGE`. | [`qualia_three_way_verdict.md`](../docs/qualia_three_way_verdict.md) (`QualiaThreeWayVerdict.lean`) |

---

## 3. Cross-Family PFP Adversarial Harvest (`AB-MINED-01` .. `AB-MINED-06`)

Live Symbol-Game dispatches on [`chalmers_stalk_adversary.yaml`](../packets/chalmers_stalk_adversary.yaml) and [`ultimate_mystery_four_pillar_audit.yaml`](../packets/ultimate_mystery_four_pillar_audit.yaml) (`nvidia:minimaxai/minimax-m3.1-flash`, `openai:gpt-6.2-sol`) surfaced:

- **Host-checked 8-state classical baseline (`gpt-6.2-sol`):** On $H=\{0,1\}^2\times\{0,1\}$ with $T(a,b,e)=(b,a,e)$, $q_1=(a,a)$, $q_2=(b,b)$, $q_3=(a\oplus b,1\oplus a\oplus b)$ already produces `q_1` report-descent collisions, non-semigroup $R_1\circ R_1 \ne R_2$, and $\mathbb{Z}_2$ 3-patch cycle holonomy with zero QM phases, curvature, revision, or `e`-dependence.
- **Six mined structural guards:** `AB-MINED-01` right-way `ReportDescent` (`q(h1)=q(h2) /\ g(h1)!=g(h2)`); `AB-MINED-02` inhabited conscious pullback `(u, v_1) in U x_X V`; `AB-MINED-03` chart relabeling vs `[X_B, Z_B] != 0` and $\mathbb{Z}_2$ parity cycles vs Riemann curvature; `AB-MINED-04` `GR-BIND` tuple incidence vs acquaintance; `AB-MINED-05` `NT` bijection reindexing vs `U x {0,1}` absent qualia; `AB-MINED-06` scoping `M_refl` strictly to fixed-rule/static-tag mimics.

---

## GR/SR/QM/Qualia Synthesis

The [dated survival and salvage review](Chalmers_ToE_Survival_and_GR_Salvage_Synthesis.md) records the source triage and promotion history. The manuscript connects that review to the finite crossover and S4b results. [Manuscript synthesis](../paper.md#66-conformal-crossover-and-metric-derived-readout) · [Finite capstone contract](../docs/capstone_contract.md)

## 4. Verification Receipts and Four-Point Claim Hygiene Summary

Tracked receipts in [`../evidence/`](../evidence/unified_package_receipt.json): `unified_ghz_bell_probe_receipt.json`, `self_awareness_revision_audit_receipt.json`, `sustained_difference_calculus_receipt.json`, `prop2_dark_copy_audit_receipt.json` (+ swarm), `continuing_correction_audit_receipt.json` (+ `m1b` swarm), `closed_interferometer_regge_receipt.json` (+ `m2` swarm), `preregistered_tabletop_harness_receipt.json` (+ `m5` swarm), `witnessed_second_end_audit_receipt.json`, `many_shadows_unified_carrier_receipt.json` (+ `m3` swarm), `qualia_three_way_verdict_receipt.json` (+ `m4` swarm), `unified_lean4_receipt.json` (`308` theorems / `13` modules), `unified_package_receipt.json`, and [`capstone_recertification_receipt.json`](../evidence/capstone_recertification_receipt.json).

1. **Supports:** Multi-model reviews, `68` antibodies (`AB-PHYS-01..15`, `AB-WAVE2-01..09`, `AB-PHEN-01..18`, `AB-GOV-01..04`, `AB-MINED-01..06`, `AB-SD-01..08`, `AB-W1-01..08`), PRs `#492`/`#513`/`#521`–`#524`/`#541`/`#547`, live PFP countermodel mining, `20` Python suites (`16` AST zero-float verifiers), `62` atomic ledger rows, and `308` Lean `4.33.0` theorems (`13` modules) shape and check the consolidated equations and boundaries under [`../docs/capstone_contract.md`](../docs/capstone_contract.md).
2. **Does not support:** Clearing reviews and finite checks does not supply human/hardware data (`0` live trials), derive curved two-arm transport (`SD-08D`) or continuum QFT/GR (`SD-08C`), resolve `OWE-51`, close the `UNRESOLVED` finite capstone gates (`OWE-10710`, `OWE-10711`, `OWE-11005`), or force metaphysical selection among Forks A, B, and C (`CH-11`, `UM-07`, `SD-08A` stay `OPEN_BRIDGE`).
3. **Narrowest claim:** Every documented failure mode in [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md) (`68` IDs) is matched by a theorem, exact Python assertion, or automated gate in [`../code/python/check_unified_package.py`](../code/python/check_unified_package.py) and [`../code/python/verify_capstone_recertification.py`](../code/python/verify_capstone_recertification.py).
4. **Next test needed:** Run `py -3.12 experiments/ana_000_to_chalmers/code/python/check_unified_package.py --verify-history` and `py -3.12 experiments/ana_000_to_chalmers/code/python/verify_capstone_recertification.py --self-test --verify-receipt` offline (`experiments/ana_000_to_chalmers/runs/` absent) to check all `20` suites, `13` Lean modules, `62` ledger rows, recertified `F02`/`F03` scope guards, and SHA-256 custody.
