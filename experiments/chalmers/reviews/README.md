# Chalmers Consolidation — External, Red-Team, and Cross-Family PFP Review Summary

**AuthorityEffect:** None.

This document records (1) the initial cross-model mathematical reviews of the v1 Chalmers draft, (2) the Wave 2–3 adversarial red-team audit across [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md) (`36` failure modes), and (3) the live cross-family Proposal Fidelity Protocol (PFP) Symbol-Game countermodel harvest.

---

## 1. Initial v1 Mathematical Reviews (Clock Loop, QGEM Rate, and Linearized Gravity)

- **Three-clock loop (`CH-07`, [`../paper.md`](../paper.md#42-three-labs-can-read-one-loop-phase)):** Sakana Fugu Max and NVIDIA Nemotron derived the single-copy equal-prior discrimination ceiling of $5/8$, with Nemotron supplying the explicit four-outcome local number-preserving measurement $\{|00\rangle, |11\rangle, (|10\rangle \pm |01\rangle)/\sqrt{2}\}$ that attains it. Gemini Carbon identified the stronger two-lab obstruction: tracing out any one lab annihilates $|10\rangle\langle 01|$ and leaves $I/16$ on the surviving block, capping any two labs at $1/2$ under local number conservation, while one lab with unequal elapsed times on its two routes ($\sqrt{3}c/2$ out-and-back in flat spacetime) already realizes the $\pi$ loop. Wave 2A subsequently extended this benchmark to **two copies per edge** ($12$ qubits, $19$ local-number sectors), establishing $(9 + 3\sqrt{2})/16 \approx 0.827665$ via vertex-asymmetric local gauge $D_A = \mathrm{diag}(1, i)$ ([`../code/python/unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py)).
- **Two-mass QGEM calculation (`CH-06`, [`../sources/chalmers_v1/three_family_section_skeleton.md`](../sources/chalmers_v1/three_family_section_skeleton.md)):** Fugu recovered the initial correlation rate $\nu_e = |\delta|/(2\hbar)$. For the illustrative held-branch model, Nemotron identified $0.16929\,\mathrm{s}$ as the half-slope time and $0.33858\,\mathrm{s}$ as the positive root of the quadratic lower window, while missing the certified positive lower bound at $2.50\,\mathrm{s}$: removing commuting single-site $Z$ phase rotations preserves the trace-norm defect and yields $D(2.50\,\mathrm{s}) \ge 0.00913$ for $H/\hbar = 0.05650821(ZI - IZ) + 0.03139345\,ZZ\,\mathrm{s}^{-1}$.
- **Linearized gravity mode check:** Nemotron tested Fugu's proposed identification of a discrete gauge-quotient norm with transverse-traceless wave amplitude. For spatial wavevector $k = (1, 0, 0)$, $h = \operatorname{diag}(0, 1, 1)$ has entrywise distance $2$ from spatial gauge variations and transverse-traceless projection $0$; on a flat constant-time Minkowski slice, the linearized vacuum Hamiltonian constraint enforces $h_{yy} + h_{zz} = 0$, restoring equality strictly for that mode, basis, and norm.
- **v1 manuscript updates:** Gemini's review prompted the paired-sign cancellation argument in the five-spin ring (`CH-05`), consistent negative phase sign $e^{-i\phi_e}$ on clock kets, and explicit separation between physical measurement preservation and the open philosophical bridge ([`../paper.md`](../paper.md#source-and-verification-note)).

---

## 2. Wave 2–3 Red-Team Antibody Audit (`36` Falsifiers in [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md))

Across Waves 2 and 3, every specification, Python verifier, standalone Lean `4.33.0` module, and manuscript section was audited against four structured antibody families:

1. **Statistical & Physical Scenario Antibodies (`AB-PHYS-01` .. `AB-PHYS-12`, derived from [`../sources/qualia_qm_gr_probe/qm_gr_qualia_scenario_review.md`](../sources/qualia_qm_gr_probe/qm_gr_qualia_scenario_review.md)):**
   - Rejects analyzer co-rotation sign/zero errors (`AB-PHYS-01`), loose "sub-microsecond" spacelike claims (`AB-PHYS-02`: $100\,\mathrm{m}$ flat separation requires $|\Delta t| < \approx 0.334\,\mu\mathrm{s}$ and never erases recorded local outcomes), delayed-choice retrocausation rhetoric (`AB-PHYS-03`), $\Psi^-$ anti-correlation misreadings (`AB-PHYS-04`), static-hover vs circular-geodesic / ISCO conflation (`AB-PHYS-05`: $r_A = 16m, r_B = 8m > 6m$), biological neural-tempo myths from coordinate lapse (`AB-PHYS-06`), superluminal discussion windows (`AB-PHYS-07`: Bell certification stays strictly on spacelike apparatus outputs, never communicating ballots), contrast sign/timeout confounds (`AB-PHYS-08`), Franson/postselection loopholes (`AB-PHYS-09`: $S_{\mathrm{post}} = 4$ vs $S_{\mathrm{all}} = 3/2$), cell-prevalence confounds (`AB-PHYS-10`), single-setting vs pair CHSH rotation mix-ups (`AB-PHYS-11`), and stimulus-screened latency bypasses (`AB-PHYS-12`).
2. **Wave 2 Protocol & Arithmetic Antibodies (`AB-WAVE2-01` .. `AB-WAVE2-06`):**
   - **`AB-WAVE2-01` (Travelling-probe signaling loophole):** Contrasts sequential $A \to B \to C$ probe transport ($P_{\mathrm{seq}} = 1$ and exact $32$-cell classical Born mimicry) against spacelike local readouts ($P_L \le 3/4 < (5 + \sqrt{2})/8 = P_Q$) in both [`../code/python/unified_ghz_bell_probe.py`](../code/python/unified_ghz_bell_probe.py) and [`../lean4/GhzBellSeparation.lean`](../lean4/GhzBellSeparation.lean).
   - **`AB-WAVE2-02` (GHZ $s$-branch coherence):** Verifies $s$-indexed scoring for both $s \in \{0, 1\}$ alongside the unconditioned $s$-mixed diagonal control $(10 + \sqrt{2})/16 < 3/4$.
   - **`AB-WAVE2-03` (Hidden-cut quantifier discipline):** Separates $\forall t\,\exists D_t$ ($P_{\mathrm{cut\ known}}^* = 1$, $I(t; s) = 0$) from $\exists D\,\forall t$ ($P_{\mathrm{fixed\ POVM}}^* = (2 + \sqrt{2})/4$).
   - **`AB-WAVE2-04` (Zero-float AST gate):** Enforces zero `float`/`complex` literals across `unified_ghz_bell_probe.py`, `self_awareness_revision_audit.py`, and `check_unified_package.py`.
   - **`AB-WAVE2-05` & `AB-WAVE2-06`:** Enforces `DER-16570` legwise clock calibration, $\le 0.18\,\mathrm{m/s^2}$ accelerometer separation against Rindler mimics, and quarantine of `GR-FOIL` assistant conjectures and `GR-DEF1..6` legacy `.ps1` defects.
3. **Phenomenal, Pullback & Self-Awareness Antibodies (`AB-PHEN-01` .. `AB-PHEN-08`):**
   - Enforces **lexical revision of the word `"glowed"`** rather than bodily recoil (`AB-PHEN-01`), pointwise single-history pullback precision (`AB-PHEN-02`), `Proposition 2` $U \times \{0, 1\}$ survival (`AB-PHEN-03`), `SM` vs `WM` and Step-3 `PresenceBridge` separation (`AB-PHEN-04`), `GR-N2-GATE0` non-collapse (`AB-PHEN-05`), explicit finite defeating mimics with state/bit/entry cost measures (`AB-PHEN-06`), relational tuple binding vs flat adverb bags (`AB-PHEN-07`), and two-sided `NT` discipline (`AB-PHEN-08`).
4. **Governance & Kernel Gates (`AB-GOV-01` .. `AB-GOV-04`):**
   - Automated in [`../code/python/check_unified_package.py`](../code/python/check_unified_package.py): zero forbidden Claim Hygiene vocabulary, strict `Terms` lexicon, `(task, comparison class, cost measure)` lower-bound triples, and direct `lean` `4.33.0` compilation (`69/69` public theorems within `{propext, Quot.sound}`).

---

## 3. Cross-Family PFP Adversarial Harvest (`AB-MINED-01` .. `AB-MINED-06`)

Live Symbol-Game dispatches on [`../packets/chalmers_stalk_adversary.yaml`](../packets/chalmers_stalk_adversary.yaml) and [`../packets/ultimate_mystery_four_pillar_audit.yaml`](../packets/ultimate_mystery_four_pillar_audit.yaml) across `nvidia:minimaxai/minimax-m3.1-flash` and `openai:gpt-6.2-sol` (`effort=high`) surfaced one host-checked classical baseline countermodel and six structural failure modes integrated into Waves 2–3:

- **Host-checked $8$-state classical baseline countermodel (`gpt-6.2-sol`):** On $H = \{0, 1\}^2 \times \{0, 1\}$ with swap $T(a, b, e) = (b, a, e)$ and projections $q_1 = (a, a), q_2 = (b, b), q_3 = (a \oplus b, 1 \oplus a \oplus b)$, deterministic classical evolution already exhibits (i) report-descent collision on $q_1$, (ii) projected non-semigroup composition $R_1 \circ R_1 \ne R_2$, and (iii) locally consistent $3$-patch overlaps with $\mathbb{Z}_2$ cycle holonomy $z \mapsto 1 \oplus z$—with zero Hilbert phases, zero spacetime curvature, zero warrant revision, and invariance under flipping $e \in \{0, 1\}$.
- **Six mined structural guards (`AB-MINED-01..06`):**
  1. `AB-MINED-01`: Right-way `ReportDescent` collision direction ($q(h_1) = q(h_2) \land g(h_1) \ne g(h_2)$, catching `minimax`'s inverted identity-map example).
  2. `AB-MINED-02`: Inhabited conscious realization $(u, v_1) \in U \times_X V$ alongside null-lift testing (`finite_inhabited_pullback_coexistence_and_exclusion`, catching `minimax`'s accidental obligatory-dark pullback).
  3. `AB-MINED-03`: Separation of classical coordinate-chart relabelling ($t$ vs $u = (r/L)t$) from quantum operator incompatibility ($[X_B, Z_B] \ne 0$) and of discrete $\mathbb{Z}_2$ parity cycles from Riemann curvature.
  4. `AB-MINED-04`: Separation of `GR-BIND` relational tuple incidence from first-person phenomenal acquaintance.
  5. `AB-MINED-05`: Separation of `NT` bijective episode reindexing ($|E| \ge 2$, inverted-label symmetry) from `Proposition 2`'s $U \times \{0, 1\}$ absent-qualia extension.
  6. `AB-MINED-06`: Scoping the counterfactual `PERTURB + SELF_AUDIT` pass of `9`-state `M_refl` strictly as defeating the declared fixed-rule and open-loop static-tag mimic classes rather than certifying unbounded open-ended agency or lived consciousness.

---

## 4. Verification Receipts and Four-Point Claim Hygiene Summary

- **Wave 2A algebraic/protocol receipt:** [`../evidence/unified_ghz_bell_probe_receipt.json`](../evidence/unified_ghz_bell_probe_receipt.json)
- **Wave 2B transducer/order/non-collapse receipt:** [`../evidence/self_awareness_revision_audit_receipt.json`](../evidence/self_awareness_revision_audit_receipt.json)
- **Wave 2C standalone Lean `4.33.0` receipt (`69` theorems):** [`../evidence/unified_lean4_receipt.json`](../evidence/unified_lean4_receipt.json)
- **Wave 3 unified package gate receipt:** [`../evidence/unified_package_receipt.json`](../evidence/unified_package_receipt.json)

1. **What this review summary supports:** Independent multi-model mathematical scrutiny, `36` explicit red-team antibodies, and live cross-family PFP countermodel mining shaped and verified the consolidated equations, causal fences, Lean `4.33.0` theorems, and scope boundaries in `experiments/chalmers/`.
2. **What this review summary does not support:** Clearing adversarial review and formal verification gates does not substitute for empirical human/hardware data or resolve the modal status of `Proposition 2`'s dark copy.
3. **The narrowest defensible claim:** Every documented mathematical, causal, lexical, and mimic-inflation failure mode in [`../docs/antibody_catalog.md`](../docs/antibody_catalog.md) is matched by an explicit theorem, exact zero-float Python assertion, or automated Claim Hygiene gate in [`../code/python/check_unified_package.py`](../code/python/check_unified_package.py).
4. **The next test needed:** Re-run `py -3.12 experiments/chalmers/code/python/check_unified_package.py --verify-history` in clean read-only mode to confirm zero regressions across Wave 1, Wave 2, and Wave 3 artifacts.
