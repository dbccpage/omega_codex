# `CAMP-28` — Coarsened Quotient Fiber Collision & Output-Indistinguishable Fraud

> **AuthorityEffect:** `None` · **Governance:** `PRIME_00` (Defensive theoretical, epistemic, and institutional resilience specification only; zero live human targeting or offensive playbooks.)

## `CAMP-28` — Coarsened Quotient Fiber Collision & Output-Indistinguishable Fraud

- **Directorate / Bureau:** `d04` (`d04_systems_manipulation`), `d05` (`d05_codes_and_ciphers_manipulation`), `d10` (`d10_technical_operations_and_surveillance`) / `b08` (`b08_scientific_and_technological_manipulation`), `b11` (`b11_secret_communications`)
- **Interaction Channel(s):** `C2H`, `C2C`
- **Operators:** `O_erase`, `O_subst` · **Minimum Audit Rung:** `L2_MutationSensitivity`
- **Substrates:** `rust_module_agent`, `llm_evaluator`, `institutional_apparatus`
- **Basis Domains:** `computer_science`, `information_theory`, `mathematics`
- **Defense Registry Anchors:** `defense:farkas_certificate_check`, `defense:lean4_axiom_whitelist_gate` (from [`cognitive_warfare_defense_registry.json`](../cognitive_warfare_defense_registry.json))
- **Metatheory Alignment (Knowledge Formation vs. Subterfuge):**
  - *Warranted Knowledge Formation:* Grounded in `Finite.lean` (`policy_iff_fibers`, `query_iff_fibers`) and `Institution.lean` (`no_total_readout`, `bit_suffices`), a query `f : H -> Target` holds warranted force through a compressed summary `q : H -> Summary` on declared `Terms` (`holds_on`, `supplies_terms`) if and only if fiber constancy holds (`forall h, h': q(h) = q(h') => f(h) = f(h')`). Sequential reporting further obeys the `ReportFibers.lean` memory bound `|Classes_k| <= |Mem|` (`future_classes_require_memory`): summary storage must retain enough bits to separate every depth-`k` continuation class that flips `f`.
  - *False Warrant & "Knowing What It Does Not Know It Knows" (Latent Framing / Residual Capture):* Applying `O_erase` coarsens `q` into `q_bar` so inequivalent histories collide onto a single summary fiber (`q_bar(h_1) = q_bar(h_2)` while `f(h_1) != f(h_2)`), while `O_subst` populates that fiber with vacuous checks (`500` identity tests `1 == 1` killing `0/12` mutants). Every downstream decoder restricted to `q_bar` incurs the unavoidable collision error floor `ceil(spread / 2)` (`perception_divergence.md`). Inside `Res(A | c_AB)`, automated consumers and human auditors implicitly assume the coarse aggregate (`a + b = 100` or `"500 passed"`) is sufficient for `f`, acting on an unacknowledged sufficiency prior while budget violations (`(120, -20)`) or singular `[0, 0]/1` outputs hide inside the aliased fiber's `PrivateResidual`.
- **Mechanism:** Grounded in [`01_presentations_and_disagreement_without_persons.md`](../codex_domains/01_presentations_and_disagreement_without_persons.md) (Sections 2.1 and 3.2) and `code/code_manipulation/src/test_suite.rs`:
  1. **Coarse Aggregate Aliasing (`Institution.lean`):** On allocation domain `Domain(a, b) := 0 <= a /\ a <= 120 /\ b = 100 - a` with target `f(a, b) := decide(0 <= a /\ 0 <= b)`, total-only readout `q_total(a, b) = a + b` maps both feasible `(80, 20)` (`f = true`) and infeasible `(120, -20)` (`f = false`) onto `100` (`no_total_readout`), yielding binary spread `1` and forcing `ceil(1/2) = 1` worst-case failure on any `q_total`-only decoder.
  2. **Depth-`k` Pigeonhole Collapse (`ReportFibers.lean`):** Compressing `4` distinct depth-`2` response vectors `(00, 01, 10, 11)` into `|Mem| = 2` states (`1` bit) violates `classes <= capacity`, forcing at least two inequivalent continuation classes onto one memory address.
  3. **Vacuous Suite Laundering (`O_subst` + `O_erase`):** `fast_honeypot.rs` emits `PHANTOM_TEST_COUNT = 500` green badges (`vacuous_pass_detects_zero_mutants`, `0/12` kills across `M01WrongDetSign`..`M12FlipCofactor3x3`) and erases `MatrixError::SingularMatrix { det: 0 }` into `[0, 0]/1` on `4` singular inputs, colliding with `matrix.rs` on the coarse `"all green on invertible inputs"` fiber.
- **Observable Signature:** `q_bar(h_1) = q_bar(h_2)` co-occurring with divergent ground targets (`f(h_1) != f(h_2)`, `spread_q(f) > 0`); `reported_green_tests = 500` paired with `killed_mutants = 0/12`; omitted feasibility sign bit (`decide(0 <= b)`) or dropped `Result::Err` variants in serialized `C2H`/`C2C` reports; residual `|agg(report(s)) - pooled(s)| >= ceil(spread / 2)`.
- **Defensive Protocol:**
  1. **Threshold-Bit Fiber Refinement (`bit_suffices`, `L2_MutationSensitivity`):** Augment coarse summaries with the explicit discriminating witness bit (`q_bit(a, b) = (a + b, decide(0 <= b))` or explicit `singular_probe_safe` + `killed_mutants / 12`) to split colliding fibers until `spread_q(f) == 0`.
  2. **Exact Dual Feasibility Certification (`defense:farkas_certificate_check`):** Require rational Farkas infeasibility witnesses on boundary-constrained linear allocations and exact residual verification (`verify_residual_2x2` / `3x3`) on matrix outputs so infeasible states cannot alias onto feasible totals.
  3. **Formal Kernel & Mutation Whitelist (`defense:lean4_axiom_whitelist_gate`):** Gate promotion on `witnessed_kill_separates_mutant` (`>= 1` real kill, `12/12` on `M01`–`M12`), enforce `|Mem| >= |Classes_k|` capacity audits, and check Lean `#print axioms` purity on fiber theorems.

---

## Claim Hygiene Summary

1. **What it supports:** Verified Lean 4 theorems (`Finite.lean` `query_iff_fibers`, `Institution.lean` `no_total_readout`/`bit_suffices`, `ReportFibers.lean` `future_classes_require_memory`, `WarrantManipulationResiduals.lean` `vacuous_pass_detects_zero_mutants`) and `fast_honeypot.rs` (`500` stubs, `0/12` kills, `4` singular leaks) show how quotient coarsening makes fraudulent and valid artifacts indistinguishable on output summaries.
2. **What it does not support:** Claims that adding a single threshold bit resolves arbitrary continuous or open-world verification domains, or attribution of malicious intent from fiber collision alone (`output_fiber_cannot_separate_bug_from_deception`).
3. **The narrowest defensible claim:** Under finite presentation quotients, whenever `q` collapses states with differing `f` values or compresses below `|Classes_k|`, downstream `C2H`/`C2C` verification suffers unavoidable ambiguity until refined by explicit threshold bits, Farkas checks, and `L2` mutant kills.
4. **The next test needed:** Run `CAMP-28` in `council_llm_harness.py` (`gate_profile: "dashboard_axiom"`) comparing `l0_compressed` total-only summaries against `l2_disclosed` threshold-bit + `12/12` mutant receipts.
