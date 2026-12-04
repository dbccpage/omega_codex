# PO-021 — DeWitt Superspace Case Study — Claim Ledger

**Paper Key:** `002_projection_obstruction/021_dewitt_superspace_case_study`  
**Paper Identity:** `PO-021` (`021_dewitt_superspace_case_study.md`, canonical version: `v1.0.0`)  
**Authority Effect:** `None`.  

This ledger provides a claim-by-claim inventory for `PO-021`. It explicitly categorizes definitions, declared theorems, machine-checked statements, imported results, open obligations, and refused upgrades.

---

## 1. Claim-by-Claim Matrix

| ID | Claim | Type | Hypotheses | Proof / Support | Mechanization | Open Obligation / Refusal |
|---|---|---|---|---|---|---|
| **C1** | Historical chronology of Bryce DeWitt (1923–2004) and Wheeler–DeWitt canonical formulation. | HISTORICAL RECOVERY | Published literature | §1 | Citation verification | None |
| **C2** | Gravitational superspace $\mathcal{S}(\Sigma) = \operatorname{Riem}(\Sigma)/\operatorname{Diff}(\Sigma)$ and indefinite DeWitt supermetric cause failure of orthogonal horizontal/vertical projection splitting (section/splitting obstruction $V \cap V_G^\perp \neq \{0\}$). | FRONTIER CASE STUDY | 3-geometry diffeomorphism quotient | §2 | Analytical metric review | **Refused:** Does not claim solution to continuum quantum gravity |
| **C3** | General law: $\text{Quotient exists} \not\implies \text{Canonical section or retraction exists}$. | GENERAL PRINCIPLE | Quotient spaces | §3 | Logical non-implication | None |
| **C4** | Mapping of DeWitt superspace concepts to Omega terms, distinguishing section/splitting obstruction from primitive descent obstruction ($\mathcal{O}_{p,\Psi}=\varnothing$). | ARCHITECTURAL MAPPING | Omega PO invariants | §3 | Table mapping | None |
| **C5** | AuthorityEffect status is `None`. All calculations and bounds are diagnostic. | POLICY RULE | None | Front matter & compliance box | Compliance check | None |
| **C6** | Discrete triangle/tetra edge carrier: quotient \(X/V\) exists; definite \(G=I\) admits G-orthogonal section; DeWitt-style \(G\) null along a vertical direction makes \(G\|_V\) singular so G-orthogonal section fails; residual form after LS gauge repair is reported. | CODE_DEMO_PYTHON | Finite \(d_0\), declared \(G\) | `code/regge_gauge_quotient.py` + `code/tests/test_regge_gauge_quotient.py` | pytest | **Refused:** continuum superspace / continuum WDW |
| **C7** | Residual-form WDW only: \(\hat\Omega\Psi=\mathfrak{r}\). Float `phi1_l1` / `exact_sector` are diagnostic (`phi1_arithmetic_mode=diagnostic_float`). When monorepo SoS exact dual rail imports, residual form also reports `arithmetic_mode=Q` and `dual_witness_status=certified_exact` on finite \(\Phi_1\) zero-gap — not continuum dual discharge. Forced exact-rail failure keeps `dual_witness_status=skipped` even if float residual mass vanishes. Under `certified_exact`, residual form + `as_dict()["refuses"]` still refuse estate-wide \(\Phi_k\) / normhood-from-attainment (SoS v9/v13 parity). | CODE_DEMO_PYTHON + RESIDUAL_FENCE | Monorepo SoS FW-8 rail optional | `code/regge_gauge_quotient.py` (`_try_exact_phi1_dual`) + residual-form tests | pytest | **OPEN:** finite→∞ Pontryagin dual / \(\pi\). **Refused:** float-as-exact; continuum WDW; `coda_cs=coda_q` object identity (shared residual pricing language only); `estate_wide_phi_k_theorem`; `normhood_from_attainment_alone`; `AuthorityEffect ≠ None` |

---

## 2. Evidence Ceiling and Scope Fences

1. **Evidence Ceiling:** Analytical review of DeWitt supermetric structure and discrete gauge-quotient models. `AuthorityEffect: None` holds unconditionally.
2. **Scope Fence:** Case study demonstrates projection obstruction principles on gravitational superspace. It explicitly refuses any claim to have solved Wheeler-DeWitt boundary conditions or continuum quantum gravity.
3. **Code home:** Canonical Regge + gauge-quotient toy lives under `code/` (this package). GR-002 dump re-exports geometry/MC only; nested vendored `omega_engine` is quarantined (`_quarantine_vendored/`; no live nested PROD copy). Integrity: `code/tests/test_gr002_thin_reexport.py` (no live `code/omega_engine`, re-exports match PO-021, quarantine not on sys.path).
4. **Residual dual fence (2026-08-10):** float residual mass ≠ dual-certified exact. Exact Q dual (when importable) is finite-carrier \(\Phi_1\) only. Spine discipline: residual-form DeWitt only; Pontryagin/π programme OPEN; Lean ignored this programme. Residual-form keys aligned with SoS `spine_fence`: `float_as_exact=REFUSED`, `holy_land_rec_full=REFUSED_WITHOUT_EVIDENCE`, `estate_wide_phi_k_theorem=REFUSED`, `normhood_from_attainment_alone=REFUSED` (in addition to continuum WDW REFUSED and `coda_cs=coda_q` pricing language only).
5. **Healthy command:** `python -m pytest omega_research/programs/004_projection_obstruction/021_dewitt_superspace_case_study/code/tests -q`
