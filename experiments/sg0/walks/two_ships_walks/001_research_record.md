# Two Ships — Consolidated Historical Research Record

**AuthorityEffect:** None.
**Execution status:** Consolidation and planning only (0 paid model calls, no Lean compilation, 50-step walk NOT executed).
**Base `origin/main` SHA:** `bb57ce990d13198a747097c7842af6e44b833442`
**Canonical home:** `experiments/sg0/walks/two_ships_walks/`
**Companion machine-readable ledgers:** [`002_claim_ledger.json`](002_claim_ledger.json), [`004_next_50.yaml`](004_next_50.yaml), [`005_source_consolidation.json`](005_source_consolidation.json)

---

## 1. Claim-Hygiene Summary

1. **What this consolidation supports:**
   - All 16 files across the three pinned source directories (`two_ships_walks_0`, `two_ships_walks_ii`, `two_ships_walks_iii`) are accounted for by SHA-256 and pinned Git revision in [`005_source_consolidation.json`](005_source_consolidation.json).
   - Every unique transcript, Lean source, Python checker, and D1 receipt (`two_ship_qmgr.md`, `two_ship_qmgr_2.md`, `OneConstant.lean`, `D1Separation.lean`, `d1_spec.md`, `d1_receipt.md`, and all 6 Python scripts) is preserved byte-identically in the flat directory.
   - All 6 Python checkers passed when replayed from the repository (`87/87` checks total; `presentation_check.py` required `python` 3.14.2 with SymPy 1.14.0; the other 5 passed under `py -3.12 -I` 3.12.10).
   - The `two_ships_walks_iii` D1 package establishes a checked finite underdetermination witness on `Nat^4` leg splits (`TRC-S09`), distinct from the unexecuted `two_ships_walks_ii` scaffold (`NOT_RUN`).
   - Ideas relevant to non-QM/GR Atlas owners (Aleph, Apeiron, OEOS, Moscow, Woland, Symbol Game, Operads, EIS, PCIV, DDC, Prime Algos, Normal Forms, CogOps, LGGR, CODA, Fin-Obs-Calc, Proj-Obs, Chalmers, Mark-to-Computation) are indexed with exact line spans for subsequent owner-level updates.
2. **What this consolidation does not support:**
   - It does not constitute a new Lean build of `OneConstant.lean` or `D1Separation.lean` (no `lake build` or standalone `lean` was executed in this sprint).
   - It does not execute any step of `004_next_50.yaml` (`TS-NEXT-001` through `TS-NEXT-050`) or `two_ships_walks_iv/prompt.md` (Lemma 2.2).
   - It does not establish any physical claim about quantum gravity, spacetime curvature, carriers, or the numerical value of `alpha`.
   - It does not claim that Moscow `twoships_*` JSONs are all verified (6 have `verification.status: "checked"`, 3 have `verification.status: "refused"`).
3. **Narrowest defensible claim:**
   - The historical Two Ships material from `89f9f6c3` and `837c094e` is consolidated without loss into `experiments/sg0/walks/two_ships_walks/`, all 6 standalone Python verification scripts pass on this machine (85 exact checks + 2 floating-point CODATA identity checks), and the next 50-step research plan is staged in `004_next_50.yaml` with `003_next_50.md` generated deterministically from it.
4. **Next test needed:**
   - Review PR and decide whether to authorize (a) executing `two_ships_walks_iv/prompt.md` (Lemma 2.2), (b) compiling `OneConstant.lean` and reconciling it with `atlas/ANA-300-TFQM/lean4/OneConstantResponse.lean`, or (c) dispatching Block 1–2 (`TS-NEXT-001`–`010`) on an authorized budget under `experiments/sg0/omega_engine_nano/`.

---

## 2. Source Inventory and Status Reconciliation

| Source | Pinned Revision | Original Status | Consolidated Outcome |
| --- | --- | --- | --- |
| **Source A:** `two_ships_walks_0` (8 files) | `89f9f6c38b98ca916277d96fecaf85ec70a24984` | Completed overnight call-and-response walk (`two_ship_qmgr.md`, `two_ship_qmgr_2.md`, `OneConstant.lean`, 5 Python checkers) | All 8 files moved byte-identically to flat canonical root (`HISTORICAL_RECORD_RETAINED` / `MOVED`). Subdirectory removed. |
| **Source B:** `two_ships_walks_ii` (4 files) | `837c094e1a6eee4fd7281cf5da86831c1e2b6632` | `NOT_RUN`, 0 model calls, `$0` spent (`LIVE_TRANSPORT_UNAVAILABLE`; PR #1966 build-only commission) | Planning demands (`TS-001`–`TS-030`), standing fences, and outcome trichotomy consolidated into this record and `004_next_50.yaml`. Scaffold files removed (archived by SHA-256 + Git rev `837c094e`). |
| **Source C:** `two_ships_walks_iii` (4 files) | `837c094e1a6eee4fd7281cf5da86831c1e2b6632` | Checked finite D1 experiment (`D1Separation.lean`, `check_d1.py`, `spec.md`, `receipt.md`) | All 4 files moved byte-identically (`spec.md` → `d1_spec.md`, `receipt.md` → `d1_receipt.md` unmodified). Subdirectory removed. |
| **Newer `origin/main`:** `two_ships_walks_iv/prompt.md` | `bb57ce990d13198a747097c7842af6e44b833442` | `PROMPT ONLY — not run` (PR #1990 Lemma 2.2: quotient-free local proof of half-density transport for general `Lambda(q)`) | **Untouched** outside the three retired trees. Cross-referenced as `TS-ACQ-26` and in Block 7 (`TS-NEXT-033`). |

*Note on line counts:* Windows CRLF decoding reports `7,209` lines for `two_ship_qmgr.md`, `303` lines for `two_ship_qmgr_2.md`, and `861` lines for `OneConstant.lean`. Exact SHA-256 hashes match `origin/main` `bb57ce990d13198a747097c7842af6e44b833442` byte-for-byte.

*Note on repository references:* `git grep` on `origin/main` found zero references to `two_ships_walks_0`, `two_ships_walks_ii`, or `two_ships_walks_iii`. The only two hits for `two_ship_qmgr` are prose comments in `atlas/ANA-300-TFQM/lean4/OneConstantResponse.lean` lines 6 and 12 (no broken paths or imports).

---

## 3. Verification Replay Results (Python) and Lean Source Inventory

### 3.1 Python Checker Replay (No Model Calls, No Paid Spend)

| Script (flat canonical path) | Command | Runtime | Exit | Result | Arithmetic Profile |
| --- | --- | --- | ---: | --- | --- |
| [`convergence_check.py`](convergence_check.py) | `py -3.12 -I .../convergence_check.py` | Python 3.12.10 | `0` | **23/23 PASS** | Exact `Fraction` / Gaussian rational `Q(i)`, formal `lambda` |
| [`gravity_check.py`](gravity_check.py) | `py -3.12 -I .../gravity_check.py` | Python 3.12.10 | `0` | **17/17 PASS** | Exact `Fraction`, formal `lambda` |
| [`mixed_check.py`](mixed_check.py) | `py -3.12 -I .../mixed_check.py` | Python 3.12.10 | `0` | **19/19 PASS** | 17 exact `Fraction`/`Q(i)` + 2 floating-point CODATA 2022 `alpha` checks |
| [`presentation_check.py`](presentation_check.py) | `python -I .../presentation_check.py` | Python 3.14.2 + SymPy 1.14.0 | `0` | **10/10 PASS** | Exact symbolic SymPy + exact `Fraction` *(note: `py -3.12` lacked `sympy`, exit 1)* |
| [`self_coupling_check.py`](self_coupling_check.py) | `py -3.12 -I .../self_coupling_check.py` | Python 3.12.10 | `0` | **6/6 PASS** | Exact `Fraction`, formal `lambda` |
| [`check_d1.py`](check_d1.py) | `py -3.12 -I .../check_d1.py` | Python 3.12.10 | `0` | **12/12 PASS** | Exact integer enumeration only (zero floats) |

### 3.2 Lean 4 Source Inventory (Not Compiled in This Sprint)

- **[`OneConstant.lean`](OneConstant.lean)** (`861` lines; 0 `sorry`, 0 custom `axiom` declarations; prior report in `two_ship_qmgr.md#L5832` states Lean 4.35.0 compilation exit 0):
  - `NoComposition`: `Party.rsp_cmp`, `exchange_internal`, `defect_anti`, `aux_exchange`, `exchange_defect`, `cyclic`, `swap`, `through`, `defect_cmp`, `defect_mul`, `pair_kills_defect`, `whole_party_obeys`, `classical_pair_makes_all_classical`, `constants_agree`, `reversible_preserves_classical`.
  - `Mixed`: `second_moment`, `silent_pair`, `half_count`, `internal_constants_agree`, `tilt`, `tilt_cmp_of_zero`, `tilt_defect`, `FiniteResponse.{silent_comm, reach, product, obeys, whole, constant}`.
  - `FiniteDimension`: `Party.no_finite_pair`.
  - `Universality`: `one_strength`.
  - `Presentation`: `obstruction_is_coboundary`, `one_strength_iff`.
  - Tensor-product section: `Party.exists_double`, `Party.jacobi_of_constant`, `Joint.{split, rsp_local_left, rsp_local_right, rsp_joint, forced_from_left, forced_from_right, exchange, background_frozen}`, `exists_functional` (uses Mathlib `Module.forall_dual_apply_eq_zero_iff`, which depends on `Classical.choice`), `one_constant`, `classical_party_is_background`.
- **[`D1Separation.lean`](D1Separation.lean)** (`169` lines; core-only `import Init`, 0 `sorry`, 0 Mathlib; historical receipt in [`d1_receipt.md`](d1_receipt.md)):
  - Namespace `TwoShipsD1`: `pair_report_eq`, `pair_demand_ne`, `obstructed`, `no_factorization`, `refined_descent`, `sign_separates_pair`, `positive_bit_separates_pair`, `sign_does_not_determine_demand`, `no_one_bit_factorization` (all reported zero axiom dependencies), and `equal_split_determines` (reported `[propext, Quot.sound]` from `omega`).

---

## 4. Consolidated Mathematical Acquisitions (26 Ledger Entries)

Full machine-readable hypotheses, `holds_on` terms, citations, and obligations live in [`002_claim_ledger.json`](002_claim_ledger.json).

| ID | Acquisition | Status | Key Correction / Limit Recovered | Debt |
| --- | --- | --- | --- | --- |
| `TS-ACQ-01` | D1 (foundational): witnessed irreflexive difference | `PROVED_IN_PROSE` | Stripped of continuum framing; requires positive non-triviality witnesses | `B` |
| `TS-ACQ-02` | OP-07: bearing separation & `O(p,d) = ker(p)\ker(d)` | `PYTHON_EXACT_CHECKED` | Parameter limits (`hbar->0`, `G->0`) refuted as presentation maps; 4D witness is separable | `B, F` |
| `TS-ACQ-03` | OP-10: repair quotient & faithful transport | `PROVED_IN_PROSE` | Separated projection, limit, approximation, intervention, presentation; adjustable flat transport unexcluded | `E, F` |
| `TS-ACQ-04` | Flat realizations & fixed-background rivals | `PYTHON_EXACT_CHECKED` | Index oracle & 2-body BCH refute naive multi-species circuit defeat (`TS-V-10` still NOT DERIVED) | `C, E, J` |
| `TS-ACQ-05` | Interventional future-observation closure `O_B^+` | `PYTHON_EXACT_CHECKED` | `[U_I, U_mono]=0 => R_AB=0` refuted in 6D; Models I & III unexecuted by reviewer | `A, H` |
| `TS-ACQ-06` | Behavioral quotients & future-faithful compression | `PROVED_IN_PROSE` | Tagged as standard Myhill–Nerode / contextual congruence (not claimed novel) | `H, I` |
| `TS-ACQ-07` | Local event order vs supplied global iteration | `PYTHON_EXACT_CHECKED` | `U_tick^n` rejected as relational; Mazurkiewicz traces weaker than observational equivalence | `B, F` |
| `TS-ACQ-08` | Fixed vs dynamical carrier equivalence | `PYTHON_EXACT_CHECKED` | Fixed-graph high-fan-in claim refuted; replaced by fan-in vs relay-depth vs ancilla tradeoff | `B, F, I` |
| `TS-ACQ-09` | Reciprocal comparison dynamics | `PYTHON_EXACT_CHECKED` | GC I 4D partial sub-energies `H_{S1}+H_{R1}` not conserved; two-way reciprocity needed in linearized QG | `A, B` |
| `TS-ACQ-10` | Local & joint observation insufficiency | `PYTHON_EXACT_CHECKED` | `X_S` separates `rho_coh` vs `rho_mix` at `n=0,1`; source marginals agree strictly for `n in {2..6}` | `B` |
| `TS-ACQ-11` | Action Bridge & mixed action `Delta S` | `PYTHON_EXACT_CHECKED` | Loose scalar "antisymmetric second variation" repaired via Schwinger–Keldysh derivatives; `O(G^2)` open | `A, C, D, G` |
| `TS-ACQ-12` | Coherence, entanglement, Bell & branching order | `PYTHON_EXACT_CHECKED` | Overbroad "`L1` excluded" refuted; Boxworld and `R-L2` incomparable (branching partial order) | `B, D, E` |
| `TS-ACQ-13` | Quartic reconstruction of comparison associators | `PROVED_IN_PROSE` | `G=-3*lambda*{A,B}^2` refuted on Pauli `(X,Y)`; repaired with non-central terms; dims `(2,3,7)` | `A, H` |
| `TS-ACQ-14` | Jordan–Lie compatibility & Alfsen–Shultz sieve | `CONDITIONAL_THEOREM` | Free Poisson bracket on reduced associative center refuted (`associative_summand_frozen`) | `A, E` |
| `TS-ACQ-15` | `OneConstant` & subsystem-free weakening | `LEAN_CHECKED_REPORTED` | `background_frozen` restricted to `range(j)`; tensor product removed in `NoComposition` | `A, E, H` |
| `TS-ACQ-16` | Mixed-compatibility countermodels | `LEAN_CHECKED_REPORTED` | `tilt` violates Jordan identity (`4/7 * 1 != 0`); `kappa*exp(p)` fails `FiniteResponse` | `A, E, G` |
| `TS-ACQ-17` | Dynamical underdetermination by static algebra | `PROVED_IN_PROSE` | Qubit violates `G=-3*lambda` (`no_finite_pair`); repaired with `(q,p)` and 3-level ratio example | `B, C, J` |
| `TS-ACQ-18` | Universal coupling as exchange-rank condition | `LEAN_CHECKED_REPORTED` | Mere participation refuted by `R=(1,1,-2)`; exact iff is `rank R = n - 1` | `A, C, E` |
| `TS-ACQ-19` | Classical ADM-like constraint closure | `PYTHON_EXACT_CHECKED` | Missing nondegeneracy `C != 0` added (ultralocal `C=0` evades `B = -A/(d-1)`) | `A, E` |
| `TS-ACQ-20` | Quantum constraint presentation obstructions | `PYTHON_EXACT_CHECKED` | On 3-site lattice, quadratic `H(N)` has zero `lambda` in Moyal bracket; `lambda` enters on reordering | `F, G` |
| `TS-ACQ-21` | Trace repair for regular momentum-linear constraints | `LEAN_CHECKED_REPORTED` | Added missing symmetric-term note `sum_c s_{abcc}` alongside trace coboundary | `A, F` |
| `TS-ACQ-22` | Half-density transport & `S^1` global holonomy | `PYTHON_EXACT_CHECKED` | Hajicek–Kuchar attribution corrected to Ferraro–Henneaux–Puchin (1993) Props. 5 & 7 | `A, F` |
| `TS-ACQ-23` | Removable defects vs intrinsic anomalies | `PYTHON_EXACT_CHECKED` | Naive torsion-free left-ideal criterion refuted by 1D Virasoro (`D=26, a=1`); 3D gravity open | `A, G, I` |
| `TS-ACQ-24` | Unresolved dynamical laws & `alpha` | `UNRESOLVED` | `H_g = g/r` yields arbitrary `alpha_g` preserving all algebraic axioms | `C, J` |
| `TS-ACQ-25` | D1 finite experiment (`Nat^4` leg splits) | `FINITE_EXPERIMENT` | `1` bit separates one pair, fails on the class (`z=(5,5,3,5)`); equal-split control removes obstruction | `A, B` |
| `TS-ACQ-26` | Lemma 2.2 (`two_ships_walks_iv/prompt.md`) | `UNEXECUTED_PROMPT` | Direct local proof for general off-diagonal `Lambda(q)` in `GL(m,R)` with ` | det Lambda | ^{-1/2}` | `A, H` |

---

## 5. Abandoned Branches, Refuted Claims, and Alternative Representations

- **Retired / frozen branches:** sequential finite-circuit walk (`TS-R001`–`TS-R005`, frozen to exit a 30-round refinement basin); cyclic clock number theory (`gcd(d,6)=1` / `d` not dividing `24*Delta_tau`, preserved for `ANA-000-ALEPH`/`ANA-009-PRIME-ALGOS` and closed); Carroll supergravity (deferred rival presentation only); process matrices/combs and bare discrete groupoids as sole nucleus; continuum ideal clocks `[T,H]=i*hbar*I` and parameter limits as presentation maps.
- **22 refuted claims and counterexamples:** catalogued verbatim in `002_claim_ledger.json` under `refuted_claims_and_counterexamples` (`REF-01` through `REF-22`), spanning parameter-limit refutations, 6D internal-memory vs spatial mediator, 6D cycling `[U_I, U_mono]=0`, `rho_coh`/`rho_mix` at `n=0,1`, real `Q^16`/`Q^4` signatures, Pauli `(X,Y)` non-central `G(A,B)`, frozen reduced associative center, sharpened `(2,3,7)` polarization countermodels, tilted-algebra Jordan failure, `kappa*exp(p)` non-`FiniteResponse`, `R=(1,1,-2)` exchange rank, ultralocal `C=0`, 1D Virasoro left-ideal criterion, and `H_g = g/r` arbitrary `alpha_g`.
- **Alternative representations recovered:** finite Weyl–Schwinger cyclic clocks over `Q(i)` and `Q(zeta_5)`; Ravera Page–Wootters clock dressing; 6D internal-memory vs 16D explicit-mediator vs 32D dynamical-propagation vs 4-event Mazurkiewicz-trace vs real `Q^16`/`Q^4` vs Boxworld GPT; Schwinger–Keldysh / CTP influence functional; half-density physical states `|det Lambda|^{-1/2} psi`.
- **Unexecuted `two_ships_walks_ii` demands retained:** combined trial-ID record (`TS-001`–`TS-005`), standing flat/circuit rivals and join-artefact attack (`TS-006`–`TS-010`), `Permitted(flat/circuit/classical carrier)` separation test (`TS-011`–`TS-015`), CHSH `2` vs `2*sqrt(2)` vs `4` forcing (`TS-016`–`TS-020`), fenced BMV/Regge/battery control (`TS-021`–`TS-025`), and closing audit/trichotomy `{separating_record, no_separation, unresolved}` (`TS-026`–`TS-030`). All folded into `004_next_50.yaml`.

---

## 6. Repo-Wide Idea & Claim Extraction by Atlas Owner

These line-span citations point directly into the retained flat transcripts ([`two_ship_qmgr.md`](two_ship_qmgr.md), [`two_ship_qmgr_2.md`](two_ship_qmgr_2.md)) and Lean source ([`OneConstant.lean`](OneConstant.lean)) so future sprints can update non-QM/GR Atlas papers without re-mining the 477 KB log:

- **`atlas/000-ANOMALON`:** `S0 -> S4` hierarchy (`two_ship_qmgr.md#L2341-L2353`); 4-layer synthesis Repair Quotient → Party → Dressing → Action-Bell (`#L3917-L3976`, `#L4960-L4982`, `#L5428-L5456`); common operational nucleus & Contextual Quotient Effect-Trace Nucleus (`#L4435-L4451`, `#L4647-L4682`); quartic reconstruction (`#L5982-L6010`, `#L6420-L6470`, `#L6565-L6578`).
- **`atlas/000-APEIRON`:** trace obstruction `no_finite_pair` (`OneConstant.lean#L551-L561`); bounded vs unbounded clocks (`two_ship_qmgr.md#L367-L380`); finite stabilization bound (`#L2875-L2901`); non-compact `FiniteResponse` failure `x = kappa*exp(p)` (`#L6959-L6973`); infinite-dimensional trace-of-product symmetry breaking (`two_ship_qmgr_2.md#L261-L282`).
- **`atlas/000-ATLAS-DAG`:** branching capability partial order vs linear tower (`two_ship_qmgr.md#L3507-L3550`, `#L4532-L4575`, `#L4825-L4858`).
- **`atlas/ANA-000-ALEPH`:** Behavioral Quotient Theorem & minimal refinement dims (`two_ship_qmgr.md#L1598-L1628`, `#L4299-L4371`, `#L4472-L4500`); terminating `O_B^+` closure (`#L2441-L2467`, `#L2855-L2901`, `#L3292-L3338`); source-distribution obstruction & separable 4D passive-report witness (`#L1968-L2037`, `#L4374-L4397`); arithmetic POVM threshold (`#L1195-L1278`, `#L1477-L1546`, `#L1867-L1885`).
- **`atlas/ANA-001-OEOS`:** 5-way taxonomy (projection, limit, approximation, intervention, presentation) (`two_ship_qmgr.md#L422-L435`, `#L4089-L4103`); separation of math transforms from certification, refusal, and scheduling (`#L3939-L3950`, `#L4511-L4514`).
- **`atlas/ANA-002-MOSCOW`:** anti-basin convergence, parallel Reconstruction/Impossibility/Equivalence attack, and stopping conditions rejecting circuit refinement basins (`two_ship_qmgr.md#L3817-L3848`, `#L4119-L4128`, `#L4155-L4180`).
- **`atlas/ANA-003-WOLAND`:** terminating obstruction-exhaustion algorithm `V(k+1) = V(k) + sum_j T_j(V(k))` (`two_ship_qmgr.md#L2875-L2901`, `#L3245-L3249`); multi-model convergence dispatch (`#L3832-L3846`, `#L4506-L4509`, `#L5102-L5116`, `#L6984-L6995`).
- **`atlas/ANA-004-SYMBOLGAME`:** finite clock countermodels (`two_ship_qmgr.md#L376-L399`); static→interventional→admissible distinction hierarchy (`#L1457-L1471`); adversarial compression shrinking countermodels `(4,4,8) -> (2,3,7)` (`#L6473-L6545`, `#L6946-L6976`).
- **`atlas/ANA-005-OPERADS`:** 10 candidate operads (`#L1142-L1152`, `#L1755-L1757`, `#L2790-L2793`, `#L3760-L3761`, `#L5396-L5398`, `#L6565-L6578`).
- **`atlas/ANA-006-EIS`:** 20 candidate antibodies (`#L1154-L1161`, `#L1758-L1760`, `#L2794-L2797`, `#L3234-L3244`, `#L3762-L3765`, `#L5399-L5405`, `#L6565-L6578`). *(Note: `atlas/ANA-006-EIS/` currently has empty stub markdown files; implementation lives under `omega_engine_eis/`.)*
- **`atlas/ANA-007-PCIV`:** multi-round adversarial convergence protocol and execution-audit rejections of unexecuted TS-R005 tables and GC I 4D energy bug (`#L3817-L3848`, `#L4426-L4434`, `#L5124-L5129`).
- **`atlas/ANA-008-DDC`:** zero-float exact rational / `Q(i)` / `Q(zeta_5)` / formal-`lambda` / `Q`-rank Gaussian elimination checks (`#L752-L928`, `#L1765-L1856`, `#L2690-L2788`, `#L3615-L3757`, `#L4730-L4798`, `#L5309-L5359`, `#L5700-L5747`, `#L6270-L6393`, `#L6902-L6945`).
- **`atlas/ANA-009-PRIME-ALGOS`:** ring-theoretic thresholds `gcd(d,6)=1` and `d` not dividing `24*Delta_tau` from exponent-2 unit groups `(Z/dZ)*`, fenced from spacetime dimension (`#L1195-L1246`, `#L1514-L1546`).
- **`atlas/ANA-010-NORMAL-FORMS`:** Mazurkiewicz trace normal forms (`#L3340-L3366`, `#L4658-L4682`); minimal future-faithful quotient (`#L4341-L4371`); canonical trace-repaired constraint presentation (`two_ship_qmgr_2.md#L102-L128`, `#L226-L250`).
- **`atlas/ANA-011-COGOPS`:** 6-way separation of operator/compressed noncommutativity, joint measurability, instrument incompatibility, disturbance, and distinction loss (`two_ship_qmgr.md#L1548-L1560`); event order vs propagation count vs operational distance vs metric (`#L1705-L1717`).
- **`atlas/ANA-012-LGGR`:** lossy harmonic compression vs reversible presentation (`#L1882-L1885`, `#L2354-L2366`); joint passive-report failure and separable witness (`#L2060-L2069`, `#L4374-L4397`).
- **`atlas/ANA-013-CODA`:** `obstruction_is_coboundary` (`OneConstant.lean#L619-L645`), 4-history action cocycle (`two_ship_qmgr.md#L5140-L5170`), left-ideal `hbar`-torsion, exchange-rank universality, trace repair, and half-density transport (`two_ship_qmgr_2.md#L131-L260`).
- **`atlas/ANA-020-FIN-OBS-CALC`:** `no_finite_pair` (`OneConstant.lean#L551-L561`); branching capability order & finite effect cones (`two_ship_qmgr.md#L3507-L3550`, `#L4545-L4575`, `#L4647-L4682`).
- **`atlas/ANA-021-PROJ-OBS`:** `O(p,d) = ker(p)\ker(d)`, repair-quotient sequence, and presentation-transport failure (`two_ship_qmgr.md#L79-L115`, `#L5440-L5456`; `two_ship_qmgr_2.md#L1-L160`, `#L202-L209`).
- **`atlas/ANA-669-CHALMERS`:** no external viewer (`#L40-L53`); kinematic grammar vs dynamic law (`#L6996-L7015`); relational constraints `C=0` & Tomita–Takesaki modular flow (`#L7024-L7042`).
- **`atlas/ANA-670-MARK-TO-COMPUTATION`:** internal memory vs spatial propagation nonidentifiability (`#L2372-L2410`, `#L2525-L2539`); fan-in vs depth vs ancillas (`#L2962-L2980`, `#L3275-L3284`); witnessed difference to event-trace computation (`#L3340-L3366`, `#L4627-L4682`).

---

## 7. Atlas Integration Crosswalk

| Result | Existing Owner | Existing Claim ID | New Contribution | Lean / Witness | Outstanding Obligation |
| --- | --- | --- | --- | --- | --- |
| D1 finite leg-split clock comparison | `atlas/ANA-200-SR-GR` | `TRC-S09` (open: `TRC-S08`) | 10 core-only Lean theorems incl. `no_one_bit_factorization` | `TwoShipsD1.*` / `check_d1.py` (12/12) | General D1 (`TRC-S08`) |
| OP-07 & separable 4D witness | `atlas/ANA-200-SR-GR` | `OP-07`, `TRC-S03` | Parameter-limit refutation; separable downgrade | inline scripts | Nonclassical joint witness |
| OP-10 & flat-rival fences | `atlas/ANA-200-SR-GR` | `OP-10`, `TS-V-10`, `TS-C-07` | Index-oracle & 2-body BCH refutation | inline `U(16,Q(i))` | Price adjustable flat transport |
| `O_B^+` future-observation closure | `atlas/ANA-000-ALEPH` | `ANM-087` | Commutant criterion & terminating `Q`-rank closure | Model II inline | Models I & III execution; Lean |
| `OneConstant` & weakening | `atlas/ANA-300-TFQM` | `TFQM-09`, `TFQM-12` | Subsystem-free `NoComposition`, `Mixed`, `FiniteResponse` | `OneConstant.lean` / 3 checkers (59/59) | Diff vs `OneConstantResponse.lean` |
| Quartic reconstruction & Jordan–Lie | `atlas/000-ANOMALON` | candidate | Non-central `G(a,b)`, `associative_summand_frozen` | inline Lean snippets + SymPy | Extract standalone Lean file |
| Action Bridge & Keldysh `Delta S` | `atlas/ANA-301-QM-FROM-CLASSICAL-ACTION` | `CAW-06`, `CAW-12`, `TS-C-08/09` | Keldysh contour repair; ghost/DC controls | inline SymPy | `O(G^2)` diff-invariant branches |
| Exchange-rank universality | `atlas/ANA-200-SR-GR` | `TS-C-12` | Exact iff `rank R = n - 1` | `one_strength_iff` / `presentation_check.py` | Nonlinear without `R*kappa=0` |
| ADM closure (`C != 0`) & Moyal | `atlas/ANA-200-SR-GR` | `A-30`, `P21` | `C != 0` fix; quadratic vs quartic Moyal | `self_coupling_check.py` (6/6) | Curved metric; Regge Bianchi `P21` |
| Trace repair & Lemma 2.2 | `atlas/ANA-013-CODA` | `CODA-17` | `obstruction_is_coboundary`; FHP 1993 fix | `obstruction_is_coboundary` / `presentation_check.py` | Run `two_ships_walks_iv/prompt.md`; Lemma 2.3 |
| Virasoro `D=26` vs 3D gravity | `atlas/000-APEIRON` | candidate | Refutes naive left-ideal criterion | `presentation_check.py` (2/2) | 3D gravity regulator |
| `alpha` operational identities | `atlas/ANA-200-SR-GR` | `TS-C-12` | `H_g = g/r` counterexample | `mixed_check.py` (2 float checks) | Empirical input vs forcing |

---

## 8. Deduplicated Operad and Antibody Acquisitions (with Moscow Reconciliation)

- **10 Candidate Operads (from `two_ship_qmgr.md`):** `Resp_dress`, `Fam_EP`, `Caus_cons`, `DynProp`, `OpComp`, `TraceCont`, `InfluenceCocycle_4Hist`, `QUARTIC-RECONSTRUCTION`, `ASSOCIATIVITY-DETECTOR`, `JORDAN-LIE-LIFT`.
- **20 Candidate Antibodies (from `two_ship_qmgr.md`):** `A_CP`, `A_PL`, `A_oracle`, `AB-DELAY-SPACE`, `A_ctrl_C`, `AB-GLOBAL-TICK`, `AB-CARRIER-PRIVILEGE`, `AB-RESOURCE-NECESSITY`, `AB-FUTURE-EXHAUSTION`, `AB-CLASSICAL-OVERREACH`, `AB-FINITE-UNIVERSALITY`, `A_tower`, `A_DC`, `A_ghost`, `A_1way`, `RESPONSE-SCALE-AMBIGUITY`, `NONCENTRAL-GRAM-CORRECTION`, `CLASSICAL-RESPONSE-OBSTRUCTION`, `MINIMALITY-REQUIRES-PROOF`, `GENERATOR-IMPORT-AUDIT`.
- **Prior Moscow `twoships_*` records (reconciled, NOT modified):**
  - *Checked (6):* `twoships_antibody_tr006-counterex`, `tr010-counterex`, `tr014-counterex`; `twoships_operad_tr011-counterex`, `tr015-repair`, `tr019-counterex` (`verification.status: "checked"`).
  - *Refused (3):* `twoships_antibody_tr002-counterex` (`formula lists hold at most 12 entries`), `twoships_antibody_tr018-counterex` (`malformed structure: '0' is not a point`), `twoships_operad_tr007-counterex` (`formula: unexpected '.'`).

---

## 9. Remaining Research Obligations by Debt Type (`A`–`J`)

| Code | Debt Type | Primary Open Items in Two Ships | Appropriate Solver / Evidence Class |
| --- | --- | --- | --- |
| `A` | Missing mathematical proof | General D1 (`TRC-S08`), Lemma 2.2 (`two_ships_walks_iv/prompt.md`), Lemma 2.3 (`Lambda(q,p)`), Jordan-preserving mixed-compatibility countermodel, curved ADM closure, `O(G^2)` Action Bridge | Lean 4 / symbolic proof / mathematical audit |
| `B` | Missing operational distinction | Joint witness beyond separable passive-report loss; observational trace quotient under controlled phases; clock-independent drift rates | Explicit operational protocol + countermodel pair |
| `C` | Missing physical observation | Empirical separation against flat/circuit/refractive/gauge rivals; numerical value of `alpha` | Physical experiment (cannot be derived by theorem alone) |
| `D` | Insufficient representation | Branching capability gap between `R-L2`, Boxworld, and `C-QM`; non-linear quantum constraint ordering | New algebraic / GPT / star-product presentation |
| `E` | Unnecessarily strong assumption | Adjustable flat transport pricing; `FiniteResponse` in nonlinear GR; `R*kappa = 0`; `C != 0`; `NoSquareZero` | Weakened theorem or sharpness countermodel |
| `F` | Unresolved equivalence between presentations | Reversible vs lossy presentation changes; fan-in/depth/ancilla carrier equivalence; trace-repair vs half-density transport | Constructive intertwining / quotient isomorphism |
| `G` | Genuine consistency obstruction | `hbar`-torsion in Weyl-ordered constraints; 1D Virasoro & 3D gravity trace-symmetry breaking; mixed classical/quantum inconsistency | Exact obstruction certificate / anomaly cancellation |
| `H` | Unverified implementation | Unexecuted Models I & III `O_B^+` closure; inline Lean quartic snippets not yet compiled in repo; `OneConstant.lean` vs `OneConstantResponse.lean` diff | Exact replay script / standalone Lean compile |
| `I` | Computational resource problem | Minimal refinement dimension scaling; 3D gravity regulator; MUB6/FSP finite covers | Scoped exact solver / bounded search |
| `J` | Unanswerable on currently supplied terms | Selecting `alpha ≈ 1/137.036`; selecting a single dynamical Hamiltonian `H` from static algebra alone; defeating unrestricted index oracle | Explicit refusal + name missing supplied term |
