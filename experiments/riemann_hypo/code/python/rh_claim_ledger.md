# RH Claim Ledger

**AuthorityEffect:** None. No bare PROVEN. Finite ≠ continuum RH.

## PR #204 review scope (2026-09-06)

Historical numerical rows below record earlier outputs, not fresh validation of
every legacy computation. Current corrections and replay limits are in
`evidence/PR204_REVIEW.md` and `evidence/pr204_review_assessments.json`.
Coefficient-matrix eigenvalues are not an L2-normalized continuum infimum.
No bet is rescored from the withdrawn zero-infimum argument. The new analytic
proof ID EC-C2-GENERATOR-REVIEW concerns the full-cardinal C2 generator class
and its square image, not the full positive-type slice.

## M4 / Simpson epistemic fence (OMC PR #1975 / #1980)

**Path B (current):** All Simpson / origin / a-priori **positivity margins** that depend on
`M4_declared = 1.25 * sampled_finite_difference_max` (or analogous sampled majorants)
are **conditional numerical replays**, not rigorous finite PSD certificates.

**What a valid \(M_4\) bound would control (and only that):**  
the **Simpson / quadrature remainder premise** in the written error arithmetic — not pole/\(F\)
float evaluation, assembly, or eigensign.

**Conditional numerical-replay schema (not a theorem about \(G_{\mathrm{exact}}\)):**

```text
IF M4_declared >= true sup |f^(4)| on the integration interval
AND every non-quadrature stage (poles, F, arch, assembly, eigensign) is controlled
    by separately validated bounds E_poles, E_F, E_arch, E_assembly, E_eig,
THEN a total perturbation inequality of the form
    lambda_min(G_true) >= lambda_min(G_num) - E_quad - E_poles - E_F
                        - E_arch - E_assembly - E_eig
may be claimed.

UNTIL those stage bounds exist, Path B reports only:
    numerical_positivity_conditional_on_declared_m4
    (replay of float G_num + written quad error formula — NOT a bound on G_exact).
```

**Do not** write “IF M4 then \(\lambda_{\min}(G_{\mathrm{exact}})\ge\) margin” alone. A true \(M_4\)
enclosure closes only the quadrature premise.

**Path A (OPEN):** analytic or interval enclosure of `||f^(4)||_inf` (see `proof/m4_sampled_not_supremum.md`).

**Kill tests:** `tests/test_m4_sampled_is_not_supremum.py`,
`tests/test_path_b_no_false_certificate_keys.py` (includes live Markdown spine).

## Archimedean truncation fence (RH-CONTINUUM-PRICE, cycle 41)

`W_infty` is an improper integral truncated to `[0,T_0]`. Cycle 10 derived the price
(`R8`, `K = 1024 B_1^2 / h^6`). Cycles 16/19/21/23-26/30-33 evaluate it and fold it into
the budget. **Cycles 36, 37 and 38 do not** -- their receipts hold no `R_T0` and no
`K_tail` -- and `K` scales as `h^-6` while those cycles refine the mesh.

`EXP-C041` found **10 of 16** unpriced rows below their own tail floor `c_star * R_T0`,
with the crossing at `M=3 -> M=4`.

**PAID (`EXP-C043`, cycle 43).** All sixteen were reassembled with the tail computed on
`[200, 2643]` rather than bounded. The low band `[0,200]` was held bit-identical to the
source cycles and reproduces every recorded `lambda_min` to `5.5e-17` absolute -- machine
precision on `||G|| ~ 0.13`. Outcome: **6/16 -> 16/16 above floor, no sign flips, and
`lambda_min` shifts by at most 0.43%**. The collapse is real; `A3-pivot`, `KR-B1a` and
`G4`/`G5` keep their numerical support and now hold it above the floor.

`R8` overstates the true tail by about **500x** at the finest meshes (`1.47e-04` bound
against `2.92e-07` actual). So EXP-C041's verdict was "uncertified", never "probably
false" -- which is how it was written. Still unpaid: the tail beyond `2643`, bounded by
`R8(h, 2643)`. See `RH_CONTINUUM_WORK_ORDER_20260905.md` CP-01.



| ID | Claim | Status | Cycle | Notes |
|----|-------|--------|-------|-------|
| CLAIM-W01–W05, B01, A01, SUPP-01, CPHI-01, TRAP-01, QUAD-01 | (prior infrastructure) | see history | 1–10 | |
| CLAIM-E005–E015 | Recipe A float ladder + residual-floor clears | EXPERIMENTAL | 5–15 | |
| CLAIM-E016–E018 | Majorant; closed-form poles/\(F\) (float eval) | EXPERIMENTAL / PROOF_CANDIDATE | 16–18 | formulas exact; evaluation float — not validated exact arith |
| CLAIM-E019–E020 | \(G_5\) Path-B numerical PSD margin (conditional majorants) + Lipschitz \(M_2\) | EXPERIMENTAL | 19–20 | practical \(n_t=5\cdot 10^5\); NOT_CERTIFIED |
| CLAIM-E021 | \(G_{16}\) closed-form poles+\(F\) float \(\lambda_{\min}\approx +1.88\times 10^{-7}\); a priori \(n_t^\star\approx 3.35\times 10^{7}\) (fails \(\le 2\cdot 10^6\)) | EXPERIMENTAL | 21 | residual-floor wall |
| CLAIM-E022 / TW-01 | Pol. Gram: \(\|E\|_2\le\frac{3d-1}{2}E_T\) (\(c_\star=5.5\) for \(d=4\); was \(12\)) | PROOF_CANDIDATE | 22 | elementary; replaces crude \(3d\) |
| TW-02 | Under \(c_\star\), trap \(G_{16}\) \(n_t^\star\approx 2.11\times 10^{7}\) | EXPERIMENTAL | 22 | superseded by Simpson schedule |
| SIMP-01 | Composite Simpson remainder for low-band \(W_\infty\) | PROOF_CANDIDATE | 23 | classical |
| CLAIM-E023 / SIMP-02 | \(G_{16}\) under \(M_4^{\mathrm{decl}}\approx 1.27\cdot 10^3\), \(c_\star\): \(n_t^\star\approx 8.27\cdot 10^4\); Path-B margin at \(5\cdot 10^5\) | EXPERIMENTAL | 23 | practical residual-floor budget; NOT_CERTIFIED |
| CLAIM-E024 | Simpson-assembled \(G_{16}\): \(\lambda_{\min}\approx 1.881\times 10^{-7}\); lower \(\approx 1.782\times 10^{-7}\) at \(n_t=5\cdot 10^5\) (`SIMPSON_REPLAY_WITH_SAMPLED_M4`) | EXPERIMENTAL | 24 | full assembly + budget; Path B only |
| CLAIM-E025 | \(G_{32}^{M=3}\) Simpson Path-B replay: \(\lambda_{\min}\approx 1.504\times 10^{-7}\); lower \(\approx 1.478\times 10^{-7}\) at \(n_t=5\cdot 10^5\); \(n_t^\star\approx 8.64\times 10^{4}\) | EXPERIMENTAL | 25 | scale success; NOT_CERTIFIED |
| CLAIM-E026 | \(G_{64}^{M=3}\) Simpson Path-B replay: \(\lambda_{\min}\approx +2.83\times 10^{-8}\); lower \(\approx 2.73\times 10^{-8}\) at \(n_t=5\cdot 10^5\); \(n_t^\star\approx 1.50\times 10^{5}\); C14/C15 trap-neg cleared | EXPERIMENTAL | 26 | ladder through 64; NOT_CERTIFIED |
| BDG-01 | Compact-support \(\mathcal{A}\): (B2)+(B3) tautological (support exhaustion) | PROOF_CANDIDATE | 27 | definitions |
| BDG-02 | Bridge reduces to full finite positivity \(W_N\ge 0\) on each \(\mathcal{A}_N\) | PROOF_CANDIDATE | 27 | + classical Weil |
| BDG-03 | Gram PSD on \(\mathcal{S}_{N,M}\) ⇒ B1 only after SL-01–04 | DEFINED | 27 | fence |
| SL-01 | \(\lvert T(F)\rvert\le C(L)\|F\|_{C^2(L)}\) with \(C(L)=8\sinh(L/2)+2S(L)+\frac{2L}{\pi}I_\Psi\) | PROOF_CANDIDATE | 28 | B1c; Ψ★ checked |
| SL-02a | Margin-generator density in G_N^0={g(0)=0} in C2 | **REFUTED_AS_STATED_IN_C2** | 29 / review 204 | Every margin mode has second derivative zero at the origin; x^2(Lg^2-x^2)_+^3 does not. See proof/spline_density_a_n.md. |
| SL-02a-full (margin) | dense in full \(\mathcal{G}_N\) with margin centers | **FALSE** | 29 | \(\psi_k(0)\equiv 0\) |
| SL-02a-full (origin) | dense in full \(\mathcal{G}_N\) with origin mode | **REFUTED_AS_STATED_IN_C2** | 30→40 | origin-jet lock; `CX_ORIGIN_JET_C2` (alias CX-ORIGIN-JET-C2) |
| SL-02b | Density of margin squares in the declared square subclass | **OPEN** | 29 / review 204 | The generator-density premise was refuted; continuity alone does not establish image density or refute it. |
| SL-02-C | \(g\mapsto g*g\) continuous on \(\mathcal{G}_N\) | PROOF_CANDIDATE | 29 | bilinear estimate |
| QA-20 | Origin mode: \(\psi(0)=\tfrac23\); \(G_5\) cert OK at \(T_0=200\), \(n_t=5\cdot 10^5\) | EXPERIMENTAL | 30 | lower \(\approx 2.60\times 10^{-6}\) |
| CLAIM-E031 | Origin \(G_{16}\): \(\lambda_{\min}\approx 7.29\times 10^{-8}\); lower \(\approx 6.03\times 10^{-8}\) at \(n_t=5\cdot 10^5\); \(n_t^\star\approx 1.00\times 10^{5}\) | EXPERIMENTAL | 31 | `ORIGIN_G16_REPLAY_OK_CONDITIONAL_M4` |
| CLAIM-E032 | Origin \(G_{32}\): \(\lambda_{\min}\approx 1.48\times 10^{-7}\); lower \(\approx 1.45\times 10^{-7}\) at \(n_t=5\cdot 10^5\); \(n_t^\star\approx 8.77\times 10^{4}\) | EXPERIMENTAL | 32 | `ORIGIN_G32_REPLAY_OK_CONDITIONAL_M4` |
| CLAIM-E033 | Origin \(G_{64}\): \(\lambda_{\min}\approx 2.12\times 10^{-8}\); lower \(\approx 2.00\times 10^{-8}\) at \(n_t=5\cdot 10^5\); \(n_t^\star\approx 1.64\times 10^{5}\) (fail at \(10^5\)) | EXPERIMENTAL | 33 | `ORIGIN_G64_REPLAY_OK_CONDITIONAL_M4`; origin ladder closed |
| SL-03a | \(\mathcal{P}_L=\{F\in\mathcal{V}_L:\varphi_F\ge 0\}\) closed in \(C^2\) (Bochner/Fourier) | PROOF_CANDIDATE | 34 | positivity cone |
| SL-03b | C2 limits of real-even compact squares have a real-even compact L2 factor | PROOF_CANDIDATE | 34 / review 204 | Weak compactness in proof/sl03_positive_type_c2_closure.md section 4; not a factorization of all positive-type functions. |
| SL-03c | \(\mathcal{A}_L^{\square,C^2}\) closed in \(\mathcal{V}_L\) | **FALSE** / not used | 34 | regularity drop; rejected as axiom |
| SL-02a-origin | \(\bigcup_M\mathcal{S}^{\mathrm{g,ori}}_{N,M}\) dense in full \(\mathcal{G}_N\) in \(C^2\) | **REFUTED_AS_STATED_IN_C2** | 35→40 | jet lock; closed discrete \(R_N\); `CX_ORIGIN_JET_C2` (quantifier-repaired C040b) |
| SL-02b-origin | \(\bigcup_M\mathcal{S}^{\mathrm{ori}}_{N,M}\) dense in \(\mathcal{A}_N^{\square}\) in \(C^2\) | **OPEN / UNPROVED / BLOCKED_ON_SL02A_REPLACEMENT** | 35→40c | C35 proof void; Φ non-injective; not REFUTED; B1 via SL-02b **BLOCKED** |
| EC-DENSITY-C2 | Full EvenCardinalCubic density in the declared C2 generator class | **PROOF_CANDIDATE** | review 204 | New proof EC-C2-GENERATOR-REVIEW, proof/sl02_origin_density.md section 9; not the sparse carrier or weighted completion. |
| EC-DENSITY-HS | Full EvenCardinalCubic density in the actual induced weighted-Fourier norm | **OPEN** | 48 / review 204 | Unbounded point evaluation is not a density proof; no Besov identification is assumed. |
| A_N-slice | \(\mathcal{A}_N^{\mathrm{slice}}=\{F\in\mathcal{A}:\operatorname{supp} F\subset[-\log N,\log N]\}\) | DEFINED | 39 | A3-1 / A3-2 / B2–B3 class |
| BDG-class-square | \(\mathcal{A}_N^{\square}=\{g*g:g\in\mathcal{G}_N\}\) Gram/SL-02 subclass | DEFINED | 35→40b | **not** sole controlling \(A_N\); dual with slice |
| A_N-square-to-slice | Fixed-support real-even-square equality/density in the full positive-type slice | **REFUTED_REAL_EVEN_SQUARE_DENSITY** | 49 / review 204 | Simple nonreal Fourier zeros obstruct entire squares and their fixed-support Hs limits; proof/a_n_controlling_definition.md. General autocorrelation factors are a different declared model. |
| BDG-class-P | C34 provisional \(A_N:=P_{\log N}\) (positivity cone) | SUPERSEDED as bridge label | 34→35 | ambient cone SL-03a only |
| POLE01/F01-impl | poles/\(F\) closed-form formulas in `exact_*.py` | EXPERIMENTAL float eval | 17–18 | **exact analytic formula + float evaluation** — not validated exact arithmetic |
| A3-L2 | Sharp \(Q-U\) for \(N=5\) | **NOT AUTHORIZED** | 39–40 | withdrawn as free research packet |
| A3-L2-N5-0 | Problem freeze only (spec; no inequality) | OPERATOR_PACKET | 40 | `spawn_next_packet: false`; STOP until human clears |
| G1–G7 | B1a-∀M gaps: non-nesting, \(c_\star(M)\), \(M_4(M)\), \(\lambda_{\min}\downarrow\), \(\kappa\uparrow\), no identity, density≠PSD | DEFINED | 36 | see `proof/b1a_forall_m_obstruction.md` |
| KR-B1a | Finite Recipe A Path-B observations do not prove all-dimension positivity | PROOF_CANDIDATE | 36 / review 204 | A uniform positive gap is sufficient, not necessary; exact PSD may have zero eigenvalues. |
| CLAIM-E036 | Origin \(N=5\): \(\lambda_{\min}(M):10^{-4}\to 5\cdot 10^{-10}\) (\(M=0..12\)); \(\kappa:10^{2}\to 10^{8}\); all float \(>0\) | EXPERIMENTAL | 36 | `B1A_M_SCAN_LMIN_DECAY_COND_BLOWUP` |
| ND-nest-lobe | Even-lobe dyadic \(V_j^{\mathrm{lobe}}\subset V_{j+1}^{\mathrm{lobe}}\) | **FALSE** | 37 | res\(\sim 1.9\%\); `NESTED_DYADIC_FAIL` |
| ND-nest-even-S | \(S_h^{\mathrm{even}}\subset S_{h/2}^{\mathrm{even}}\) (full even cubic splines) | CLASSICAL | 37 | abstract |
| CLAIM-E037 | Nested dyadic \(N=5\): float \(\lambda_{\min}(j):4.85\mathrm{e}{-7}\to 5.64\mathrm{e}{-12}\) (\(j=0..2\)); all \(>0\) | EXPERIMENTAL | 37 | residual-floor collapse under refinement |
| EC-nest | True two-lobe \(S_h^{\mathrm{even}}\subset S_{h/2}^{\mathrm{even}}\) | PROOF_CANDIDATE | 38 | analytic mask + res\(\sim 10^{-16}\); `EVEN_SPLINE_NESTED_OK` |
| CLAIM-E038 | Even cardinal N=5 finite nesting and Gram pullback experiment | EXPERIMENTAL | 38 | Finite refinement observations, not a proof of an asymptotic normalized continuum infimum. |
| A3-pivot | Analytic W_N is a proposed next route after inconclusive finite Gram diagnostics | RECOMMENDED, NOT A THEOREM | 38 / review 204 | Raw coefficient-matrix eigenvalue decay does not determine the L2-normalized continuum infimum. |
| A3-1 | \(T=W_N\) whenever \(\operatorname{supp} F\subset[-\log N,\log N]\) | PROOF_CANDIDATE | 39 | elementary support |
| A3-2 | B1@\(N\) \(\Leftrightarrow\) Weil positivity on support width \(2\log N\) **on \(\mathcal{A}_N^{\mathrm{slice}}\)** | PROOF_CANDIDATE | 39 | not automatic for \(\mathcal{A}_N^{\square}\) alone |
| A3-poles | For real even g, the pole term is twice the square of its Laplace transform at 1/2 | PROOF_CANDIDATE | 39 / review 204 | Not the square of the Fourier transform at zero; see proof/a3_analytic_wn_skeleton.md. |
| KR-A3 | Claimed exact Yoshida threshold and method-exclusion import | OPEN_CITATION_AND_SCOPE | 39 / review 204 | C044 is a numerical comparison, not verification of that imported theorem. |
| A3-L2 (legacy row) | see A3-L2 / A3-L2-N5-0 above | superseded | 39–40 | |
| CP-01-TAIL | Cycles 36-38 record no archimedean tail; 10/16 Gram rows below `c_star*R_{T_0}` at `T_0=200` | FINITE COMPUTATION | 41 | `EXP-C041`. Superseded in substance by CP-01-PAID; retained as the reason it was run |
| CP-01-PAID | Tail computed on `[200,2643]`: 16/16 rows above floor, `lambda_min` shift <= 0.43%, 0 sign flips | FINITE COMPUTATION | 43 | `EXP-C043`. Low band bit-identical to cycles 36-38; reproduction exact to 5.5e-17. Collapse is **not** a truncation artifact |
| CP-SL01-HS | Continuity of T on fixed-support normalized Hs for s>1/2 | PROOF_CANDIDATE | 42 / review 204 | Corrected normalization and analytic majorant in proof/t_continuity_modulus.md; interval constants in evidence/reviewed/exp_c042_hs_continuity_constants_result.json; no positivity or matrix certificate. |
| CLAIM-RH | Classical Riemann Hypothesis | OPEN | — | **Never claimed from finite data** |
