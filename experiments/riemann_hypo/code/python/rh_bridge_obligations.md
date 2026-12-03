# RH Bridge Obligations

**AuthorityEffect:** None  
**Updated:** Cycle 040 / 040b (operator reconciliation + OMC honesty repair / STOP)

## Q-Bridge A — finite closed-form / arithmetic (not auto-certificate)

Default implementations (`exact_poles.py`, `exact_F.py`) are **closed-form formulas
evaluated in floating arithmetic**. Validated exact/interval arithmetic is a separate
binding — not assumed. Path A \(M_4\) enclosure alone does **not** certificate a Gram:
pole/\(F\)/arch/assembly/eigensign arithmetic must also be controlled.

| ID | Obligation | Status | Priority |
|----|------------|--------|----------|
| QA-01–13 | Weil finite, closed-form poles/\(F\), \(G_5\) conditional margin, Lip \(M_2\) | DONE (float/conditional) | — |
| QA-14 | \(G_{16}\) numerical margin (conditional majorants) | DONE (cycle 21): **NT_STAR~3.4e7 > 2e6** | — |
| QA-15 | Tighter Weyl \(\varepsilon\le c_\star E_T\), \(c_\star=(3d-1)/2=5.5\) | DONE (cycle 22) | — |
| QA-16 | Simpson \(W_\infty\)+\(M_4\) under \(c_\star\) | DONE (cycle 23) Path B | — |
| QA-17 | Simpson-assembled \(G_{16}\) witness | DONE (cycle 24) Path B replay | — |
| QA-18 | Scale Simpson replay stack to \(G_{32}\) | DONE (cycle 25) Path B | — |
| QA-19 | Scale Simpson replay stack to \(G_{64}\) | DONE (cycle 26) Path B | — |
| QA-13b | Closed-form digamma \(M_2\)/\(M_4\) | OPEN | P2 |
| Path-A-M4 | True enclosure \(\|f^{(4)}\|_\infty\) | OPEN | honesty |
| Path-A-arith | Validated arith for poles/\(F\)/arch/assembly/sign | OPEN | after Path-A-M4 design |

## Q-Bridge B / continuum bridge

| ID | Obligation | Status | Priority |
|----|------------|--------|----------|
| QB-01 | B1 skeleton: class \(\mathcal{A}\), \(\tau_{C^2}\), B1–B3 split | DONE (cycle 27) | — |
| SL-01 | Continuity modulus \(\lvert T\rvert\le C(L)\|F\|_{C^2(L)}\) | DONE (cycle 28) | — |
| SL-02 | Spline density: margin \(\subset\mathcal{G}_N^{0}\); origin value repair | PARTIAL (29–30) | — |
| QA-20–23 | Origin-mode + Gram ladders | DONE Path B replay only | — |
| SL-03a | \(\mathcal{P}_L\) closed under \(C^2\) limits (ambient cone) | DONE (cycle 34): PROOF_CANDIDATE | — |
| SL-03b | \(L^2\) factorization of limits of squares | DONE (cycle 34): PROOF_CANDIDATE | — |
| SL-03c | \(C^2\)-generator squares closed | KILLED (cycle 34) | — |
| SL-02-origin | Origin-spline density in full \(\mathcal{G}_N\) in \(C^2\) | **REFUTED_AS_STATED_IN_C2** (C40; quantifier repair C040b) | — |
| SL-02b-origin | Origin squares dense in \(\mathcal{A}_N^{\square}\) in \(C^2\) | **OPEN / UNPROVED / BLOCKED_ON_SL02A_REPLACEMENT** | — |
| EC-DENSITY-C2 | EvenCardinal density in \(\mathcal{G}_N\) in \(C^2\) | OPEN (new ID; not issued) | — |
| A_N-slice | Support-slice class for A3-1/A3-2/B2–B3 | DEFINED (cycle 39) | — |
| BDG-class-square | \(\mathcal{A}_N^{\square}\) Gram/SL-02 subclass (not sole \(A_N\)) | DEFINED (35; demoted C040b) | — |
| A_N-square-to-slice | Positivity lift square → slice | **CLOSED_IN_HS** (cycle 49) | Boas-Kac + `EC-DENSITY-HS` |
| B1a-∀M | \(W_N\ge 0\) on all origin spline spaces at fixed \(N\) | OPEN; KR-B1a blocks Recipe A scale-up | blocked |
| QA-24 | Even-lobe dyadic nest | KILLED (cycle 37) | — |
| QA-25 | True \(S_h^{\mathrm{even}}\) nested | DONE (cycle 38) | — |
| A3 | Analytic \(W_N\) skeleton on **slice** | DONE (cycle 39): A3-1/2 + KR-A3 | — |
| A3-L2-N5 | Inequality / coercivity attack | **NOT AUTHORIZED** | — |
| A3-L2-N5-0 | Problem freeze only | **OPERATOR_PACKET**; STOP active | **gate** |
| SL-04 | Sparse Gram → ∀\(N\) on named class | OPEN | P1 after freeze |
| B1 full (slice) | \(W_N\ge 0\) on all of \(\mathcal{A}_N^{\mathrm{slice}}\) for every \(N\) | OPEN / blocked | — |
| B1 square only | \(W_N\ge 0\) on \(\mathcal{A}_N^{\square}\) | OPEN / blocked; **weaker** than B1 full | — |
| B2/B3 | Density + limit exchange on compact-support \(\mathcal{A}\) via slices | PROOF_CANDIDATE; square density blocked | — |

## Governance

| Item | Status |
|------|--------|
| Loop Active | **no** (`RH_STOP` present) |
| Agent may select/pivot/spawn packets | **no** |
| Resume handshake | human: delete STOP + Active=yes + freeze next packet (all three) |
| Automated STOP consumer | **none in this PR** (charter discipline only) |
| Next math derivation | none until human resume handshake then issues A3-L2-N5-1+ |
