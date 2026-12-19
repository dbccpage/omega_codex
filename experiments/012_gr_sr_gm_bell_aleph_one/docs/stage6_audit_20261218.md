# Stage 6 Cross-Document Audit (`toe_stages_1_6_live.md` vs `paper.md`)

**AuthorityEffect:** None.
**Audited artifact:** [toe_stages_1_6_live.md](../../nvidia/toe_stages_1_6_live.md) (Prompt 6, `OR-NEMOTRON-ULTRA`, response `gen-1797645086-PQKJB9EDCRyLuGLrghjn`, `Finish reason: stop`, `336.4s`, `64,009` in / `15,068` out, `cost: 0`)
**Reference:** [paper.md](../paper.md)

## 1. Confirmed Against `paper.md`

- Joint GR–QM kinematic compatibility vs open dynamics (`A-28`, `A-29`, `A-30`).
- CHSH / PR box weights `3/16` and `-1/16`, `N*(4) = 1/2`, `N*(12/5) = 1/10`, `||q||_1 = 1 + 2 N* = S/2` (`paper.md` lines `1402–1409`, `A-20`, `A-21`).
  - Independent arithmetic check on Countermodel #2: `q(a0,a1,b0,b1) = (1/16)(1 + a0*b0 + a0*b1 + a1*b0 - a1*b1)` evaluates to `3/16` (8 times) and `-1/16` (8 times), summing to `1`, with negative mass `N* = 1/2` and exact PR correlators.
- Hidden-null `CM-P-03` numbers: `(D12^2, D13^2, D23^2) = (9, 16, 25)`, Ship 4 `(25, 16, 9)`, Ship 5 `(25, 16, 73)`, `D45^2 = 62` vs predicted `64`, `delta_45 = 1` (`paper.md` lines `835–842`, `1830`).
- `L^1 -> L^2` non-embedding of ordinary `L^1` and non-quantization boundary (`A-22`–`A-24`, `CR-14`).
- Non-privileged clock ensemble calibration (`A-01`–`A-03`), unequal histories (`A-13`), non-uniqueness of signature vs metric (`A-06`, `A-15`, `CR-04`).

## 2. Errors, Overclaims, and Missing Caveats Found

| Location | Issue | Source Check in `paper.md` | Required Disposition |
|---|---|---|---|
| **Countermodel #4** | Writes round-trip delay `L(s) = 9/8 s + 15/8 sqrt(s^2 + 16)` and `Δ²L(0) = 15/4`. | `paper.md` §II.1 (`T-SR-03`, lines `954–970`): for centered transverse inertial flyby, the round-trip delay is symmetric `L(m) = 2 sqrt(v^2 m^2 + b^2)` (`L(0) = 2b`, `L''(0) = 2v^2/b`). `9/8 s + 15/8 sqrt(s^2 + 16)` conflates the asymmetric *directed* comparison `F(e) = γ e + sqrt(γ^2 v^2 e^2 + b^2)` with `L(m)`. | **REJECT formula**; keep qualitative projection-obstruction point (`Δ²‖d‖ != ‖Δ²d‖`). |
| **Countermodels #1 & #9** | Asserts Rindler `S_{ij}` equals hyperbolic distance in `H^2` with `B^(1)` signature `(2,1)`, and asserts Schwarzschild spatial slice gives `B^(1)` signature `(2,1)` locally. | `paper.md` `EXP-06` / `A-15`: only derives the 1D Rindler optical-delay expansion `T(L) = 2L - gL^2 + (2/3)g^2 L^3 + O(L^4)` and notes the negative quadratic residual without curvature. | **HOLD** as unverified extension outside `paper.md`. |
| **Section 1, Row 4 (`R,S,W`)** | Writes `W -> W + h_j - h_i` without specifying normalized units `u_i = h_i / a_i`. | See [paper_claim_ledger.md](../paper_claim_ledger.md) `OP-06` and [lib.rs](../code/src/lib.rs) `apply_origin_gauge`. | **CLARIFY** normalized gauge shift `u_i = h_i / a_i`. |
| **Section 2 (`O_1`, `O_2`, `O_3`)** | Labels `{O_1, O_2, O_3}` as the "smallest set of independent mathematical obstructions" across all four domains. | No minimality or independence proof is supplied in Stage 6 or `paper.md`. | **DOWNGRADE** from proved minimality claim to organizing taxonomy. |
| **Stage 6 Input Scope** | Stage 6 noted that only Prompt 1 (not Prompts 2–5) was chained into its input when run as `nvidia.py 1 6`. | Expected from our earlier `1 6` smoke test. | Re-run Stage 6 (or feed Stages `1–5` into Stage 7) after Stages `2–5` complete. |

## 3. Disposition

Stage 6 is **useful as a cross-document synthesis draft**, not as verified proof. Do **not** authorize paid Stage 7 solely on Stage 6 until Stages `2–5` complete and Countermodel #4 is corrected in the chained summary.

