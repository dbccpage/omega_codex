# Stages 2–5 Line-by-Line Audit (`toe_stages_1_6_live.md` vs `paper.md`)

**AuthorityEffect:** None.
**Audited artifact:** [toe_stages_1_6_live.md](../../nvidia/toe_stages_1_6_live.md) (Prompts 2–5, `OR-NEMOTRON-ULTRA`, `cost: 0`)
**Reference:** [paper.md](../paper.md), [lib.rs](../code/src/lib.rs), [Paper012Claims.lean](../lean/Paper012Claims.lean)

## Summary Verdict

All four free stages completed cleanly over SSE, but **every stage contains at least one concrete mathematical flaw, sloppy argument, or missing caveat**. Do **not** feed Stages 2–5 unedited into a paid Stage 7 run; use free NVIDIA `KIMI-PRO` with the corrections below explicitly attached first.

---

## Stage 2 — `OP-07` (`gen-1797645576-LumtepHgl15dNdb5vxpY`, `90.1s`)

- **Confirmed:**
  - `s(t) = arctan(3t/20)` and inertial bearings at `t = -4, 0, 4` match to 4 decimals: `(-0.5145, 0.8575, 0)`, `(0, 1, 0)`, `(0.5145, 0.8575, 0)`.
  - Twirled bearing at `t = 0`: `(0.8660, 0, 0.5000)` matches.
  - Scalar-channel invariance (`L, L_2, F_12, F_21`) holds given `|x'_tw|^2 = r'^2 + r^2 s'^2 = v^2`.
- **Errors / omissions found:**
  1. **Rounding error at `t = ±4`:** Stage 2 writes `(0.702, ±0.507, 0.5)`. Direct evaluation gives `(0.7028, ±0.5060, 0.5000)`.
  2. **Boxed condition typo:** Stage 2 writes `sin θ ≠ 0` as the separating condition. At `θ = π/2`, `sin θ = 1` and `cos θ = 0`, which stays in the `xy`-plane (same `z = 0`). The elevation-separation condition at `t = 0` is `cos θ ≠ 0`.
  3. **Missing formula:** Stage 2 omits the corrected acceleration formula `|x''_tw(t_*)|^2 = (v^4/b^2)(cos^2 θ + 1/sin^2 θ)` required by `OP-07` (verified separately in Rust `op07_twirled_acceleration_nonzero_at_closest_approach`).

---

## Stage 3 — `OP-08` (`gen-1797645666-HXNQHjEvNivLIKPMbvRY`, `420.5s`)

- **Confirmed:**
  - Three-MUB probability table, complex realization (`|0>, |+>, |+i>`), PR box (`S = 4`), Tsirelson bound `B^2 = 4I - [A_0, A_1]⊗[B_0, B_1]`.
  - Real local-tomography failure states `rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`, and explicit statement that local tomography alone does not force complex QM.
- **Errors / overclaims found:**
  1. **Invalid rebit angle-sum argument:** Stage 3 writes *"Three directions on a circle cannot have all pairwise angles π/4 (sum would be 3π/4 ≠ 2π)."* Pairwise angles between three lines on `RP^1` do not have to sum to `2π`. The actual obstruction is that placing line 1 at `0` and line 2 at `π/4` forces any line at angle `±π/4` from line 2 to be at `0` (overlap `1` with line 1) or `π/2` (overlap `0` with line 1).
  2. **Unproved minimality claim:** Stage 3 asserts *"No smaller set of procedures can achieve these separations"* without a lower-bound proof over arbitrary smaller preparation/POVM families (`6` and `5` are protocol upper bounds).
  3. **Missing composition-test count:** Stage 3's `CHSH` table (`1 + 4 = 5`) separates quantum (both real and complex) from no-signaling GPT, but does not count the procedures for the `rho_0, rho_1` real-vs-complex composition test.

---

## Stage 4 — `OP-09` (`gen-1797646086-TxTtlRM5fxKgolUPIWRh`, `168.8s`)

- **Confirmed:**
  - Divided difference `R = (φ_3 - φ_2)/(κ_3 - κ_2) - (φ_2 - φ_1)/(κ_2 - κ_1)` is invariant under `φ ↦ φ + c` and `κ ↦ κ + b`, and scales as `1/a` under `κ ↦ aκ`.
  - Unrestricted drift reproduces any three phase measurements.
- **Errors / critical missing wrapped-phase bounds:**
  1. **Wrong bounded-drift factor (`2ε` instead of `4ε`):** Under independent per-point drift `|d_i| ≤ ε` on equally spaced labels (`Δκ`), `d_3 - 2 d_2 + d_1` attains `±4ε` (at `d = (+ε, -ε, +ε)`), **not `±2ε`**. For unequal spacings `Δκ_1, Δκ_2`, the exact worst-case bound is `2ε (1/Δκ_1 + 1/Δκ_2)`, strictly larger than Stage 4's `2ε / min(Δκ_1, Δκ_2)`.
     - **Explicit counterexample defeating Stage 4 §4(a):** With `ε = 0.05`, `Δκ = 1`, exact linear law `φ_true = (0.00, 0.35, 0.70)`, and drifts `d = (0.00, -0.05, +0.05)` (all `|d_i| ≤ ε`), the observed phases are `(0.00, 0.30, 0.75)` giving `R = 0.15 > 0.10 = 2ε` — **false positive** under Stage 4's bound, correctly not rejected under `4ε = 0.20`!
     - **Scope note on our Rust crate:** `rejects_bounded_drift` in [lib.rs](../code/src/lib.rs) checks `|R| > 2 * max_step_drift`, which is valid for **step-to-step** drift `|d_{i+1} - d_i| ≤ ε`, **not** per-point drift `|d_i| ≤ ε` (which requires `4ε`).
  2. **Wrapped-phase (`mod 2π`) omission:** Stage 4 treats `φ_π^corr ∈ ℝ` as directly observed. From binary readout `P_± = (1 ± V cos φ_π^corr)/2`, only `±φ mod 2π` is accessible; branch wrapping adds `2π(n_3 - 2n_2 + n_1)` to the numerator of `R`, and sign flips break shift invariance unless unwrapping is independently certified.
  3. **Overclaimed backreaction:** Rejecting `|R| ≤ bound` falsifies only linearity in `κ` under the declared drift bound — not a nonlinear fixed-background tidal law, and not gravitational backreaction.
  4. **Monotonic `κ` reparametrization:** Not addressed beyond affine shift/scale.

---

## Stage 5 — `OP-10` (`gen-1797646255-QYhP4fQXHbpOQJGoReHR`, `192.6s`)

- **Confirmed:**
  - The four-class comparison table logic (`M` vs `F_0` vs `F_0 + drift` vs adjustable flat `Q = ∇^g - ∇^η`) and the conclusion that **no backreaction is identified** (kinematic compatibility only) are sound.
- **Concrete errors in the explicit loop & geometric phase:**
  1. **`Δτ = 0` is FALSE for the stated events:** For `p = (0, 0, 0)`, `r = (T, π/2, 0)`, `q = (2T, π/2, π/2)` on `g = -dt^2 + dz^2 + dθ^2 + sin^2 θ dφ^2`:
     - `τ_α = 2 sqrt(T^2 - (π/2)^2)` (two segments of spatial arc length `π/2`).
     - `τ_β = sqrt((2T)^2 - (π/2)^2)` (one great-circle segment of spatial arc length `π/2`).
     - `τ_β > τ_α` strictly for every finite `T > π/2` (e.g., `T = 2 → Δτ = 1.202705`, `T = 5 → Δτ = 0.382156`, `T = 10 → Δτ = 0.186501`).
  2. **Geometric phase `Δφ = A/2 = π/4` is under-specified:** The spatial `SO(2)` holonomy around the triangle is `θ = A = π/2`. A spin-`1/2` state transported under `Spin(2) → SO(2)` (`exp(-i (θ/2) σ_z)`) picks up `±A/2 = ±π/4` per eigenstate (a *relative* difference of `π/2` between `±1/2`, or `±π/4` relative to an unrotated reference). Stage 5 omits the spin axis, eigenstate choice, reference convention, and the spin-connection integral.
  3. **Minor wording ambiguity in §4:** *"Hence the joint record `(I, π/4)` is still not reproduced"* should say `(I, π/4)` fails to reproduce `(Rot_{π/2}, π/4)`.

---

## Recommendation Before Stage 7

1. **Run Stage 7 on free NVIDIA `KIMI-PRO` first** (do not authorize paid OpenRouter yet), attaching this audit and `stage6_audit_20261218.md` as mandatory correction inputs so Stage 7 does not inherit `Δτ = 0`, `2ε` per-point drift, or `L(s) = 9/8 s + 15/8 sqrt(s^2+16)`.
2. Decide whether to authorize `--allow-paid` only after inspecting `KIMI-PRO`'s output.
