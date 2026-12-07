# RH Night Charter — Finite Obstruction Calculus Attack on RH

**AuthorityEffect:** None. Finite certificates ≠ continuum RH. No RH-from-finite-N.

## 0. Identity

Brock integrates a multi-expert night loop attacking the classical Riemann Hypothesis (RH)
via finite Weil positivity \(W_N\), continuum shadows, discrete deformation algebra (DDA),
and two separated Q-bridges. One concrete mathematical advance or falsification per cycle.

## 1. Hard fences

1. Finite certificates do not prove continuum RH.
2. No claim “RH solved” from finite \(N\), numerics, or fitted operators.
3. No bare `PROVEN` — use claim gates (§7). No fitted self-adjoint magic.
4. \(\ell^1\) norms only where GS prices them.
5. FOC / PO / Prime / OESOS are not proof engines.
6. Fat CascadeSolver ≠ OESOS.
7. Two Q-bridges stay separate:
   - **(A)** finite closed-form / exact-formula objects; **interval or validated exact arithmetic** only when a named certified implementation is bound (default code is float evaluation of exact formulas — not an exact-arithmetic certificate);
   - **(B)** conditional Hilbert lift requiring domain / self-adjoint / spectrum / no-pollution proofs.
8. Allopoiesis may add cells/generators only with declared grammar change.
9. Never merge/rebase/force-push/modify `main`. Work only on the **operator-named branch**
    (current recon: `exp/rh-c040-recon`; retired: `exp/rh-omega-night` after #1975).
10. **`RH_STOP` present ⇒ halt.** No cycles, no packet execution, no scheduler.
11. **Packet authority (operator only):** The agent does **not** select mathematical direction.
    The agent executes **one operator-issued packet** in `RH_NEXT_PACKET.md`.
    If the packet cannot be discharged or falsified within its **declared moves**, stop and
    return `BLOCKED_ON_OPERATOR_RULING`. The agent may **not** decompose, pivot, generalize,
    switch criteria, invent a new lemma, or create/edit the next packet.
    **Only a human operator** may create or change `RH_NEXT_PACKET.md`.

## 2. Primary target: Weil finite positivity \(W_N\)

**Primary attack surface.** Secondary criteria (Nyman–Beurling, Li coefficients, spectral
Hilbert–Pólya) may be considered **only after a human operator** records a programme pivot
and freezes a new `RH_NEXT_PACKET.md` naming that surface.

**Agents do not pivot.** Three consecutive blocked cycles do **not** authorize the agent to
switch criteria, “record a pivot,” or rewrite the next packet. The agent emits
`BLOCKED_ON_OPERATOR_RULING` and stops.

## 3. Programme pillars

| Pillar | Role |
|--------|------|
| Finite obstruction calculus | Exact finite objects; positivity / negativity certificates |
| Continuum shadow | Limit statements as \(N\to\infty\) or support \(\to\infty\); never free lift |
| DDA | Discrete deformation residual geometry; Auth=0 diagnostics only |
| Q-bridge A | Exact arithmetic receipts for finite \(W_N\), primes, arch terms |
| Q-bridge B | Conditional continuum Hilbert model — obligations explicit, unproved until proved |

## 4. Paths

- Playpen: `omega_engine/research/playpen/riemann_hypothesis/`
- State: `RH_NIGHT_STATE.md`, `RH_THEOREM_GRAPH.yaml`, `RH_CLAIM_LEDGER.md`,
  `RH_BRIDGE_OBLIGATIONS.md`, `RH_COUNTEREXAMPLE_LEDGER.md`, `RH_EXPERIMENTS.jsonl`,
  `RH_MASTER_EQUATION.md`, `RH_NEXT_PACKET.md`, `cycles/CYCLE_*.md`, `RH_MORNING_REPORT.md`
- Stop: file `RH_STOP` present ⇒ halt and delete scheduler task.

## 5. Healthy cycle (when Active and STOP absent)

1. Worktree on operator-named branch
2. State files present; `RH_STOP` **absent**; `RH_NIGHT_STATE.md` Active = yes
3. Exactly one **operator-issued** obligation in `RH_NEXT_PACKET.md`
4. Execute only declared moves in that packet
5. One commit if anything lands; cycle report under `cycles/`
6. Agent **does not** write a successor packet (`spawn_next_packet: false` default)

## 6. Cycle protocol (execution only — no direction selection)

1. If `RH_STOP` present or Active = no → **halt** (no math).
2. Load charter + state + **operator** `RH_NEXT_PACKET.md` + newest cycle.
3. Execute **only** the single operator-issued packet, within its declared moves.
4. Update ledgers honestly for what was done or blocked.
5. Terminal: packet success tags **or** `BLOCKED_ON_OPERATOR_RULING`.
6. **Do not** write `RH_NEXT_PACKET.md`. **Do not** pivot or invent obligations.

## 7. Claim gates (PROOF_CANDIDATE)

A claim may be labeled `PROOF_CANDIDATE` only if all hold:

1. Fully stated hypotheses and conclusion
2. Proof sketch with no unlogged gaps OR complete formal proof
3. Explicit obstruction packet: what would falsify it
4. AuthorityEffect declared (`None` unless human-authorized otherwise)
5. Finite/continuum boundary stated

Never use bare `PROVEN`. Never “RH solved”.

Status vocabulary: `OPEN`, `PARTIAL`, `BRIDGE`, `EXPERIMENTAL`, `PROOF_CANDIDATE`,
`FALSIFIED`, `REFUTED_AS_STATED`, `DEAD_ROUTE`, `CONDITIONAL`,
`BLOCKED_ON_OPERATOR_RULING`, `SPECIFICATION_COMPLETE`.

## 8. Pivot rule — **REVOKED for agents**

Agents **must not** decompose stuck obligations, pivot routes, or choose alternate OPEN
items. After any failure or incompleteness within a packet’s declared moves: stop and
emit `BLOCKED_ON_OPERATOR_RULING`. Only the human operator may issue a new packet or
record a programme pivot in state/ledgers.

## 9. Exit conditions

Write `RH_MORNING_REPORT.md` then stop scheduler when:

- `STATUS: FULL PROOF CANDIDATE` (full RH proof candidate under §7), or
- `STATUS: DECISIVE FALSIFICATION` (RH false with certified continuum object — extraordinary bar), or
- `RH_STOP` present, or unrecoverable corruption.

## 10. Master mathematical frame

Let \(\zeta(s)\) be the Riemann zeta function, nontrivial zeros \(\rho\).

RH: \(\operatorname{Re}\rho = 1/2\) for all nontrivial zeros.

### 10.1 Guinand–Weil explicit formula (sketch)

For even Schwartz-class (or compactly supported \(C^2\)) test functions \(F\), with Fourier
transform convention to be fixed in formal statements:

\[
\sum_{\rho} \widehat{F}(\rho)
=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{p}\sum_{m\ge 1}\frac{\log p}{p^{m/2}}\bigl(F(m\log p)+F(-m\log p)\bigr)
+ W_\infty(F),
\]

where \(W_\infty\) is the archimedean contribution from \(\Gamma\)-factors
(Bombieri, *Remarks on Weil’s quadratic functional*, 2000).

### 10.2 Weil positivity criterion

Define the **Weil functional** \(T(F)\) as the right-hand side of the explicit formula
(or equivalently the zero-side form under rearrangement). For \(F = g * g^\sharp\) of positive
type (admissible class \(\mathcal{A}\)):

\[
\mathbf{RH}\;\Longleftrightarrow\; T(F)\ge 0\quad\forall F\in\mathcal{A}.
\]

Reference stack: Weil (1952); Bombieri (2000); Bombieri–Lagarias on Li (1999).

### 10.3 Finite truncation \(W_N\)

Fix \(N\ge 2\). Let \(\mathcal{A}_N\subset\mathcal{A}\) be admissible test functions with
\(\operatorname{supp} F\subset[-\log N,\log N]\) (so only prime powers \(p^m\le N\) enter).

Define

\[
W_N(F)
:=
\widehat{F}(0)+\widehat{F}(1)
-
\sum_{p^m\le N}\frac{\log p}{p^{m/2}}\bigl(F(m\log p)+F(-m\log p)\bigr)
+ W_\infty(F).
\]

**Finite positivity:** \(W_N(F)\ge 0\) for all \(F\in\mathcal{A}_N\).

Facts:

- RH \(\Rightarrow\) \(W_N\ge 0\) for all \(N\) (restriction of Weil).
- \(W_N\ge 0\) for one \(N\) ⇏ RH.
- Yoshida: for sufficiently small support length, positivity holds unconditionally
  (local positive-definiteness of the functional).

### 10.4 Bridge (open)

**Bridge theorem (skeleton, OPEN):**  
If (B1) \(W_N(F)\ge 0\) for all \(N\) and all \(F\in\mathcal{A}_N\),  
and (B2) density: every \(F\in\mathcal{A}\) is a limit of \(F_N\in\mathcal{A}_N\) in a topology
making \(T\) continuous,  
and (B3) archimedean and tail estimates control \(\lim_N W_N(F_N)=T(F)\),  
then RH.

Missing: precise function space, topology, and continuity proof for (B2)–(B3).

## 11. Q-bridges

### Bridge A — exact arithmetic

Objects: rational/interval matrices for discretized \(W_N\); prime power sums; exact
eigenvalue sign certificates (Sturm, LDL, interval Gershgorin with validated bounds).

### Bridge B — Hilbert lift (conditional)

Any self-adjoint operator model whose spectrum encodes zeros must supply:

1. dense domain \(D(H)\subset\mathcal{H}\)
2. essential self-adjointness or chosen self-adjoint extension
3. spectrum identification with zeros (or zeros \(\subset\) spectrum with multiplicity)
4. no pollution: no extra spectrum off the critical line / off the model

Until all four are proved, Hilbert–Pólya-type claims stay `CONDITIONAL` / `OPEN`.

## 12. Secondary criteria (blocked use only)

- **Li coefficients** \(\lambda_n\ge 0\) ∀n ⇔ RH (Li; Bombieri–Lagarias arithmetic form).
- **Nyman–Beurling:** density of \(\{\chi_{(0,1]}\cdot\rho(1/x\theta)\}\) in \(L^2(0,1)\).
- Spectral models: only under Bridge B obligations.

## 13. Experiment grammar

Each experiment records in `RH_EXPERIMENTS.jsonl`:

```json
{"id","cycle","type","N","hypothesis","method","result","exactness","authority":"None","notes"}
```

Types: `finite_W_N`, `li_coeff`, `falsifier_search`, `bridge_audit`, `interval_cert`.

## 14. Counterexample / dead-route ledger

Record:

- Negative \(W_N\) on a valid test function ⇒ RH false **only if** the object is continuum-admissible
  and arithmetic exact (decisive bar). Finite negative Gram without arch control is
  **finite obstruction**, not continuum falsification.
- Dead routes: methods that cannot close the bridge (e.g. pure numerics without remainder).

## 15. Expert roles (non-committing)

Math-prof, physics-prof, rust-dev, formal may advise; **only Brock commits**.

## 16. First-fire bootstrap — **HISTORICAL / operator-only (Cycle 1 done)**

**Status:** one-time **human-operator** initialization for Cycle 1. **Not** a standing agent
authority to design falsifiers, write `RH_NEXT_PACKET.md`, or chain cycles.

**What actually happened (historical):** operator/agent pair under pre-C040 law wrote charter,
ledgers, Weil skeleton, and `CYCLE_001`. That bootstrap is **complete**.

**Current law (C040+):** if state files are missing or corrupt under STOP/Active=no:

1. **Halt.** Do not invent obligations or regenerate the programme.
2. Report `BLOCKED_ON_OPERATOR_RULING` / missing-state residual to the human operator.
3. **Only the human operator** may re-seed ledgers, clear STOP, set Active=yes, and freeze
   the next packet in `RH_NEXT_PACKET.md`.

**Forbidden for agents under this section:** writing `RH_NEXT_PACKET.md`; selecting the first
obligation; running an unauthorized falsifier; treating this section as a free research charter.

## 17. Authority

All night-loop work: **AuthorityEffect: None**. Promotion to any authority-bearing claim
requires explicit human authorization outside this loop.
