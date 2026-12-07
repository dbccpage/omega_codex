# RH estate — review and a 15-step advance plan

**Relocated:** `coda_university/coda_genx/4_do_not_work_on/riemann_hypothesis`
→ `coda_all_universe/1_the_tower/riemann_hypothesis`.
182 files, all detected by git as R100 renames. The three halt surfaces travelled
intact: `rh_stop`, `rh_night_state.md`, `omega_integrity/operator_authority.yaml`.

**AuthorityEffect: None.** Nothing below claims RH progress.

---

## 0. Read this before step 1: the estate is under an operator halt

The move does not clear it. Three independent, mutually reinforcing locks:

| Surface | State |
|---|---|
| `rh_stop` | present → `ExecutionAuthority (RH derivation) = HALTED while this file exists` |
| `rh_night_state.md` | `Active = no`; *"Mathematical execution FORBIDDEN until operator resume handshake completes"* |
| `omega_integrity/operator_authority.yaml` | `authorized_packet_ids: []` — empty |

`rh_stop` forbids, by name: **A3-L2 / Q-U inequality packets; new RH lemmas
marketed as progress toward RH; new Gram ladders or density "repairs" under old
IDs; agent select / pivot / spawn of RH research packets.**

`rh_next_packet.md` is blunter still: `spawn_next_packet: false`, and
*"Agent may invent lemmas / pivot / rewrite this file: **NO**"*. It permits
`OMEGA-RESEARCH-INTEGRITY-1` only, and states *"Not an open-ended RH proof
programme."*

The gate is designed to be agent-proof: *"agents may not mint authorization by
constructing OperatorAuthoritySnapshot or passing allowlists to AuthorityGate."*
And: **"Integrity work must not clear this halt."**

**So a plain reading of "advance it 15 steps toward a final solution" is the thing
all three locks exist to prevent.** You are the human operator and can lift it —
I cannot, and condition 1 of the documented resume is literally *"human removes or
rewrites this file"*. The plan below is therefore banded by what each step needs.

**Resume handshake (human-only, all four required):**
1. remove or rewrite `rh_stop`
2. `Active = yes` in `rh_night_state.md` — derivation, not hygiene-only
3. the derivation packet id listed in `operator_authority.yaml`
4. execution via `rh_execute.py`, not bare `experiments/exp_*.py`

---

## 1. Where the programme actually stands

This is a mature, well-governed estate that hit a wall and recorded it honestly.
`CLAIM-RH` reads **OPEN — "Never claimed from finite data."**

**The architecture.** Weil positivity → finite Gram PSD ladders on spline classes
→ a bridge lifting finite positivity to the classical statement. Obligations split
`B1`/`B2`/`B3`; `B2`+`B3` are tautological on compact support (`BDG-01`), so
everything rests on `B1`.

**What works.** The numerical ladder runs: Simpson-assembled Gram matrices with
λ_min > 0 through `G_16`, `G_32`, `G_64`, and an origin-mode ladder likewise
(`CLAIM-E024`–`E026`, `E031`–`E033`). `c_★ = (3d−1)/2 = 5.5` replaced a crude `3d`
(`TW-01`). Support and pole lemmas are elementary and clean (`A3-1`, `A3-poles`).

**Three walls, all self-diagnosed.**

1. **The M4 fence.** Every positivity margin depends on
   `M4_declared = 1.25 × sampled_finite_difference_max` — a *sampled* majorant, not
   a supremum bound. The ledger is explicit: these are
   *"conditional numerical replays, not rigorous finite PSD certificates"*, and a
   valid `M4` would control only the **quadrature remainder**, not pole/`F` float
   evaluation, assembly, or eigensign. `Path-A-M4` (true enclosure of
   `‖f⁽⁴⁾‖_∞`) is **OPEN**. Until it and `Path-A-arith` land, no numerical result
   is a certificate.

2. **The density wall.** `SL-02a-origin` is **REFUTED_AS_STATED_IN_C2** (origin-jet
   lock, `CX_ORIGIN_JET_C2`); `SL-02a-full (margin)` is **FALSE** (`ψ_k(0) ≡ 0`);
   `SL-03c` is **FALSE** and rejected as an axiom. Consequently
   `SL-02b-origin` is **OPEN / BLOCKED_ON_SL02A_REPLACEMENT** and *"B1 via SL-02b
   is BLOCKED"*. `EC-DENSITY-C2` is named as the candidate replacement but
   deliberately **not issued** — *"do not silent-repair SL-02; needs operator
   packet."*

3. **The method kill.** `KR-A3`: mesh/elementary termwise methods **cannot** give
   `B1` for `log N > L₀` (Yoshida). `A3-pivot` is a standing programme ruling:
   *"Mesh B1a-∀ blocked by λ_min → 0; prefer analytic W_N."* `CLAIM-E036`–`E038`
   show it empirically — λ_min decays to `5·10⁻¹⁰` and then `5.6·10⁻¹²` under
   refinement while κ blows up to `10⁸`, with nesting repaired and the gap still
   collapsing. `G1`–`G7` name seven distinct obstructions to `B1a-∀M`.

**And one more open bridge:** `A_N-square-to-slice` — without it,
*"Gram ⇏ exact Weil on support width."* The square class `A_N^□` and the slice
class `A_N^slice` are dual, and neither alone is the controlling class.

**Read together:** the finite/numerical route is *empirically alive but
certificate-less*, the density lemma that would lift it is refuted-as-stated, and
the programme's own ruling is to abandon mesh refinement for an analytic `W_N`
attack. Any plan that keeps pushing Gram ladders is pushing on the wall the estate
already documented.

---

## 2. The 15 steps, banded by the authority each needs

### Tranche A — executable **now**, under the existing halt (steps 1–5)

These are `OMEGA-RESEARCH-INTEGRITY-1` work, explicitly allowed. **None claims RH
progress**, and none may be cited as such.

**1. Ω0 — freeze the claim graph and complete the defect ledger.**
`rh_theorem_graph.yaml` against `rh_claim_ledger.md` against
`rh_counterexample_ledger.md`: every ID reconciled, every `FALSE` / `REFUTED` row
carrying its refuting artifact, every superseded ID pointing at its successor.
Output: one frozen graph with no dangling or contradictory nodes.

**2. Ω1 — write the typed semantic contract.** Carrier, support, topology,
normalization, linearity/quadraticity, representation paths, authority. The
estate's hardest errors were *class* confusions (`A_N^□` vs `A_N^slice`;
`P_{log N}` used as a bridge label then superseded). A type discipline that makes
those unstateable is worth more than another ladder rung.

**3. Ω2 — the immutable receipt DAG.** `RawReceipt` + `Assessment` with producer
and dependency hashes, so every numerical claim binds to the exact code and inputs
that produced it. The estate has 36 JSON artifacts; make them replayable or mark
them dead.

**4. Ω3 — harden the authority gate to close the legacy hole.** The honest ceiling
today is `GATE_LIBRARY_IMPLEMENTED_PARTIAL`: `rh_execute.py` is fail-closed, but
`python experiments/exp_*.py` is **NOT_ENFORCED**. Route the legacy entrypoints
through the gate and raise the ceiling — or, if some cannot be routed, say which
and why in the ledger.

**5. Ω4 + regression corpus — encode the failure classes as tests.** Extend
`test_m4_sampled_is_not_supremum.py` and
`test_path_b_no_false_certificate_keys.py` into a suite that fails on: any
certificate key emitted under a sampled `M4`; any `SL-02a` resurrection under an
old ID; any bare `PROVEN`; any Gram result quoted without its conditionality.
**This is the highest-value step in Tranche A** — it makes the three walls
mechanically unforgettable.

### Tranche B — needs the halt lifted, but adds no new mathematics (steps 6–10)

Each of these converts an existing conditional result into a certified one. None
invents a lemma. **All require the four-condition handshake**, and I would ask you
to sign each packet id explicitly.

**6. Path-A-M4: a true enclosure of `‖f⁽⁴⁾‖_∞`.** Interval arithmetic or an
analytic bound over the integration interval. `QA-13b` (closed-form digamma
`M₂`/`M₄`) is the named sub-obligation. This is the single highest-leverage
technical step in the estate: it converts *every* Path-B replay from
"conditional on a sampled majorant" to "conditional on the remaining stage
bounds".

**7. Path-A-arith: validated arithmetic for the non-quadrature stages.** Poles,
`F`, arch, assembly, eigensign — the ledger names all five. Only when these exist
may the total perturbation inequality
`λ_min(G_true) ≥ λ_min(G_num) − E_quad − E_poles − E_F − E_arch − E_assembly − E_eig`
be written. Until then, do not write it.

**8. Re-issue `G_16`/`G_32`/`G_64` as certificates, not replays.** With 6 and 7 in
hand, the existing ladder re-runs as genuine finite PSD certificates. Expect the
margins to shrink; report the certified values even if they are worse. If a rung
fails to certify, that is a result — record it, do not retune.

**9. Mechanize the elementary tier in Lean 4.** `A3-1` (support ⇒ `T = W_N`),
`A3-poles` (`F̂(0) + F̂(1) = 2ĝ(0)² ≥ 0`), `TW-01` (`‖E‖₂ ≤ ((3d−1)/2)E_T`),
`SIMP-01` (composite Simpson remainder), `BDG-01`. All are elementary and
classical; mechanizing them is the estate's first real Lean evidence, and the
ledger currently records **Lean: NOT_ATTEMPTED**. Cite them at
`LEAN PROVED (RECEIPTED)` only with a build receipt and axiom sweep.

**10. Close `A_N-square-to-slice` or refute it.** The density/equality bridge from
the square class to the slice class. Without it Gram positivity does not reach
Weil positivity on support width, so it gates the entire finite→continuum lift. A
clean refutation is as valuable as a proof and would redirect steps 11–15.

### Tranche C — the mathematical advance; full operator resume (steps 11–15)

**These are the steps that would actually move toward a solution, and every one is
forbidden today.** Do not begin them without a signed derivation packet.

**11. Issue `EC-DENSITY-C2` as an operator packet.** EvenCardinalCubic span dense
in `G_N` under `C²`. The ledger names it and pointedly refuses to let an agent
raise it: *"do not silent-repair SL-02; needs operator packet."* It is the
designated replacement for the refuted `SL-02a`. Either it holds — unblocking
`SL-02b-origin` and with it `B1` — or the origin-jet lock is fundamental and the
spline route is dead. Both outcomes are decisive.

**12. Take the `A3-pivot` seriously: attack `W_N` analytically.** The programme's
own cycle-38 ruling. `CLAIM-E036`–`E038` establish that mesh refinement drives
λ_min → 0 with κ → 10⁸ even after nesting is repaired (`EC-nest`), so the
numerical route cannot reach `B1a-∀M`. An analytic treatment of `W_N` on the slice
class is the recommended successor and has never been attempted.

**13. Confront `G1`–`G7` head-on.** Non-nesting, `c_★(M)`, `M₄(M)`, `λ_min ↓`,
`κ ↑`, no identity, density ≠ PSD. `KR-B1a` already shows sparse Path-B replays
cannot give `B1a-∀M` without a uniform gap or nesting. Each obstruction should end
as: overcome, or proved to be a genuine barrier. Seven honest barrier proofs would
be a publishable paper on their own and would sharply delimit what the finite
programme can ever deliver.

**14. State the finite→continuum bridge as a single theorem, with its imports
named.** `BDG-02` reduces the bridge to full finite positivity `W_N ≥ 0` on each
`A_N`, plus classical Weil. Write that as one statement over one object — carrier,
class, topology, and every imported classical input explicit. This is the RH
analogue of the `R0` threading problem in the finite-QM app: today the bridge is a
conjunction of obligations rather than a derivation.

**15. Terminal verdict.** One of exactly three, written and defended:
- the bridge closes and RH follows from the finite programme plus named classical
  imports (extraordinary — expect to fail here, and audit hardest if you do not);
- the bridge provably cannot close by this route, with the barrier exhibited
  (`KR-A3` and `G1`–`G7` are already most of the way to this, and it is the
  **most likely** honest terminus);
- the bridge reduces to a precisely stated open problem strictly weaker than RH.

**A sharp negative result here is the expected and the valuable outcome.** The
estate is already 40 cycles of disciplined work; its most probable contribution is
an exact statement of why finite Weil-positivity methods stop where they do.

---

## 3. What I recommend

Run **Tranche A now** — it is authorized, it is genuinely useful, and step 5 in
particular locks in three hard-won negative results so they cannot be quietly
re-litigated.

Then decide deliberately whether to lift the halt. If you do, **6 → 7 → 10 → 11**
is the critical path: certify the arithmetic, then settle the two bridges that
gate everything. Steps 12–13 only pay off once 10 and 11 have resolved, because
their answers determine whether an analytic `W_N` attack is a promising direction
or a longer walk into the same wall.

I have not modified `rh_stop`, `rh_night_state.md`, or `operator_authority.yaml`,
and I will not. Lifting the halt is a human act by the estate's own design, and
that design looks correct to me.
