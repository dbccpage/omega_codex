# RH continuum work order — the price ledger

**Packet:** `RH-CONTINUUM-PRICE` (authorized 2026-09-05, `omega_integrity/operator_authority.yaml`)
**AuthorityEffect:** None. Nothing here claims RH progress. `CLAIM-RH` remains **OPEN**.
**Operator instruction:** *"Do not forbid the continuum, price it and advance into it."*

---

## 0. What "pricing" means, and why it is not a fence

A **fence** says: do not go there. A **price** says: here is the object, here is what
it costs to use it, here is the receipt that discharges the cost, and here is what
breaks if the cost was mis-stated.

This estate has been good at fences and bad at prices. `proof/m4_sampled_not_supremum.md`
is an excellent fence. `rh_stop` was an excellent fence. What has been missing is the
other column: for each continuum object the programme actually touches, *what does it
cost, and has that cost been paid on this particular receipt?*

Every row below is a continuum passage the programme **already makes**. None of them
is optional and none of them is new. The work order does not propose entering the
continuum. It observes that the programme has been in the continuum from cycle 1 and
asks what the entry cost.

---

## 1. Thesis: there is no finite programme here, and there never was

Three of the estate's load-bearing objects are continuum objects wearing finite clothes.

**The archimedean term is an improper integral.**
`W_∞(F) = (1/π)∫₀^∞ φ(t)Ψ(t) dt`, over an unbounded domain, of a transcendental
integrand. Every Gram matrix in this repository is assembled from it. `src/archimedean.py`
documents its own quadrature as *"tail omitted"*.

**`M₄` is a supremum over an uncountable set.**
`‖f⁽⁴⁾‖_∞` on `[0,T₀]`. The estate replaces it with `1.25 ×` a max over a finite grid.
That substitution is the continuum entering unpriced, and the estate already knows it —
`proof/m4_sampled_not_supremum.md` is exactly this observation, correctly made.

**`B1@N` is not a finite statement.**
`A3-1`/`A3-2` prove `W_N = T` on `A_N^slice`, and `A_N^slice` is an infinite-dimensional
function space. So `B1@N` **is** Weil positivity on support width `2 log N`. `KR-A3` is
the estate discovering, in cycle 39, that its "finite" target was never finite. That is
the single most valuable thing in the estate and it deserves to be read as a pricing
result, not only as a method kill.

Read together: the finite programme is a **discretization** of a continuum problem, and
the walls it hit are the places where the discretization's error was never charged
against the margin it was reporting. The instruction "price it" is therefore not a
change of direction. It is the missing column.

---

## 2. The price ledger

| ID | Continuum object | Currently paid | Price | Type on discharge |
|---|---|---|---|---|
| ~~**CP-01**~~ | `∫₀^∞` archimedean tail | **PAID 2026-09-05** — computed on `[200, 2643]`, `EXP-C043` | — | `FINITE COMPUTATION` |
| **CP-02** | `‖f⁽⁴⁾‖_∞` (a sup) | `1.25 ×` sampled max — **not a bound** | closed-form `f⁽⁴⁾` + polygamma majorant, or interval enclosure | `EXACT FINITE ALGEBRA` |
| **CP-03** | poles / `F` / arch / assembly / eigensign in ℝ | exact formulas, **float** evaluation | validated interval arithmetic (`Path-A-arith`) | `EXACT FINITE ALGEBRA` |
| **CP-04** | the **topology** on `V_L` | `C²`, inherited from SL-01's proof | `H^s`, `s > 1/2` — **measured today**, `CP-SL01-HS` | `PROOF_CANDIDATE` → Lean |
| **CP-05** | Weil's criterion on compact support | cited as "classical Weil" | name the exact statement + reference used | `DECLARED` |
| **CP-06** | `A_N^□ → A_N^slice` (`A_N-square-to-slice`) | **OPEN**, hand-rolled in splines | import Krein / **Boas–Kac** factorization; pay the regularity gap | `DECLARED` + `OPEN` remainder |
| **CP-07** | Guinand–Weil explicit formula | cited, admissibility class not stated | pin the hypotheses under which the rearrangement is legal | `DECLARED` |
| **CP-08** | Yoshida threshold `L₀` | **`L₀ ≪ log 5` asserted, never numbered** | a citation with a number | `DECLARED` |
| **CP-09** | `inf{W_N(F) : F ∈ A_N^□, ‖F‖=1}` | probed by mesh refinement, **inconclusive by construction** | Paley–Wiener + Beurling–Selberg extremal machinery | `CONDITIONAL` / barrier |

Six of the nine are bookkeeping. **CP-04, CP-06 and CP-09 are where the mathematics is**,
and all three turn out to be the same shape: a classical continuum theory exists, the
estate rebuilt a weaker version of it by hand in splines, and hit the wall the hand-rolled
version has and the classical one does not.

---

## 3. The rows

### CP-01 — the archimedean tail. **PAID. 10 of 16 rows were uncertified; all 16 now clear.**

*What follows is the finding as it stood before the price was paid, then the payment.
The first half is left in place: it is why the second half was run.*

`W_∞` is truncated to `[0,T₀]` with `T₀ = 200`. Cycle 10 derived the price:

    φ(t) ≤ K/t⁸,  K = 1024·B₁²/h⁶   (t ≥ t★ = 2/h)
    |R_{T₀}| ≤ (K/π)·[ log T₀/(7T₀⁷) + 1/(49T₀⁷) + C₀/(7T₀⁷) ]        (R8)

Cycles 16/19/21/23–26/30–33 evaluate `R8` and fold it into the budget
(`E_W = Simpson + R_T0`, `eps_weyl = c★·E_W`, `lower = λ_min − eps_weyl`).

**Cycles 36, 37 and 38 do not.** Their receipts contain no `R_T0` and no `K_tail`.
They report a bare float `λ_min` with no budget at all. Those are the three
experiments whose `λ_min` collapse is cited by `A3-pivot`, `KR-B1a` and obstructions
`G4`/`G5`.

`K ∝ h⁻⁶`, and cycles 36–38 refine the mesh. `EXP-C041` evaluates, for every recorded
configuration, the **tail-only floor** `c★·R_{T₀}` — a strict lower bound on `eps_weyl`,
since the Simpson remainder is a further positive term:

| Row | `h` | `λ_min` | tail floor | ratio |
|---|---:|---:|---:|---:|
| C036 `M=3` | 0.11496 | 6.63e-07 | 3.28e-07 | **2.02** |
| C036 `M=4` | 0.10059 | 1.57e-07 | 8.89e-07 | **0.177** |
| C036 `M=12` | 0.05029 | 5.20e-10 | 1.37e-04 | 3.8e-06 |
| C037/C038 `j=1` | 0.10059 | 1.21e-09 | 1.05e-06 | 1.2e-03 |
| C037/C038 `j=2` | 0.05029 | 5.64e-12 | 1.47e-04 | 3.8e-08 |
| *C026 `G₆₄`* (paid) | 0.29706 | 2.83e-08 | 8.67e-10 | 32.6 |
| *C033 `G₆₄`* (paid) | 0.29706 | 2.12e-08 | 1.10e-09 | 19.2 |

**The reported collapse begins exactly where the truncation bound crosses the margin**:
`M=3` is above the floor at 2.02×, `M=4` is below it at 0.177×. Everything finer is
below by three to eight orders of magnitude. The two receipts that paid the tail are
comfortably above it.

**What this is not.** `R8` is a crude envelope — it uses `‖b‖₁` and a worst-case `sinc⁴`
decay — and the true tail is very likely far smaller. This is **not** a claim that those
Gram matrices are wrong, and **not** a claim that the `λ_min` collapse is an artifact.
It is narrower and it is about evidence: under the only rigorous truncation bound the
estate owns, those ten rows carry no certified information **in either direction**. They
do not support positivity and they do not support collapse.

Receipt: `experiments/exp_c041_continuum_price_tail_audit_result.json`.

#### PAID, 2026-09-05 — and the collapse survives

`EXP-C043` re-ran all sixteen configurations with the tail **computed** rather than
bounded: the archimedean integral extended from `[0, 200]` to `[0, 2643]`.

**Design — one variable.** The low band `[0, 200]` was left bit-identical to cycles
36–38: same grid at `n_t = 100 000`, same assembly path, same `c030.hatg_cos` (which
gives the origin generator half weight — `c024`'s vectorised version does not, and
using it would have silently changed the model). The high band `[200, 2643]` was
added on its own grid at `dt = 0.02`. Two Gram matrices were built from the same
evaluations, `G_low` and `G_full`.

**Controls, all three passing.**

- **Reproduction.** `G_low` reproduces every recorded `λ_min` to a worst absolute
  difference of `5.5e-17` — machine precision on a matrix with `‖G‖ ≈ 0.13`, where
  `ε‖G‖ = 2.9e-17`. Without this a delta would mean nothing, since it could be a
  re-implementation artifact.
- **Vectorisation.** The fast `φ` is **bitwise identical** to `c030.phi_arr` on all
  sixteen configurations (worst absolute difference `0.0`), asserted in the run.
- **Quadrature.** Across every diagonal and polarization-pair direction used in
  the 16 Gram assemblies, halving `dt` on the high band moves it by at most
  `4.3e-17`, still below the smallest residual-tail floor.

**Result.**

| | at `T₀ = 200` | at `T₀ = 2643` |
|---|---:|---:|
| rows above their tail floor | 6 / 16 | **16 / 16** |
| rows going non-positive | — | **0** |
| largest `λ_min` shift | — | **+0.43 %** |

`λ_min` moves by less than half a percent everywhere — `+0.427 %` at `C037`/`C038`
`j=2`, `+0.406 %` at `C036 M=10`. **The `λ_min` collapse of cycles 36–38 is not a
truncation artifact.** `A3-pivot`, the empirical half of `KR-B1a`, and obstructions
`G4`/`G5` stand — and now stand on rows above their own floor, which they did not
before.

**What CP-01 actually found, stated plainly.** The rows were genuinely uncertified:
the estate's only rigorous truncation bound exceeded the margin being reported, and
three cycles recorded no tail term at all. The resolution is that **`R8` is crude,
not that the numbers were wrong** — at the finest meshes the bound overstates the
true tail by about **500×** (`1.47e-04` against an actual `2.92e-07`). So the
correct reading of EXP-C041 is "uncertified", never "probably false", which is how
it was written, and the price was worth paying: sixteen rows moved from uncertified
to certified for the cost of one afternoon of arithmetic.

**Still unpaid:** the tail beyond `2643`, bounded by `R8(h, 2643)`. That is the
`tail_floor_at_T0_2643` column, and every row is scored against it.

Receipt: `experiments/exp_c043_retail_36_38_at_T0_2643_result.json`.

### CP-02 — the `M₄` supremum

Fenced correctly and still open. The tractable observation: `f(t) = Ψ(t)φ(t)` where
`Ψ = Re ψ(¼ + it/2) − log π` and `φ(t) = ĝ_cos(t)²` with
`ĝ_cos(t) = Σ_k b_k · 2h cos(t c_k) · sinc⁴(th/2)`. Both factors are **closed-form and
entire in the relevant strip**, so `f⁽⁴⁾` is a finite closed-form expression and
`ψ⁽ⁿ⁾(¼ + it/2)` has classical polygamma majorants. `Path-A-M4` is careful work, not
research. `QA-13b` is the named sub-obligation.

### CP-03 — the remaining four stages

`Path-A-arith`. Interval arithmetic over the closed forms. Note `F(log n)` evaluates a
piecewise cubic at a transcendental point, so it needs an enclosure of `log n`, not a
float. Tedious; not deep. `TW-01` (`‖E‖₂ ≤ ((3d−1)/2)·E_T`) already supplies the
eigensign stage.

### CP-04 — the topology is a price, and it was set by an unoptimised estimate

**This is the row that changes the programme.**

`SL-01` proves `|T(F)| ≤ C(L)‖F‖_{C²(L)}`, and that `C²` then propagates into every
density statement: `SL-02a`, `SL-02b`, `EC-DENSITY-C2` are all *"dense … in `C²`"*, and
the refutation `CX_ORIGIN_JET_C2` is a **`C²`** obstruction — a lower bound on `|s''(0)|`.

Look at where the `C²` comes from. In `C(L) = 8 sinh(L/2) + 2S(L) + (2L/π)I_Ψ`:

- `8 sinh(L/2)` bounds the poles and needs only `‖F‖_∞`;
- `2S(L)` bounds finitely many point evaluations and needs only `‖F‖_∞`;
- **only the archimedean term asks for derivatives**, and only to buy enough decay of `φ`
  that `∫|φ| log t dt` converges.

Two derivatives is a *sufficient* way to buy that decay. It is not the cheapest. Using
the estate's own Lemma-3 majorant `|Ψ(t)| ≤ log(t+2) + 6`, Cauchy–Schwarz gives, for
every `s > 1/2`:

> **CP-SL01-HS.**  `|T(F)| ≤ C_s(L)·‖F‖_{H^s}` with
> `C_s(L) = (8 sinh(L/2) + 2S(L))·κ_s + J_s/π`,
> `J_s = (∫₀^∞ (1+t²)^{-s}(log(t+2)+6)² dt)^{1/2}`,
> `κ_s = (1/2π)·(√π·Γ(s−½)/Γ(s))^{1/2}`,
> where `‖F‖_{H^s} := (∫_ℝ (1+t²)^s|φ(t)|² dt)^{1/2}`.
> **Type: `PROOF_CANDIDATE`** — elementary, written out, not mechanized; constants
> evaluated in float Simpson (`EXP-C042`), so they are `EXPERIMENTAL` until re-run under
> CP-03.

Evaluated (`experiments/exp_c042_hs_continuity_constants_result.json`):

| `s` | `J_s` | `κ_s` | `C_s(log 5)` |
|---:|---:|---:|---:|
| 0.75 | 45.40 | 0.3645 | 18.13 |
| 1.00 | 9.217 | 0.2821 | 5.782 |
| 1.50 | 7.036 | 0.2251 | 4.512 |
| 2.00 | 6.156 | 0.1995 | 3.974 |

**Do not read these as smaller constants.** They attach to a different norm; on support
`[−L,L]`, `‖F‖_{H¹} ≤ √(4πL)·‖F‖_{C²}`, which at `L = log 5` is ≈ 4.5, so `C₁(L)`
re-expressed in `C²` terms lands within a few percent of `SL-01`'s own `C(L)`. Nothing
got smaller. **The content is that `T` is continuous against a strictly weaker norm.**

And that is what matters here. Sobolev embedding puts point evaluation of `F''` inside
`H^s` only for `s > 5/2`. So on the window

    1/2 < s < 5/2

the continuity of `T` survives **and `|s''(0)|` is not a bounded functional at all.**
The origin-jet lock is a lower bound on `|s''(0)|`; in `H^s` for `s < 5/2` a sequence may
converge to `g★` with `|s_M''(0)| → ∞`. **The mechanism of `CX_ORIGIN_JET_C2` does not
transfer.**

**Stated precisely, so this is not over-read:**

1. `SL-02a-origin` is `REFUTED_AS_STATED_IN_C2` and **stays refuted as stated**. Nothing
   here revives it. `CX_ORIGIN_JET_C2` remains a valid permanent kill test *for the `C²`
   statement*, and the fixture `g★` still works.
2. This is **not** a proof of `H^s` density. It is a proof that the obstruction which
   killed the `C²` version is unstateable in `H^s`. Density must still be proved.
3. The `g`-side topology is not settled. `F = g*g` couples them nonlinearly
   (`φ = |ĝ|²`), so an `H^s` requirement on `F` is not an `H^s` requirement on `g`.
   Working that out is the first sub-obligation.

**Price:** one new density theorem in `H^s`, replacing three refuted or blocked `C²` ones.
**Failure mode:** if `H^s` density also fails, the failure is now topology-independent
and that is a much stronger negative result than the estate currently has.

### CP-05 — Weil's criterion on compact support

`BDG-02` reduces the bridge to full finite positivity *plus classical Weil*. The estate
should name which statement it imports: positivity of `T` on **compactly supported**
admissible `F` being equivalent to RH is the form actually used, and it is not the form
most often quoted. `DECLARED`, needs one citation.

### CP-06 — square → slice: the classical theorem already exists

`A_N-square-to-slice` is **OPEN**, and without it *"Gram ⇏ exact Weil on support width"*.
The question is: is every even, positive-type `F` supported in `[−L,L]` of the form `g*g`
with `supp g ⊂ [−L/2, L/2]`?

That is the **Krein / Boas–Kac factorization theorem**, and `SL-03b` has already
reconstructed its `L²` content by hand via Plancherel + Titchmarsh. Import the theorem
rather than the reconstruction, then pay the one real cost: **Boas–Kac delivers an `L²`
factor, and `G_N` requires a `C²` even spline.** The remaining gap is a regularity gap —
**the same gap as CP-04**, which is why these two rows should be worked together.

`DECLARED` (candidate — verify the hypotheses match the playpen's positive-type and
evenness conventions before citing), with an explicit `OPEN` remainder for the regularity.

### CP-07 — the explicit formula

Used as a rearrangement throughout. Pin the admissibility hypotheses under which the
contour shift and the zero-sum convergence are legal, for the specific class in use.
`DECLARED`.

### CP-08 — `L₀` is an unpriced import carrying real weight

`proof/a3_analytic_wn_skeleton.md` §3 uses "`L₀ ≪ log 5`" and then says *"Precise
numerical `L₀` depends on the reference."* But `KR-A3` — the estate's method kill, and
arguably its most important result — is stated *for `log N > L₀`*, and `A3-3` concludes
`N ≥ 5` is outside the island. **If some reference gives `L₀ > log 5 ≈ 1.609`, the `N=5`
scale claim fails.** This is a literature lookup and one comparison, and it is currently
`ASSERTED`. Cheapest correctness risk in the estate.

### CP-09 — the infimum, and why mesh refinement cannot see it

`proof/a3_analytic_wn_skeleton.md` §4 states it exactly: `λ_min(G_S) → inf{W_N(F)}` and
*"No mesh experiment distinguishes 'inf = 0⁺' from 'inf < 0' once `|λ_min|` sits under
residual floor."* Cycles 36–38 then spent three cycles establishing that empirically —
and CP-01 shows those cycles were below their own truncation floor while doing it.

The classical handle: `supp g ⊂ [−L_g, L_g]` makes `ĝ` entire of exponential type `L_g`
(Paley–Wiener), so `φ = |ĝ(½+it)|²` is entire of exponential type `log N`, non-negative
on ℝ. `W_N(F) = Σ_ρ F̂(ρ)`. So the question

> is `inf{W_N(F) : F ∈ A_N^□, ‖F‖ = 1}` zero, or strictly positive?

is an extremal problem for **non-negative band-limited functions against the zero set** —
the Beurling–Selberg circle (Selberg majorants; Montgomery; Carneiro–Chandee–Milinovich
for the explicit-formula applications). This is a developed continuum theory that the
estate has been approximating with spline meshes.

**Either answer is worth having:**

- **inf > 0 for fixed `N`.** There is a genuine spectral gap, the numerical collapse is a
  discretization artifact, and `G4`/`G5` are instrument problems rather than obstructions.
- **inf = 0.** No gap-based certificate can ever exist. `G4`/`G5` stop being open problems
  and become *consequences*, and `A3-L2`'s requirement of a majorant sharp to `10⁻⁶` is
  explained rather than merely observed.

This is the concrete content of the `A3-pivot` ("prefer analytic `W_N`"), which has stood
as a recommendation since cycle 38 without a method attached. **This is the method.**

---

## 4. What was executed today

Both ran through the SPOE (`rh_execute.py --packet RH-CONTINUUM-PRICE`), not by bare
invocation. Python 3.14.2.

| Receipt | What it establishes |
|---|---|
| `EXP-C041-CONTINUUM-PRICE-TAIL-AUDIT` | 10 of 16 unpriced Gram rows sit below their own archimedean truncation floor; the crossing is at `M=3→4`; `T₀ = 2643` would clear the worst |
| `EXP-C042-HS-CONTINUITY-CONSTANTS` | `CP-SL01-HS` constants evaluated; `T` is continuous in `H^s` for `s > 1/2`, and `|s''(0)|` is unbounded there for `s < 5/2` |
| `EXP-C043-RETAIL-36-38-AT-T0-2643` | **CP-01 discharged.** Tail computed to `T₀ = 2643`: 16/16 rows now above floor, `λ_min` shifts ≤ 0.43 %, no sign flips. The collapse is real |

Neither adds a positivity claim. Neither touches `CLAIM-RH`.

---

## 5. Order of work

**1. ~~CP-01~~** — **done** (`EXP-C043`). Cycles 36–38 support what is built on them.
**2. CP-08** — next, and cheapest of what remains; one lookup, and it protects `KR-A3`.
**3. CP-04 + CP-06 together** — the `g`-side topology, then `H^s` density, then Boas–Kac
with the regularity gap named. This is where a real theorem is available.
**4. CP-09** — the analytic `W_N` attack, with the extremal-function machinery imported
rather than rebuilt.
**5. CP-02, CP-03** — certification work; needed before any margin is called a certificate,
but they certify *whatever* the ladder says and do not change what it says.
**6. CP-05, CP-07** — citation hygiene.

Note this ordering **inverts** `RH_ADVANCE_PLAN_20260905.md` §3, which put `Path-A-M4`
(CP-02) first as "the single highest-leverage technical step". That was right under the
halt, when only certification work was authorized. It was wrong once execution resumed:
certifying a ladder whose `λ_min` may be below its own truncation floor certifies the
floor. CP-01 came first, and it has now been paid — so CP-02 is no longer blocked by it.

The inversion held for exactly one step, which is what a cheap decisive test is for.

---

## 5b. The program is executable

This document is the argument; `rh_work_program.yaml` is the same ledger in a form
a runner can check, and `rh_program.py` reports it.

    python rh_program.py            # the board
    python rh_program.py --next     # cheapest ready step, with what is outstanding
    python rh_program.py --json     # for another model or agent to consume
    python rh_program.py --check    # exit 1 on any FAILED_ACCEPTANCE

**There is no status field.** A step is `DONE` only when every acceptance predicate
holds against artifacts on disk, recomputed on every invocation. Delete a receipt
and the step reverts; leave a receipt in place that contradicts its predicate and
the step reads `FAILED_ACCEPTANCE`, which is louder than `READY` on purpose. The
runner also cannot mint authority: each step names a packet and asks the same gate
`rh_execute.py` asks, so editing the program grants nothing.

That design is not fastidiousness. This estate's inherited corpus was full of green
that stood for nothing, and a plan with a hand-maintained *done* column is that same
failure with a schedule attached.

Its first run already caught one: `omega_integrity/claim_graph_current.yaml` records
`experiment_inventory.scripts: 35` against a tree holding 38, in a file whose own
comment warns that a previous value was "inventory drift". That is `OMEGA-0`, and it
is `FAILED_ACCEPTANCE` rather than `READY` because the false statement is committed,
not merely absent.

---

## 6. Fences that survive this document

- `CLAIM-RH` is **OPEN**. Nothing here moves it.
- The `M₄` fence binds. No margin depending on a sampled majorant is a certificate.
- `SL-02a-origin` remains **`REFUTED_AS_STATED_IN_C2`**. CP-04 does not repair it; it
  proposes a different statement in a different topology, which must be proved on its own.
- `EC-DENSITY-C2` remains **not issued** as a `C²` repair. *"Do not silent-repair SL-02."*
- `KR-A3` binds. It is a structural argument and CP-01 does not touch it — only the
  *numerical* support in cycles 36–38 is in question.
- Finite negative Gram ≠ continuum RH false (`rh_counterexample_ledger.md`).
- Continuity of `T` is not positivity of `T` and is not RH.

`AuthorityEffect: None.` Pricing a passage authorizes the passage. It does not pay for it,
and it certainly does not arrive at the other side.
