# Homology-correct Majorana / tetron residual classifier — design

Date: 2026-08-05
Status: design, approved-by-assumption (operator asleep; assumptions listed in §9)
AuthorityEffect: None

## 1. Measured problem statement

Two facts were measured, not assumed, against `main` at `61ebf44d93`.

**Fact 1 — the tetron carrier is homologically trivial at every size.**
`carriers/tetron_carrier.build_tetron_array_carrier(T)` yields

| T | `C0` | `C1` | `C2` | `rank d0` | graph `b1 = C1 - rank d0` | `dim ker d1` | `dim H^1` |
|---|------|------|------|-----------|---------------------------|--------------|-----------|
| 1 | 6    | 4    | 0    | 4         | 0                         | 4            | **0**     |
| 2 | 12   | 10   | 1    | 9         | 1                         | 9            | **0**     |
| 3 | 18   | 16   | 2    | 14        | 2                         | 14           | **0**     |
| 4 | 24   | 22   | 3    | 19        | 3                         | 19           | **0**     |

The graph cycle rank grows as $T-1$, but the builder emits **exactly one 2-cell per
independent cycle**, so $\dim\ker d_1 = \operatorname{rank} d_0$ identically and

$$\dim H^1 = \dim\ker d_1 - \operatorname{rank} d_0 = 0 \quad\text{for all } T.$$

Every closed residual is therefore `Exact`. The complex is a disk, not an array with
loops. `d_1 \circ d_0 = 0` does hold, so the carrier is *valid* — it is just *trivial*.

**Fact 2 — the Y-junction benchmark never classifies anything.**
`demos/microsoft_majorana_braiding_benchmark.py` measures graph $b_1 = 1$ with
`closed_loop=True` (from the arm-tip triangle), not $0$. But it builds **no `D1` at
all** and never calls `terminalize()`; it only reports `d0.solve(b) is None` →
SAT/UNSAT. Its printed line `Parity Agreement: N/N (100% Exact!)` compares a global
parity sum against solvability and is not a homology statement.

> **Correction (review, 2026-08-05).** An earlier version of this paragraph said
> "with no `C^2` there is no `OpenObstruction`, no `ClosedResidual`, and no
> cohomology class". The last clause is **false**. When `C^2 = 0` the map `d_1` is
> the zero map, so *everything* is closed and
> \[ H^1 = \ker d_1 / \operatorname{im} d_0 = C^1 / \operatorname{im} d_0, \]
> which is nontrivial exactly when the graph has `b_1 >= 1`. The Y-junction has
> `b_1 = 1`, so it **does** carry a nontrivial class. What it lacks is *classifier
> wiring* — no `D1` is built and `terminalize()` is never called — not mathematics.
> `OpenObstruction` is genuinely unreachable there (it needs `d_1 r != 0`, and
> `d_1 = 0`), but `ClosedResidual` and `TypedHarmonic` are not.
> Pinned by `test_zero_face_complex_still_has_cohomology`.

So the brief's substance is right even though the stated cause ($b_1 = 0$ on the
Y-junction) is off by one: **no residual anywhere in this package can currently be
typed by a cohomology class.**

## 2. The physical model (what the complex means)

A GF(2) cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ where

- **$C^0$ = Majorana zero modes (MZMs).** A 0-cochain $\alpha$ is a per-MZM sign/reference-frame bit.
- **$C^1$ = parity-measurement channels.** A channel joining MZMs $a,b$ measures $i\gamma_a\gamma_b$. A 1-cochain $r$ is the per-channel **parity residual**: measured minus predicted, mod 2.
- **$C^2$ = fixed-parity cells.** One cell per superconducting island. Charging energy pins the island's total fermion parity, so the product of the parities around the island's MZM loop is a fixed scalar: for a 4-MZM island, $(i\gamma_W\gamma_N)(i\gamma_N\gamma_E)(i\gamma_E\gamma_S)(i\gamma_S\gamma_W)$ has every $\gamma$ twice.

$d_0$ is the coboundary $(d_0\alpha)_{(a,b)} = \alpha_a + \alpha_b$; $d_1$ sums a residual
around each island loop. $d_1 \circ d_0 = 0$ because every face boundary is a cycle.

The four terminals then carry physics, not just algebra:

| Terminal | Algebra | Physical reading |
|---|---|---|
| `Exact` | $r \in \operatorname{im} d_0$ | pure gauge: an MZM reference-frame relabelling. No defect. |
| `OpenObstruction` | $d_1 r \neq 0$ | a declared island parity relation is **violated**, and $d_1 r$ names the islands. **Cause undetermined** (see the interpretation fence). |
| `ClosedResidual` | $d_1 r = 0$, $r \notin \operatorname{im} d_0$ | consistent with **every** island constraint yet not gauge ⇒ a **logical** parity error. Undetectable by any local check. |
| `TypedHarmonic` | as above **plus** exact $\ell^1$ data | the same, with the class *identified* in a fixed $H^1$ basis and its minimum-weight representative certified. |

## 3. Carrier construction — provable $b_1$

A tetron **is a 2-cell**: one island, four MZMs on its boundary, total parity fixed. An
$R\times C$ tetron array therefore tiles a surface, and $H^1$ is the surface's.

Take the square lattice on a surface $S$, $R \times C$ cells: 0-cells = MZMs, 1-cells =
channels, 2-cells = tetron islands. Neighbouring islands share the corner MZM that
their coupler acts through (see §9, assumption A2). Then, with $c = 1$ connected
component:

$$\dim H^1 = E - \operatorname{rank} d_0 - \operatorname{rank} d_1 = E - (V - 1) - \operatorname{rank} d_1 .$$

| topology | $V$ | $E$ | $F$ | $\chi$ | $\operatorname{rank} d_1$ | $\dim H^1$ |
|---|---|---|---|---|---|---|
| disk (open, open) | $(R{+}1)(C{+}1)$ | $R(C{+}1) + C(R{+}1)$ | $RC$ | $1$ | $F$ | $1-\chi = 0$ |
| cylinder (periodic in columns) | $(R{+}1)C$ | $RC + (R{+}1)C$ | $RC$ | $0$ | $F$ | $1-\chi = 1$ |
| torus (periodic both) | $RC$ | $2RC$ | $RC$ | $0$ | $F-1$ | $2-\chi = 2$ |

The torus loses one rank because the sum of all faces is zero over GF(2) on a closed
orientable surface. This gives a **control ($b_1=0$), the brief's ask ($b_1=1$), and a
class-typing case ($b_1=2$)** from one parametric builder. Every value is *computed* by
the builder and *asserted* by tests; the table is the prediction, not the evidence.

Hardware names: `cylinder` with $R=1$ is the tetron **ring / H-junction ladder**;
`disk` with $R=1$ is the open **linear tetron chain**; `torus` is the periodic array.

## 4. $\ell^1$ harmonic projection over GF(2)

For $[r] \in H^1$ define

$$\Phi_1([r]) \;=\; \min_{\alpha \in C^0} \bigl\| r + d_0\alpha \bigr\|_1
\;=\; \min_{\alpha} \operatorname{wt}\bigl(r \oplus d_0\alpha\bigr),$$

the minimum-Hamming-weight representative of the coset $r + \operatorname{im} d_0$ — the
**$\ell^1$ harmonic representative**. Its weight is the number of channels that must be
wrong to realize this logical error, so $\min$ over nonzero classes is the **code
distance** of the array.

Computed exactly by Gray-code enumeration over a basis of $\operatorname{im} d_0$ with
Python ints as bitmasks: one XOR and one `bit_count()` per step, $2^{\operatorname{rank} d_0}$
steps. A `budget` caps the search; when the budget is exhausted the result is an upper
bound and is reported as such (`phi1_exact: false`).

**Non-claim.** Over GF(2) with $\{0,1\}$ entries, $\|v\|_p^p = \operatorname{wt}(v)$ for
every $p$, so $\ell^1$ and $\ell^2$ minimisation coincide *identically*, at every $b_1$.
No $\ell^1$-vs-$\ell^2$ separation is claimed here, and none is possible in this carrier.
What $b_1 \ge 2$ buys is **typing**: three distinct nonzero classes instead of one, so
the class label carries information and per-class minimal weights can differ.

## 5. Terminal refinement — `TypedHarmonic` is earned

`TypedHarmonic` is not a rename of `ClosedResidual`; it strictly dominates it.

```
d1·d0 ≠ 0 or bad shape ──────────────────────────► RepresentationInvalid
r ∈ im d0 ───────────────────────────────────────► Exact
d1 r ≠ 0 ────────────────────────────────────────► OpenObstruction
d1 r = 0, r ∉ im d0, Φ₁ search hit budget ───────► ClosedResidual      (honest fallback)
d1 r = 0, r ∉ im d0, Φ₁ certified exact ─────────► TypedHarmonic       (class + witness)
```

`ClosedResidual` therefore survives as the *degraded* terminal: we know the class is
nontrivial but cannot certify its minimal weight. This keeps the pipeline
residual-honest instead of asserting exactness it did not compute.

## 6. Components

New, all under `omega_engine/omega_engine_majorana/`:

| Unit | Purpose | Depends on |
|---|---|---|
| `carriers/surface_carrier.py` | `build_tetron_array(rows, cols, topology, residual)` → `MajoranaParityCarrier` + measured `CarrierReport` (V/E/F, χ, ranks, `dim H^1`, code distance) | `core.gf2_matrix`, `carriers.parity_carrier` |
| `engines/harmonic.py` | `l1_harmonic_projection`, `h1_basis`, `class_coordinates`, `code_distance` | `core.gf2_matrix` |
| `engines/classifier.py` | `classify(carrier, budget)` → certificate dict, 5 terminals | `engines.terminalizer` (**reused, not reimplemented**), `engines.harmonic` |
| `certificates/ledger.py` | `+ classified_ledger_row`, replay-verifiable | existing `stable_hash` |
| `demos/tetron_homology_benchmark.py` | end-to-end census + timing vs the dense Hilbert baseline on the same instances | all of the above, numpy |

Reuse is mandatory: `terminalize()` already decides `Exact` / `OpenObstruction` /
`ClosedResidual` correctly. `classify()` calls it and refines; it does not re-derive it.

## 7. Timing comparison

Same instance, two methods:

- **Cohomological**: build carrier once, then per-residual `classify()`. Cost is
  polynomial in $E$ (plus the capped $\Phi_1$ search).
- **Dense Hilbert baseline**: the existing numpy path — form a $2^{N} \times 2^{N}$
  Hermitian matrix for $N$ = number of fermionic sites = $V/2$ MZM pairs, `eigvalsh`.

Reported side by side per instance with the honest caveat that these compute *different
things* (a parity-class label vs a spectrum); the comparison bounds the cost of the
question the classifier actually answers, and $b_1$, $V$, $E$, $F$ are printed with it.

## 8. Testing

Landau style — state the invariant, then kill the test with a real mutation.

1. `d_1 \circ d_0 = 0` for every topology and several $(R,C)$.
2. $\dim H^1$ equals the §3 table for every topology and several $(R,C)$ — this is the test the old carrier fails.
3. Disk carrier: **every** closed residual is `Exact` (the old behaviour is *correct* here, and this pins it).
4. Torus carrier: a hand-built non-contractible loop residual classifies `TypedHarmonic`, and a contractible loop classifies `Exact`.
5. $\Phi_1$ exactness: brute-force over the whole coset for a small instance agrees with the Gray-code result; budget exhaustion downgrades to `ClosedResidual` and never lies.
6. $\Phi_1$ is a class invariant: $\Phi_1(r) = \Phi_1(r \oplus d_0\alpha)$ for random $\alpha$.
7. Class coordinates are a homomorphism: $[r_1 \oplus r_2] = [r_1] + [r_2]$.
8. Every certificate carries `authority_effect == "None"`.
9. Ledger replay: `verify_ledger` round-trips the new rows.
10. All 40 existing tests still pass.

## 9. Assumptions (operator asleep — flagging, not hiding)

- **A1 — Python home, Rust parity face.** Built in `omega_engine/omega_engine_majorana/` because the brief names it first and every surrounding artifact (ledger, claim ledger, docs, dense-Hilbert baseline) already lives there. The standing *Rust-first* ruling is honoured by adding **no third copy of an existing target** — the GF(2) terminalizer is reused, not reimplemented — and by carrying the same three units in `crates/omega_majorana` (`tetron.rs`, `harmonic.rs`, `classify.rs`), pinned to the Python numbers by golden fixtures. See claim ledger §F. The benchmark harness and the dense baseline remain Python-only.
- **A2 — corner-shared MZMs.** Adjacent islands share the boundary MZM their coupler acts through. This is an idealization of a coupled tetron array (Karzig-style coherent links), stated as such; it is what makes the array a clean cell complex. A private-MZM variant with explicit coupler plaquettes is a strictly larger complex with the same $H^1$ and is out of scope for this pass.
- **A3 — $b_1 \le 2$.** The brief asks $b_1 \ge 1$. Genus-2 ($b_1 = 4$) is not built here; `ooutwire_docs/universe_anomalonica/code/genus_2_surface_hodge_benchmark.py` already covers that ground in the real-valued Hodge setting.
- **A4 — no physical claim.** Nothing here asserts physical Majorana modes, hardware, or a quantum speedup. `AuthorityEffect = None` on every emitted certificate.

### Interpretation fence (added under review, 2026-08-05)

`OpenObstruction` is an **algebraic** verdict: `d_1 r != 0` says a *declared*
island parity relation does not hold for the supplied 1-cochain. It does **not**
identify a physical cause, and the earlier wording ("a localized
quasiparticle-poisoning event") asserted one. Removed.

The same syndrome is produced by, at least: measurement error, a schedule
disturbance, calibration drift, or a wrong carrier model. The algebra cannot
separate these, and nothing here attempts to.

There is also **no joint-measurement model**. Adjacent edge bilinears
`i*gamma_a*gamma_b` and `i*gamma_b*gamma_c` share an MZM and therefore
*anticommute*; their outcomes cannot be treated as one simultaneous classical
1-cochain without a measurement schedule and back-action semantics, neither of
which is supplied. The builder additionally makes neighbouring faces share whole
edges and both endpoint MZMs, not a single coupler MZM.

Read `d_1 r != 0` as: **a declared relation is violated; cause undetermined.**
