# Institutional vs actor perception divergence

**Paper ID:** `ANA-006-COGOPS/007`
**AuthorityEffect:** None.
**Status:** Consolidation, 2026-12-27. The complete text of
`atlas/999_consolidation/perception_divergence.md` (base main
`dcf97bc1703a846237c51de9a7107deaf392af33`), which existed nowhere else in
`atlas/`. No verification was re-run by the consolidation; the Lean and Rust
results below carry the statuses stated in the source. The formalization's
own homes are `experiments/002_cognitive_warfare_and_asi/lean4/Divergence.lean`,
`code/rust/divergence/`, and `fm/lean/Aleph/0.2.4.3.0.PerceptionDivergence.lean`
(outside `atlas/`; named here as provenance, not as atlas locations).

---

Finite model, Lean statements and Rust residual checker. Prepared 2026-11-14.
AuthorityEffect: None. Conditional toy mathematics; no historical figure below is a
measurement made here.

**One line.** Same institution, two beliefs: engineers ~1/100, management ~1/100,000.
The model reproduces that 3-order gap from one mechanism (reclassification after
"successful" anomalies), shows every edge passes its local check while the top belief is
globally wrong (local green, global red), and proves no rule reading only the top report
can repair it: some state stays off by at least ⌈3/2⌉ = 2 orders of magnitude.

| Artefact | Path | Check |
|---|---|---|
| Lean statements, 15 theorems, no `sorry` | [`lean4/Divergence.lean`](../../lean4/Divergence.lean) | `lean lean4/Divergence.lean` |
| Rust crate, std-only, 12 tests | [`code/divergence`](../../code/divergence/src/lib.rs) | `cargo test --manifest-path code/divergence/Cargo.toml` |
| Challenger report (JSON) | [`bin/divergence.rs`](../../code/divergence/src/bin/divergence.rs) | `cargo run --manifest-path code/divergence/Cargo.toml --bin divergence` |

Both checks run in [the Rust repository verifier](../../code/rust/src/bin/verify_repository/main.rs).

## Assumptions

Every numeric table here is stipulated. Each is referenced by tag in code and proofs.

| Tag | Assumption | Why it matters |
|---|---|---|
| A0 | Source figures: Feynman's Appendix F gives ~1/100 (working engineers) to ~1/100,000 (management) for **loss of vehicle**, not O-ring failure specifically | The model uses the O-ring as the carrier of that overall gap |
| A1 | Pooled private evidence = worst case (max) over upstream actors' signals | Max is conservative; `Pool::Median`/`Min` give different gaps. Bayesian LLR pooling needs signal independence, which is not assumed |
| A2 | K = 4 severity levels: 0 none, 1 erosion, 2 blow-by, 3 cold-temperature blow-by | Coarse, ordinal |
| A3 | Belief map `E(s) = 5 − s` (log10 exponent: 0 ↦ 1/100,000, 3 ↦ 1/100); one map shared by all nodes | Calibrated to A0 endpoints; intermediate values arbitrary. Shared map isolates the channel as the only source of divergence |
| A4 | Residual = institutional exponent − pooled exponent; positive = institution believes it is safer | Log units keep everything integer |
| A5 | Institutions apply `reclass θ`: a level below θ is reported upward as 0 ("within experience base"); channels are identity unless stated | Bias is modelled as reclassification, not lying |
| A6 | After a flight observed at level `o` with no failure, `θ := max(θ, o + 1)` | Vaughan's mechanism; success treated as evidence of safety (Feynman's "Russian roulette") |
| A7 | Stylized record: STS-2 (1981) erosion = 1; STS-41B (1984) = 2; STS-51C (Jan 1985, 53°F) blow-by = 3 | Dates real, level assignments stylized |
| A8 | Kuran room thresholds `[0,0,3,3,4]` | Illustrative only; no historical threshold is known |

Not assumed: common priors, common knowledge of rules, rational expectations, any
continuous distribution. Everything is a finite table plus a fold.

## 1. Literature: formal cores

| Paper | Finite object | Assumed from nowhere | Measurable gap |
|---|---|---|---|
| Vaughan 1996, *The Challenger Launch Decision* | Sequence of anomaly → engineering analysis → "acceptable risk" → flight → expanded bounds. Not formal; formalized here as A6 | That no-failure flights are evidence; work-group and production cultures as given | Distance between design spec (no erosion) and accepted threshold θ_t |
| Kuran 1995, *Private Truths, Public Lies* (formal core in Kuran 1989, *Public Choice*) | Private preference x_i, public expression y_i ∈ {0,1}, threshold τ_i on observed public share; equilibrium = fixed point of share map | Threshold distribution; reputational utility; observability of share | Private minus public support (falsification); distance to tipping point |
| Crawford & Sobel 1982, *Econometrica* | State θ ~ U[0,1], sender bias b, quadratic loss. Equilibria are partitions; max cells N(b) = ⌈−½ + ½√(1 + 2/b)⌉ in the uniform-quadratic case | Common prior; b common knowledge; continuum state | Receiver residual variance; here: fiber spread of a coarsening channel |
| Bénabou 2013, *REStud* "Groupthink" | Agents in a joint project choose to process or deny a bad signal; anticipatory utility. Denial is a strategic complement when others' delusion hurts you ("mutually assured delusion"); multiple equilibria | Belief-based utility; memory technology; payoff structure | Collective posterior vs signal-implied posterior |
| Prendergast 1993, *AER* "Yes Men" | Worker gathers a signal, rewarded for matching the manager's signal; reports shade toward the manager's view | Evaluation by agreement; manager's signal correlated with truth | Report minus private signal (conformity bias) |
| Garicano 2000, *JPE* knowledge hierarchies | Problems drawn from a known distribution; lower layers solve common ones, pass exceptions upward at cost h; optimal knowledge sets are intervals | Problem distribution known; exceptions recognised as exceptions | Mass of problems wrongly absorbed as routine. **Normalization of deviance is exactly an exception reclassified as routine, so it never escalates** |
| Bikhchandani, Hirshleifer & Welch 1992, *JPE* | Binary state, binary signals of equal precision, sequential observed actions; cascade once revealed counts differ by 2 | Common prior; precision known; tie rule | Pooled private signals minus frozen public index (implemented: `bhw::run`) |

Common pattern: each paper has a finite (or finitely-parameterised) report map and
an aggregation rule, and its gap is information lost by the report map. That is the
object below.

## 2. The divergence object

Evidence states `S` (vectors of private signals), report map `report : S → R` (actors
through biased channels and institutions' rules), pooled belief `pooled : S → ℤ`, and an
institutional aggregation `agg : R → ℤ`.

```
residual(s) = agg(report(s)) − pooled(s)
```

**Zero-residual criterion** (`zero_residual_iff`). Some `agg` makes the residual zero
everywhere iff `report s = report t → pooled s = pooled t`. Pooled belief must be
constant on report fibers.

**Obstruction** (`collision_lower_bound`). If `report s = report t`, every `agg` satisfies
`|res s| + |res t| ≥ |pooled s − pooled t|`. So the worst-case residual is at least
⌈max fiber spread / 2⌉, and the midpoint rule attains it.

**LGGR reading.** Local: each edge's channel is order-preserving, never inflates severity,
and the receiver's θ equals the value its own record justifies. Global: the composite
report map has a collision fiber. The certificate is a pair of evidence states, the same
decoder-or-collision shape as LGGR's
[`descent.rs`](https://github.com/dbccpage/local_green_global_red_lggr/blob/main/code/rust/src/descent.rs).

## 3. Minimal model reproducing the Challenger gap

N = 3 actors (Boisjoly = 3, Thompson = 3, a third engineer = 0), K = 4, chain
`actors → Thiokol engineering → Thiokol management → MSFC SRB project → Level I/II`,
one threshold rule (A5, A6).

| After flights | θ | Level 3 reported as | Belief top | Pooled | Residual |
|---|---|---|---|---|---|
| none | 1 | 3 | 1/100 | 1/100 | 0 |
| STS-2 | 2 | 3 | 1/100 | 1/100 | 0 |
| + STS-41B | 3 | 3 | 1/100 | 1/100 | 0 |
| + STS-51C | 4 | **0** | **1/100,000** | 1/100 | **3** |

Engineering works from raw evidence (θ = 1), so its residual is 0. Every line node is
off by 3. All 6 edges are locally green. At the top, signals `(0,0,0)` and `(1,0,0)`
already collide (report 0, exponents 5 and 4). The fiber of report 0 spans exponents
2..5, so no rule reading the top report can do better than 2 orders of magnitude in
the worst case.

Normalization of deviance is the fold `θ_{t+1} = max(θ_t, o_t + 1)`. `theta_mono`:
it never decreases, so no flight record restores the stricter classification. Only an
outside reset (a new θ0, or a channel around the reclassifying node) does.

Kuran overlay, room `[0,0,3,3,4]`: public dissent stalls at 2, a falsification gap of 3
if all five privately doubt. One more actor with threshold 2 tips the room to 6/6
(`room_tips`). The minimum tipping intervention is computed by `kuran::tipping_gap`.

## 4. Formalization

**Lean** ([`Divergence.lean`](../../lean4/Divergence.lean), core only, Lean 4.35.0).

| Theorem | Statement | Kind |
|---|---|---|
| `zero_residual_iff` | ∃ agg, residual ≡ 0 ↔ pooled constant on report fibers | general |
| `collision_lower_bound` | shared report ⇒ total residual ≥ pooled gap | general |
| `theta_mono` | θ never decreases under any record | general |
| `kstep_mono`, `kstep_le` | Kuran step monotone and bounded by N | general |
| `drift`, `gap_by_prefix` | θ: 1,2,3,4; gap opens only at STS-51C | instance |
| `challenger_gap` | residual = 3 | instance |
| `no_drift_no_gap` | θ = 1 ⇒ residual 0 on all 64 states | instance |
| `gap_nonneg` | reclassification only hides severity (θ ≤ 5, all states) | instance |
| `local_green`, `global_red` | locally justified; no repairing aggregation exists | instance |
| `room_stalls`, `room_tips`, `falsification_gap` | Kuran overlay | instance |

Axioms: only `propext`, `Classical.choice`, `Quot.sound` (choice used only to build the
decoder in `zero_residual_iff`).

**Rust** ([`code/divergence`](../../code/divergence/src/lib.rs), std-only, no dependencies).
`Dag::validate` (ranges, acyclic, actors are sources), `evaluate`, `residuals`,
`local_checks`, `descent` (decoder or collision certificate by bounded enumeration,
`k^actors ≤ 2^22`), `irreducible` (⌈spread/2⌉), `normalize`, plus `kuran` and `bhw`
modules. Tests are pinned to the Lean statements by name.

**Prior formal economics (not exhaustively searched).** Isabelle/HOL has social choice
(Nipkow 2009, Arrow and Gibbard–Satterthwaite; Brandl, Brandt, Eberl & Geist 2018,
probabilistic social choice via SAT plus Isabelle). I found no Lean 4 or Rust
formalization of cheap talk, cascades, preference falsification or knowledge hierarchies.
Treat that as "assume little exists", not as a novelty claim.

**Owner repositories searched for reusable code (2026-11-14).** `theory_of_finite_quantum_mechanics`,
`omega_engine_archive`, `omega_codex`, `local_green_global_red_lggr`: **no economics crate
found** (path, Cargo name and `.rs` content search). At the time this search
recorded a local Python prototype. The Omega economics crate may live on
a local machine only. Reused: LGGR's decoder-or-collision pattern (concept, not code).

## 5. Mapping to the actors/institutions DAG

| DAG element | Model object | Residual attachment |
|---|---|---|
| Actor node | `Kind::Actor { signal }`: holds private evidence, source only | none (actors are the reference) |
| Institution node | `Kind::Institution { pool, theta, theta0, history }` | `Residual` per institution vs pooled evidence of its upstream actors |
| Edge | reporting channel `map: Level → Level` (bias, coarsening) | local check (green/red) |
| Institution record | `history` of observed levels | local check that θ is justified |
| Fiber collision | pair of upstream signal vectors | certificate on the node (global red) |

Feeding Omega: each institution emits `{node, report, pooled, institutional_exp, pooled_exp,
residual}` plus edge verdicts and an optional collision pair. The Rust binary prints exactly
that JSON. It is a candidate interface, not an integrated one.

## Open obligations

1. `cascade τ` is a fixed point of `kstep τ` in general (pigeonhole over a monotone
   sequence in `[0, N]`). Proven only for instances; the Rust loop checks it at runtime.
2. A general Lean DAG (`Fin n` nodes, acyclicity witness). Lean currently covers the
   chain; Rust covers arbitrary DAGs.
3. Calibrate A3 against the Rogers Commission record, or replace it with an ordinal-only
   statement (residual measured in levels, not exponents).
4. Crawford–Sobel partition bound and Garicano escalation cost as edge parameters.
5. Locate and reconcile the Omega economics crate if it exists outside GitHub.
