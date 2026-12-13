# Paper 010 inventory notes (slice A)

AuthorityEffect: None. Zero hype. No GitHub calls made for this slice.

## Sources and provenance (recomputed vs supplied)

- Manuscript text read locally: `~/workspace/po_muse004/survey/po_manuscript.md`
  (010 manuscript v6.9.26, fetched 2026-12-11; older ref — **supplied/historical**
  as a source for current `main`). 3,774 lines. All statement summaries in
  `ledger_010.tsv` are paraphrases of this text; the manuscript's own proofs were
  **not** re-proved in this slice.
- `~/workspace/discovery_po/src/atlas/papers/003_projection_obstruction/010_projection_obstruction/README.md`
  (fetched 2026-12-13 at base main `cf80c893`, byte-exact per task) — used for
  version/scope fences and supplied Lean/Python evidence claims. Those evidence
  claims were **not rerun** here.
- `PO_MUSE004/` reports/ledger at `cf80c893` and
  `~/workspace/po_muse004/survey/po_inventory.md` — prior survey; used only for
  MUSE-004 verification status and cross-checking structure. MUSE-004's
  kernel/exact results were not rerun in this slice either; they are recorded
  as reported there.
- Greps recomputed locally in this slice: numbered-statement headings,
  `report`/`demand` occurrences. Everything else is manuscript-claim or supplied.

## Counts

Ledger: **47 rows** = 45 numbered/lettered statements + 2 unnumbered
§6.6.1 statements (theorem + corollary, section-numbered in the ledger and
flagged unnumbered; excluding them would undercount the paper's theorem-level
claims).

By type (proposed relationship is a separate column; type is not evidence):

| type | count |
|---|---|
| finite-core | 19 |
| analytic-Term-priced | 27 |
| external | 1 (Thm 5.7) |
| open | 0 numbered statements (open items are unnumbered, see fences) |

By verification_status (separate field, deliberately not merged with type or
proposed relationship):

| verification_status | count |
|---|---|
| manuscript-claim | 45 |
| supplied | 1 (Thm 5.7, literature import) |
| kernel-checked-in-MUSE004 | 1 (Thm 7.9, **partial only**, see below) |
| exact-control | 0 as primary status; exact controls exist inside the Thm 7.9 row |
| unchecked | 0 (every row was read at statement level; "read" ≠ "proved") |

Thm 7.9 partiality, exactly: MUSE-004 Campaign B kernel-checked the abstract
scaling equivalence `h > 0 ⟺ ∃ finite K` (`CampaignB.pos_h_iff_finite_K`,
Init-only Lean, reported exit 0) and ran exact rational controls for the
direct-sum example (`K = 1`, `dim H¹ = N`, N = 1..4) and the non-uniform
`d₁,ₙ = x/n` example (best `K = n`). The full injectivity equivalence
`[ω] ↦ (d₁ω, ℓω)` injective on `C¹/B` ⟺ `ℓ` injective on `H¹` was **not**
kernel-checked in MUSE-004; it remains manuscript-claim. Do not cite the row
as "Thm 7.9 kernel-checked" without the partiality note.

Manuscript/README Lean claims (supplied, not rerun, not MUSE-004): Thm 4.2
item 4 and singleton cores of items 2–3 (`ReplicaHierarchy`,
`PO000.WeightedHierarchy`); Props 7.4.3–7.4.5, Cors 7.4.6–7.4.7,
Prop 7.4.7-B, §7.4.10 (`PO000.ObserverVisibility`); §5.6 Lipschitz transfer
(`ProjectionTransfer`, unnumbered); §6.6.1 sign-product bookkeeping
(`SignedCutCycle`, graph/cycle/coefficient parts explicitly written proof
only); supplemental `ProjectionBounds` 20-theorem census and E.1/E.6 scoped
build (outside the numbered inventory; E.6/E.7 now live in sibling
finite_quantum_mechanics §13.8 per README). README fences: historical Lean
files retain separate statuses, `--lean-source-scan` is lexical only, Python
is finite-instance evidence not proof of universally quantified theorems,
floating-point fixtures (e.g. Thm 5.10.A 8-site comparison) are not certified
enclosures.

## Structure

- §2 Structural framework, no numbered theorem: trace-one Hermitian affine
  space `A₁`, product manifold `M`, product retraction
  `Π(ρ) = ⊗_v Tr_{V∖{v}}(ρ)`, tangent/normal projectors `P_e`, `Q_e = I − P_e`,
  projected family `S_t = Π ∘ T_t|_M` (need not be a semigroup).
- §3 Affine-chart criterion: Thm 3.1, Lemma 3.A, Prop 3.B, Lemma 3.2,
  Lemma 3.3, Prop 3.C. Former Lemmas 3.4–3.14 are **omitted** from this
  edition (archived revision `90e6231546`); they are not in the ledger because
  they are not statements of this manuscript — README's v6.9.3–v6.9.5 notes
  about Lemmas 3.4/3.5 are historical/supplied.
- §4 Conditional ℓ¹ diagnostic: axioms RE1–RE5, Thm 4.2, Thm 4.3.A.
  Withdrawn five-way RE1–RE5 independence claim stays withdrawn (only
  RE3-drop/RE5-drop countermodels survive, per README fence).
- §5 Short-time defect production (largest block, 23 rows): Lemmas 5.2–5.4,
  Thm 5.1 + Cor 5.1.A, Thm 5.5, Prop 5.6, Thm 5.7 + Cor 5.8 (infinite volume),
  Thms 5.10.A/5.10.B, Thm 5.9, Prop 5.10, Thm 5.11, Prop 5.12, Prop 5.13,
  Thm 5.14, Thm 5.15, Thm 5.16 + Cor 5.17, Thm 5.18, Props 5.19–5.20.
  Numbering is not monotone in section order (5.10.A/B in §5.10.2/3 before
  5.9 in §5.11; 5.1 proved after Lemmas 5.2/5.3).
- §6 Worked examples: mostly unnumbered computations (two-qubit, TFIM,
  onset, certified entropy window §6.4, cubic bounds §6.5, Ising cut §6.6);
  only §6.6.1 carries theorem/corollary statements, both unnumbered.
- §7 Observer visibility: §7.4 Props 7.4.3–7.4.5, Cors 7.4.6–7.4.7,
  Prop 7.4.7-B (Defs 7.4.1–7.4.2 are definitions, not ledger rows);
  Thm 7.5, Prop 7.6, Thms 7.7–7.10, Cor 7.11, Thm 7.12.
- Appendices A (sibling directory), B (constant ledger for Thm 5.1),
  C (extension map), supplemental NUM1 formalization note: no numbered
  theorem/lemma/proposition/corollary. Unnumbered claim-bearing sections not
  in the ledger but relevant to placement: §3.4 residual taxonomy (explicitly
  "not one theorem"), §5.4.1 Lindbladian extension, §5.5 density corollaries
  (unnumbered), §5.6 Lipschitz transfer, §5.7 seven boundary regimes,
  §5.9 larger-support bound, §5.10.1 Duhamel enclosures, §5.11.1 feasible
  tangent cones/cluster refinement, §5.18 NUM1 residual uncertainty,
  §§7.8.1–7.8.3 timing/finite-shot/noisy-Clifford, §7.4.10 quotient witness
  `Φ([ω]) = 2`.

## Definitions as actually in the manuscript

- **Report**: not an Aleph-style primitive. Uses found by grep: (i) linear
  report `ℓ : C¹ → Y` with `ℓB = 0`, "a report on repair classes" (§7.7),
  circulation report `ℓω = n⁻¹Σω_j` (§7.8); (ii) linear report `Q` on the
  cyclic space `C_m` and rank count `dim ker Q − dim(ker Q ∩ N)` (§5.16–5.17
  discussion); (iii) equal-report densities (§7.6, Thm 7.8 proof); (iv) an
  observer "reports Local Green" (§7.4). No `Report X R` type, no report
  refinement order.
- **Demand**: absent. Grep `\bdemand\b`: 0 hits. There is no
  demand/factorization-through-report formalism in 010; any demand mapping is
  a bridge to build, not a relationship found. (Consistent with MUSE-004
  ledger PO4-02.)
- **Factorization**: factorized/product states and the product retraction
  (above), plus readout factorization in Thm 7.8 (`Tr(Eρ)` factors through
  reports `q` iff `E ∈ span{I, A₁..A_m}`) and Prop 7.6 descent to weights.
  The two senses (state factorization vs function factorization through a
  report) must not be conflated; only Thm 7.8/Prop 7.6 are the latter.
- **Quotient observability**: §7.2 three levels — induced 1-cochain
  `ω_e = q_e(n_e)`; quotient seminorm `Φ([ω]) = inf_α ‖ω − d₀α‖₁` once
  `d₀` and a norm are declared; coboundary/exactness only with exhibited
  `α`, `ω = d₀α`. Finite-dimensional: `Φ = 0 ⟺ ω ∈ im d₀` (closed image);
  infinite-dimensional nonclosed image is the stated countermodel to reading
  distance zero as exactness. §7.7 Thm 7.9 adds curvature report `d₁ω` and
  retained-cohomology report `ℓω` (statement in ledger). §7.8 cycle adapter:
  `C⁰ = C¹ = Rⁿ`, `C² = 0`, `(d₀α)_j = α_{j+1} − α_j`, intensive ℓ¹ norm,
  `B = im d₀ = ker ℓ`, `H¹ ≅ R`, `Φ(ω) = |ℓω|`, conditioning `K = 1` for all
  `n ≥ 5`; observables `K_j = Z_{j−1}X_jZ_{j+1}`, `ω(ρ) = A_n(ρ − Πρ)`.
  Direct-sum example (§7.7): `K = 1` for every `N`, `dim H¹ = N`, explicitly
  fenced as not supplying a geometric projection-to-cochain adapter.
- **Defect objects kept distinct by the manuscript**: normal rate
  `ν_e = ‖Q_e ρ̇_e(0)‖₁`, finite-time defect
  `D_e(t) = ‖ρ_e(t) − ρ_a(t)⊗ρ_b(t)‖₁`, edge tally `C(t) = Σ_e D_e(t)`,
  raw section tally `I(s) = Σ_e ‖Δ(s)_e‖`, quotient `Φ([ω])`. Directions
  checked: `I(s) > 0` does not imply `Φ > 0` (Prop 7.4.5: `I = 6`,
  `Φ([Δ(s)]) = 0`); `Φ = 0` does not imply `I = 0`; pair defects zero does
  not imply global product (Cor 7.11/Thm 7.12, Prop 5.12); All-Green does not
  imply `I = 0` without joint-kernel triviality or coupling (Props
  7.4.5/7.4.7-B); ambient nonconstancy does not imply chart nonconstancy
  (Prop 3.C); non-invariance does not imply projected motion (Prop 3.B).

## Fences / open / supplied

- Open (unnumbered, so no `open` ledger rows): S1 curved-embedding transfer
  (nonzero second fundamental form; retraction moving chart coordinate;
  nonlinear fiber displacement; non-graph submanifold) per README
  v6.9.2–v6.9.4 notes — supplied/historical wording, not a numbered statement
  in the manuscript text read here. Validated continuous-time ODE/quadrature
  enclosures for TDVP on general graphs (§5.10.2 text). Generic sharpness for
  all qubit Hamiltonians explicitly not claimed (§5.17/README).
- No nonattainment theorem in 010: finite-dimensional `Φ` inf is a min,
  `d_M` is a min over compact `M`; nonattainment would be imported.
- Authority fence (manuscript + README): no authorization/jurisdiction
  assigned; positive residual tally is evaluation, never authorization;
  higher-cell data (`C²`, `d₁` beyond §7.7 use) belongs to PO-004/PO-005 and
  is refused here; Lieb–Robinson not used in the mechanized route (only as a
  possible supplied `b_{O,e}` in Thm 5.10.A).
- Proposed relationships in the ledger are **proposals only**: no row is
  established exact/specialization/generalization relative to an Aleph or
  Discovery owner in the sources read. Strongest candidates are conditional
  bridges (Thm 7.9 quotient observability; Thm 7.8 factorization-through-
  reports; §7.4 joint-kernel/report-fiber witnesses), each needing the
  analytic/carrier Terms priced in the row notes before any placement claim.

## Finite-core residue suitable for core-only Lean

Suitable as stated (finite, exact, no analytic Term beyond declared finite
data; still needs owner check before building — several already have supplied
manuscript Lean names, so check for duplication first):

- Thm 4.2 (all four implications over finite `E`; supplied Lean cores exist).
- Props 7.4.3, 7.4.4, Cor 7.4.7, Prop 7.4.7-B (kernel/tally logic;
  supplied Lean exists), Prop 7.4.5 + Cor 7.4.6 (explicit witness + scaling;
  supplied Lean exists), §7.4.10 quotient witness `Φ = 2` (unnumbered).
- Thm 5.16 cyclic-span onset certificate (exact linear algebra; strongest
  unmechanized candidate in this inventory) and Cor 5.17 / Prop 5.20 as
  applications once readout polynomial data are supplied as finite data.
- Prop 5.13 support decomposition `P = Σ_{|S|=1} T_S`, `Q = Σ_{|S|≥2} T_S`
  (finite idempotent algebra, given `E_j` as data).
- Thm 7.9 finite-dimensional linear-algebra core (injectivity ⟺ finite `K`)
  with norm/bounded-inverse priced as Terms; MUSE-004 already kernel-checked
  the abstract scaling form — do not duplicate that part.
- Prop 3.B (pure map logic); Lemma 3.A contrapositive once derivative values
  are supplied as data.

Finite-core residue inside analytic rows (extractable, but the full statement
stays analytic-Term-priced): support counting in Lemmas 5.2/5.4 and Prop 5.6
locality; orthogonality/Pythagoras in Thms 5.10.B/5.11; explicit witnesses in
Props 3.C, 5.10, 5.12, 5.19; sign-product/cycle combinatorics and exact gaps
`1/8`, `−1/32` in §6.6.1 (sign bookkeeping supplied as Lean, coefficient
analytic); endpoint/minimax arithmetic in Thm 7.5; coefficient-vanishing in
Prop 7.6; telescoping constant `4 = k+1` arithmetic in Thm 7.10; root
equation `r_d^{d+1} + r_d − 1 = 0` and box-minimax inequality in Thm 7.12
(real-root existence/monotonicity are analytic Terms); finite-dimensional
specialization of Thm 4.3.A (partial-trace functoriality as supplied maps).

Not finite-core as stated: §3 Banach/C² chart theory, Thms 5.1/5.5/5.7/5.8/
5.10.A/5.14/5.15 dynamics and limits, Thm 5.18 measure-generic stratification,
Thms 7.5/7.7 phase-torus intervals, Cor 7.11/Thm 7.12 dynamics and minimax
over continuum carriers. These need named analytic Terms (dynamics,
trace/operator norm, Taylor remainder, completion, measure) in any Discovery
placement; exact-rational controls can only check finite instances.
