# ANA000000001 — Repair Note (2026-12-27)

**Scope.** Forensic audit and repair of the three files in this folder at
pin `794d711b9b3662713535e49ffc658b98d03447b2`, applied on main
`0973038aee5959cc2970e456910c20122c3eb703`. All three pinned blobs were
re-verified byte-identical at current main before editing:

| File | Pinned blob | At main 0973038a |
|---|---|---|
| PROBLEM | `9858213a71c5861104d302475f1f105387ab1f26` | identical |
| SOLUTION | `c915a883c7a6da8793bbcb370b44c1140aef3a14` | identical |
| RUST-PORT | `516495e8defb50188bcec2a355cdca797811886f` | identical |

**Disposition of files.**

- `ANA000000001-SOLUTION-…md` — corrected in place. Original passages are
  preserved; every correction is marked **[Corrected 2026-12-27]** and a
  summary banner was added as §0. The front-matter status changed from
  `Solved` to `Corrected (2026-12-27)`.
- `ANA000000001-RUST-PORT-…md` — corrected in place: the two divergent
  checks are named **non-conforming** with the repaired specification
  (§4.1 notes, §11 parity rows), and the shared BD coefficients are
  flagged as the refuted stencil.
- `ANA000000001-PROBLEM-…md` — **unchanged, byte-identical.** It carries
  the aspirational framing ("Output: A structural proof of reality") but
  none of the wrong formulas or constructions; per the commission it is
  corrected only where it carries the same wrong formulas, and it carries
  none. The downgrade of the "structural proof of reality" claim is
  recorded in SOLUTION §0/§10.2.
- `ANA000000001-LEAN-CausalSheafRepair.lean` — **new.** The audit's Lean,
  assembled in source order (§1–§5), compiled with Lean v4.35.0 core only.
- `ANA000000001-PYTHON-MomentCheck.py` — **new.** The audit's exact
  estimator check, run at delivery (output below).
- This note — **new.**

## Claim-by-claim verdicts

Evidence classes: **kernel-checked** = Lean 4.35.0 elaboration + axiom
audit on the exact statement; **recomputed** = exact (rational/integer)
recomputation run at delivery; **finite-exhaustive** = decidable check
over an explicitly finite configuration; **supplied** = taken from the
source documents, not recomputed.

| # | Claim (source) | Verdict | Evidence |
|---|---|---|---|
| 1.1 | Objects of Caus(C) are events (§2.2) while F is defined on intervals and F(I) is called a stalk (§2.4) | **Confirmed type error.** Intervals live in the twisted arrow category; F(I) is a section value, not a stalk | Source inspection; Lean §1 |
| 1.2 | Interval covers (§2.3) form a Grothendieck topology on intervals | **Refuted.** Int(C) lacks pullbacks: I(a₁,b₁) ∩ I(a₂,b₂) = {m₁, m₂} is not an interval in the 6-event flat 1+1D configuration | Kernel-checked: `mink6_inter_not_interval` [propext, Quot.sound] |
| 1.3 | Pointwise (element-union) covers are harmless | **Refuted.** They admit singleton covers, forcing F(I) ≅ ∏_{z∈I} F(I(z,z)); causal structure inside I is erased (4-chain vs 4-diamond get isomorphic sections) | Kernel-checked: `singleton_disjoint`, `pointwise_sheaf_erases_causal_order` (a `def`: it constructs an `Iso`, a Type, so it cannot be a `theorem`) |
| 1.4 | Fix: Conv(C) site + link-preserving causal covers | **Adopted.** Convexity closed under ∩ (`inter_convex`); intervals convex (`interval_convex`); singleton covers rejected on a link (`singleton_cover_rejected_on_chain2` [propext]) | Kernel-checked |
| 2.1 | Sheaf condition on F(I) = (V, d, κ, L) discriminates (§6.2, §7.2) | **Refuted as a test.** One computed tuple per interval = subsingleton presheaf; separation+gluing hold vacuously on any poset — the mechanism behind "Sheaf consistent: Yes (vacuously)" for noise | Kernel-checked: `subsingleton_presheaf_vacuously_sheaf` [no axioms] |
| 2.2 | (V, d, κ, L) can live in one presheaf into GrVect | **Refuted.** Incompatible laws: V is an extensive valuation (`card_valuation`); L is tropical/lax (`chain_reverse_triangle`); S_BD is extensive + boundary defect (`boundaryGluingDefect`); d, κ must be intensive Čech fields (`cech_d1_d0_zero`) | Kernel-checked |
| 2.3 | Rust descent = `\|d(U) − d(V)\| < 2.0` (RUST-PORT §4.1) | **Non-conforming.** Drops gluing for a pairwise threshold on a non-monotone estimator; named as such in the port | Source inspection (RUST-PORT §4.1, verbatim) |
| 3.1 | 2D BD coefficients c = (2, −2, 1) (§3.2) | **Refuted.** Layer sum −2+1 = −1 ≠ 0; full sum 1 ≠ 0; N₃ layer missing. True stencil (−2, 4, −2) annihilates α = 1, 2 moments | Recomputed (exact) + kernel-checked: `bd2_doc_layers_fail`, `bd2_doc_all_fail`, `bd2_true_m0`, `bd2_true_m1` |
| 3.2 | 4D BD coefficients c = (4/3, −8, 16, −64/3, 32/3) (§3.2) | **Refuted.** Layer moments (α = ½, 1, 3/2) = (−14/3, −8/3, −2/3), all fail. True stencil (−1, 9, −16, 8) annihilates all three | Recomputed (exact `Fraction`) + kernel-checked: `bd4_doc_fails_half/one/3half`, `bd4_true_mhalf/m1/m3half` |
| 3.3 | MM fraction f_d = Γ(d+1)Γ(d/2) / (4Γ(3d/2)), table (0.5, 0.25, 0.1143, 0.05) (§3.1) | **Refuted.** Denominator factor is 2, not 4; true values (1, 1/2, 8/35, 1/10) | Recomputed + kernel-checked: `mm_1d_chain_is_one` [propext, Quot.sound] |
| 3.4 | d ≈ 1.53 at n = 40 is a finite-size/boundary effect (§9.1) | **Refuted as primary explanation.** Prefactor c₂ = 2 alone predicts d̂ = log 40 / log(2√40) ≈ 1.454 — suppression ≈ 0.55 ≥ the observed 0.47; residual effects must push upward. (Nuance: §9.1 did list the missing prefactor as cause 3; the audit's point is that it dominates and overshoots, which the original ordering obscures.) | Recomputed |
| 3.5 | Raw variance of S_BD measures curvature coherence (§3.2, §6.2 Step 4, §7.3) | **Withdrawn.** Extensive observable; variance conflates volume spread with curvature. Replacement: ‖δ⁰R̂‖ for R̂ = S_BD/\|U\|. All §7 curvature numbers were computed with the refuted stencil and are invalid; recomputation is owed and not claimed here | Argument + 3.1/3.2 |
| 4.1 | Kan sandwich width discriminates (§5.3, §6.2 Step 5, §7.2) | **Refuted as used.** On im(K) the width is identically 0 for any order-reflecting K and monotone F — hence 0.0 in both §7.2 rows; for non-monotone F the sandwich inverts | Kernel-checked: `kan_sandwich_collapses_on_image` [no axioms], `kan_sandwich_inverts_when_nonmonotone` |
| 4.2 | Corrected Kan use (off-image, monotone observables) | **Adopted.** Lan ≤ G ≤ Ran at unobserved b for monotone G extending F | Kernel-checked: `kan_sandwich_valid_for_monotone_extension` |
| 4.3 | Rust Kan = local deviation from global mean on 15-event subsample (RUST-PORT §4.1) | **Non-conforming.** No Kan universal property; named as such in the port | Source inspection (RUST-PORT §4.1, verbatim) |
| 5.1 | \|C\| = Lan_K(F) (§5.1) | **Type error.** Lan_K(F) : Lor_d → GrVect, not a manifold; variance clash | Source inspection |
| 5.2 | Deterministic adjunction \|·\| ⊣ S_ρ with η_C iso ⟺ manifold-like ⟺ descent (§5.2, §10) | **Refuted.** Finite-vs-infinite Hom pigeonhole kills any such bijection, independent of stochasticity; independent sprinklings of one manifold are a.s. non-isomorphic, killing the η_C criterion. (Nuance: §8 already flagged the adjunction "Conjectural/stochastic"; §5.2/§10 asserted it anyway. The assertion is withdrawn, the §8 caution was correct.) | Kernel-checked: `pigeonhole`, `no_deterministic_adjunction_finite_sprinkling` **[propext, Classical.choice, Quot.sound]** — see Fences |
| 5.3 | Replacement: Markov/Giry sprinkling channel + chart-descent certificate with ω_ijk on Conv(C) | **Adopted as the repaired formulation; characterization is a conjecture.** Certificate structure formalized; exact transitions give ω_ijk = 1_G | Kernel-checked: `global_embedding_vanishing_cocycle` [no axioms]; `ChartDescentCert`, `cocycleObstruction` definitions |
| 5.4 | Noise control = transitive closure of G(n, 0.3) (§4.3) | **Weak control, replaced as benchmark.** Near-total order (the source itself reports noise d ≈ 1.35, "near-total-order structure", §7.3). Correct benchmark class: Kleitman–Rothschild 3-layer posets, strict chain ≤ 2 at all n | Kernel-checked: `kr_strict_chain_le_two` [propext, Quot.sound]; source inspection |
| 6 | "Structural proof of reality" (§1, §10.2) | **Downgraded.** Repaired output: a checkable descent certificate + scaling consistency, conjectured to characterize manifold-likeness. No adjunction, no proof of reality | §10.2 (corrected) |

## Receipts

**Python (recomputed at delivery).** `ANA000000001-PYTHON-MomentCheck.py`
run with CPython 3 (stdlib `fractions`, exact for all moment arithmetic;
floats only in the Γ-function table and the log-bias line, as in the
supplied check). Output matched the audit's supplied stdout line for
line:

```
2D true moments (m0, m1): 0 0
2D doc layer moments (m0, m1): -1 0
2D doc all-3 moments (m0, m1): 1 1
w_half * 16: [16, 8, 6, 5]
w_one: [1, 1, 1, 1]
w_3half * 16: [16, 24, 30, 35]
4D true moments (1/2, 1, 3/2): 0 0 0
4D doc layer moments (1/2, 1, 3/2): -14/3 -8/3 -2/3
d=1: true=1.000000, doc=0.500000
d=2: true=0.500000, doc=0.250000
d=3: true=0.228571, doc=0.114286
d=4: true=0.100000, doc=0.050000
Naive log(40)/log(2*sqrt(40)) = 1.4537
```

**Lean (kernel-checked at delivery).**
`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean
ANA000000001-LEAN-CausalSheafRepair.lean` — compiles clean (no errors, no
warnings, no `sorry`/`admit`/added axioms; core/Init only). Axiom audit
(`#print axioms`, appended to the Lean file):

```
'mink6_inter_not_interval' depends on axioms: [propext, Quot.sound]
'singleton_cover_rejected_on_chain2' depends on axioms: [propext]
'subsingleton_presheaf_vacuously_sheaf' does not depend on any axioms
'bd2_true_m0' depends on axioms: [propext]
'bd4_true_mhalf' depends on axioms: [propext]
'mm_1d_chain_is_one' depends on axioms: [propext, Quot.sound]
'kan_sandwich_collapses_on_image' does not depend on any axioms
'kan_sandwich_inverts_when_nonmonotone' depends on axioms: [propext, Quot.sound]
'no_deterministic_adjunction_finite_sprinkling' depends on axioms: [propext, Classical.choice, Quot.sound]
'kr_strict_chain_le_two' depends on axioms: [propext, Quot.sound]
'global_embedding_vanishing_cocycle' does not depend on any axioms
```

**Elaboration repairs to the supplied Lean** (statements unchanged;
proofs only):

1. `pointwise_sheaf_erases_causal_order` was stated as a `theorem`
   returning `Iso S₁ S₂` — a `Type`, not a `Prop`; Lean rejects it as a
   theorem. It is a `def`, and its middle `Iso` is built with explicit
   `Iso.trans` instead of the `<| … |>.` pipeline (expected-type
   failure).
2. `card_valuation`: the supplied `simp [List.countP, …]` unfolds to
   `List.countP.go` normal form, against which the induction hypothesis
   does not close and `omega` fails. Proof now closes by
   `simp [hu, hv, ih]` per case.
3. `kr_strict_chain_le_two`: the supplied nested-`cases` proof names
   chain points (`a b c d`) that Lean 4.35.0's `cases` auto-renames, so
   its `rcases` steps reference nonexistent identifiers. Replaced by a
   layer-rank potential argument (`krRank`, `krOrder_rank_lt`,
   `kr_chain_rank`); the theorem statement is identical.

## Fences — what is NOT claimed

- **Classical.choice.** `pigeonhole` (hence
  `no_deterministic_adjunction_finite_sprinkling`) depends on
  `Classical.choice`, entering through the supplied proof's
  `Classical.em` case split. The audit text claimed "core Lean 4,
  zero `sorry`" — true — but did not claim choice-freedom; the audit
  above records the actual trust base per theorem rather than smoothing
  it. Every other headline theorem is choice-free.
- **No recomputed §7 numbers.** The corrected BD stencil, MM table, and
  prefactor-corrected dimension change every quantitative result in §7;
  none were recomputed in this pass (the Python/Rust implementations
  live outside this folder). §7's curvature rows are labelled invalid in
  place; replacement values are owed, not asserted.
- **Descent-certificate characterization is a conjecture.** The Lean
  file proves the certificate's internal coherence (vanishing cocycle
  for exact transitions) and the refutations. It does not prove that
  certificate + scaling tests characterize manifold-likeness.
- **51 Python tests / 32 Rust tests** cited in the source documents are
  **supplied** values from those documents; the implementations are not
  in this folder and were not run.
- Relationship vs verification: the correspondence between the Lean
  constructions and the prose repairs is recorded per row above; a
  kernel-checked Lean statement verifies the Lean statement, not the
  prose paraphrase of it.
