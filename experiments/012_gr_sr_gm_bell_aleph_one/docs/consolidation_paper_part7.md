# Part VII — Consolidation into canonical Aleph (2026-12-19)

> **Merge instruction (deliverable B):** this file is the exact text of the new
> `# Part VII` section of `paper.md`. Insert it immediately **before** the line
> `# Provenance and correction receipts` (currently at paper line 2251). Nothing
> else in `paper.md` changes. It is delivered as a standalone file only because
> the full 199 KB paper could not be committed through the API client used for
> this pass; the branch carries every other deliverable in place.

This part records the TOE v0.0.0.1 consolidation pass (directive Phases I–VI). The
narrative above is unchanged; this part states which of its claims are now owned by
canonical Aleph mathematics, what was newly formalized, and what remains open. The
full source-to-canonical crosswalk, including the adversarial audit, verification
receipts, and the dependency-ordered frontier, is
[docs/consolidation_crosswalk.md](consolidation_crosswalk.md); the claim ledger
gains rows `CONS-01`–`CONS-07` and the change log the matching entry.

## VII.1 New canonical mathematics

Three core-only Lean modules (Lean `4.33.0`, zero `sorry`/`admit`/custom axioms,
every exported theorem audited to `{propext, Quot.sound}`) were added to
`fm/lean/Aleph` and registered in the aggregate:

1. **`Aleph.RelayGauge`** (`fm/lean/Aleph/0.4.1.12.6.RelayGauge.lean`). The general
   closed-cycle origin-gauge invariance of Section I.5 (`walkSum_gauge_closed`: the
   gauge contributes exactly the telescope `h(c n) − h(c 0)`), the relay-excess
   split `2E = 2ΔS + 2Ω` (`twoE_eq_twoDeltaS_add_twoOmega`), the **relay dominance
   bound** of T-P-04 in full generality
   (`relay_dominance_bound`: `|Ω₂| ≤ min{D₁, D₂, D₃}` with each `Dₒ ≥ 0`), the
   degenerate-symmetric corollary, and the corrected normalized origin shift of
   `S6-04` (`twoS_originShift_invariant`, `twoE_originShift_invariant`,
   `twoW_originShift`). The experiment-local witnesses
   (`cycleSum3/4_gauge_invariant`, `exp04_relay_bound_witness`,
   `op06_relay_dominance_gap`) are thereby SPECIALIZATIONs of canonical theorems.

2. **`Aleph.LayerCakeLift`** (`fm/lean/Aleph/0.6.4.2.6.LayerCakeLift.lean`). The
   T-Q-04 layer-cake lift in exact integer layers: `lift_norm_sq`
   (`‖Φp‖₂² = ‖p‖₁`), `lift_isometry` (`‖Φp − Φq‖₂² = ‖p − q‖₁`),
   `lift_inner_eq_min` (`⟨Φp,Φq⟩ = Σᵢ min(pᵢ, qᵢ)`), and
   `lift_inner_eq_mass_minus_tv` (the scaled form of `⟨Φp,Φq⟩ = M(1 − TV(p,q))`),
   together with the ordinary-`L¹` obstruction
   (`l1_parallelogram_fails`: `‖f+g‖₁² + ‖f−g‖₁² = 8 ≠ 4 = 2‖f‖₁² + 2‖g‖₁²` for
   disjoint unit `f, g`). This was the paper's flagship quantum lift and had no
   owner anywhere in the estate.

3. **`WitnessedDifference.BellPositiveExtension`**
   (`fm/lean/Aleph/1.1.0.0.206.BellPositiveExtension.lean`). The Bell row of the
   Part V shared extension schema is now a domain instance of the canonical
   `Aleph.«1.1.0.0.114.LocalGlobalObstructionSchema»`: `bellLocalGlobal T D` has the
   observed tables as local sections, nonnegative joint weights over the sixteen
   deterministic assignments as global sections, and a scaled CHSH value above
   `2D` as the obstruction witness, with soundness `bell_sound_bound`
   (`scaledChsh T ≤ 2D` for every positive joint). The module also formalizes the
   two halves of non-equivalence V.4 #2 as one theorem:
   `pr_parity_unrealizable4` (the PR parity model has a genuine `Z₂` cycle
   obstruction) versus `iso_full_support ∧ iso_scaled_chsh` (the isotropic `η = 3/4`
   table scaled by 16 has full support and `S = 3 > 2`), combined in
   `chsh_violation_not_support_holonomy`; and the local-green/global-red separation
   `bell_local_green_global_red`. Completeness (no witness ⇒ positive joint, i.e.
   LP strong duality) is deliberately **not** claimed: it is recorded as
   `OWE-BELL-COMPLETENESS` in the DAG proposal and is frontier item F1.

## VII.2 Classification summary

Per directive §6, the audited classification of the paper's claims against Aleph is
(see the crosswalk for the per-claim table): the record algebra, echo/relay
composition, hidden-null PSD obstruction, second-difference affine detection, the
`Q = t² − x²` invariant, route/loop holonomy, clock integrability,
holonomy-as-deficit, CHSH floors, phase-loss fiber, interference/phase decoding,
Born characterization, and the obstruction-calculus mechanism set are **CANONICAL or
EQUIVALENT** at the finite carrier level; the experiment-local witnesses are
**SPECIALIZATIONs**; the sheaf/Born/causal descent claims of crosswalk paper `011`
remain **REFUTED with owner** (`SheafBornCausalCore`), and nothing in this paper
relied on them. The relativity-side gaps (`T-P-02`/`CM-P-01` Archimedean embedding,
`T-SR-03` paired stationary identity, `T-GR-01` Rindler/lapse, III.6 projective
structure, `T-GR-04` Alexandrov, III.7 EPS/Weyl determination, ≥3-dimensional
inertia, the general-graph cycle-rank basis) have **no Aleph owner** and are
recorded as the frontier — they are not silently promoted from finite analogues.

## VII.3 Audit correction (CR-21 candidate)

The Lean witness for the four-point rectangle is the parallelogram violation
`8 ≠ 4` (and the translated form `1 + 1 ≠ 4`). The prose above states "the asserted
sum is 2, but the identity requires 10"; that arithmetic corresponds to a different
labeling of the same four-point contradiction and should be re-derived or reworded.
The mathematical obstruction itself is unaffected and is now canonical.

## VII.4 Derivation DAG connection

Experiment `012` had no DAG linkage before this pass. A quarantined proposal
`dag/v2/proposals/pending/two-ships-aleph-consolidation-batch1.json`
(`snapshot_revision 51`) now stages one `DERIVED` node (the three modules, with
axiom-audit receipts) and one `OWED` obligation (`OWE-BELL-COMPLETENESS`), with the
deductive `derives` edge into `DER-14502`. Gate validation (`dag_v2_gate --verify
--proposal …`) must be run before promotion; it was not runnable in the
consolidation environment.

## VII.5 How far the reconstruction now reaches (TOE v0.0.0.1 assessment)

- **Mathematical consolidation:** the finite obstruction calculus, the CHSH/Bell
  floor, the layer-cake lift, and the relay/cycle gauge invariance are now single
  canonical Lean results with audited axiom sets; the paper's finite claims are
  either owned by Aleph or explicitly SPECIALIZATIONs of owned results.
- **Physical reconstruction:** unchanged in scope — the finite witnesses are
  canonical, the continuum claims (Minkowski reconstruction, Weyl/EPS, Einstein
  dynamics) remain CONDITIONAL or NOT DERIVED, exactly as Parts II/III record.
- **Empirical adequacy:** not addressed by this pass (no new experiments).
- **Foundational self-accounting:** the Bell instance now lives inside the same
  `LocalGlobalSystem` schema that carries the self-accounting instances, but the
  self-certification boundary itself (COGOPS-003 Theorem 10) remains owned by the
  COGOPS corpus and is not yet mirrored in Aleph.
- **Next obstruction:** F1 (`OWE-BELL-COMPLETENESS`) — the smallest bridge that
  upgrades a closed-on-witnesses result to a general theorem.
