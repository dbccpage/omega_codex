# Mathematician’s verification guide

This package connects the [six core MUB modules](../MUB) to Lean 4.33.0 and Mathlib v4.33.0. The [dependency lock](lake-manifest.json) identifies the exact library revisions. Each signature below includes its input terms. For a matrix certificate, check that each entry and bound corresponds to the object in the theorem.

**Coverage at this revision.** Lean checked all 40,922 scalar rows. Rust regenerated all 40,922 matrix witnesses. Lean checked the ten matrix tests at 9 distinct addresses (row zero of every arc, plus row one of the first East arc). The other 40,913 addresses require kernel receipts before the global physical exclusion can be assembled. [Scalar replay](MUBFullBridge/CompactCoverData.lean) · [Matrix corpus](certs/matrix_evidence/manifest.json) · [Global physical theorem](MUBFullBridge/PhysicalCircleCover.lean) · [Kernel receipt digests](certs/matrix_replay_samples.json)

## From the core terms to Hilbert-space statements

| Core terms from [PR #848](https://github.com/dbccpage/omega_codex/pull/848) | What the bridge proves | What the caller supplies |
|---|---|---|
| `CenterGramBridge.center_gram_bridge_positivity` · `hSub`, `hWeyl`, `hInv` | `singularValue_lower_of_precondition` gives the conditioning inequality. `weyl_singularValues_sub_frobNorm_le` controls the singular-value change. `preimage_norm_le_of_mem_orthogonal_ker` bounds the least-norm correction. | Sizes, rank bound, norm and residual bounds for the concrete preconditioners and maps, and a correction orthogonal to the kernel. |
| Same theorem · `hHerm`, `hLam`, `hPert` | `frobNorm_hermitianize_le` controls Hermitianization. `shifted_posDef_of_scaled_leadingPrincipalMinors_pos` converts positive scaled leading minors into a spectral floor. `weyl_shifted_posDef_of_frobNorm` transports that floor through the perturbation. | Hermitian Gram block, positive shifted leading minors and the Frobenius bound on the supplied correction. |
| `IsolatedWall.feasibility_eq_wall_of_agreement` · `hl0–hl2`, `hs0–hs2` | `sum_prob_eq_norm_sq` gives normalization for each basis. `pure_state_agreement_identity` and `pure_state_wall_score_eq` apply to real-valued squared overlaps. `pure_state_rat_feasibility_bridge` supplies `hs0–hs2` to the rational list theorem. | Three six-entry rational lists and proofs that their entries are the squared overlaps, when using the rational-list formulation. The unit-state formulas also apply to irrational overlaps. |
| `IsolatedLocus.isolated_equality_count_eq_72` · `h_rank32`, `h_vanish`, `h_step` | `isolated_equality_count_eq_72_of_minor_witnesses` obtains the first two terms from two nonzero modular minors and dimension comparisons. `finrank_exact_step` obtains the third from a kernel equivalence and range inclusion. | The specified minor witnesses and dimension comparisons, plus the exact-sequence data when using that route. Evaluation (`h_eval`) and the 72-ray lower count (`h_lower`) are separate terms. |
| `CenterLocus.center_jet_kernel_dimension`, `center_cubic_vanishing_dimension`, `center_quartic_vanishing_dimension` | The corresponding `RankLift.center_*_finrank_eq_*` theorems give actual kernel dimensions 916, 20 and 90 from nonzero full-row minors. | The appropriate modular determinant and a ring map to the coefficient field, injective for the general-base-ring versions. |
| `QuaternionicObstructions.target_b2_no_third_ray_on_closed_interval` · `hsW0_gram`, `hsV0_gram`, `hBraToCert` | `gramCheck_sound` converts the fixed-point Gram tests into operator bounds on the two proposed bases. `deltaCheck_sound` bounds the actual right-quaternionic bra throughout each closed cell. `first_spanning_stage` and `second_spanning_stage` correct both approximate kernels. | The addressed midpoint entries, the two bases and right inverses, the sixteen selected measurement indices and the tests in `MatrixEvidence.Checked`. |
| Same theorem · `hUnit`, `hTraceLower`, `hCubicUpper` | `normalized_physical_trace` evaluates the physical trace. `measured_kernel_coordinates` constructs the two exterior coordinates and the twelve-component vector. `trace_row_change` and `quad_bound_on_physical` control transport to the rounded trace and Plücker coefficients. The compact certificate uses the normalized comparison below. | A normalized quaternionic ray at the specified phase, orthogonality to the equal-sign pair, and the addressed numerical receipt. The narrow rational theorem in #848 uses a different cubic comparison. |

### Perturbed Hermitian block

The task is to bound the Rayleigh quotient of a corrected center Gram block. The comparison class consists of nonzero complex vectors in that block. The cost measure is the real quadratic form divided by squared Euclidean norm. Under the displayed terms every eigenvalue exceeds `61/64000`. [HermitianSylvester.lean](MUBFullBridge/HermitianSylvester.lean)

```lean
theorem t1_block_positivity_of_shifted_sylvester_and_bridge
    {d : ℕ}
    (G₀ : Matrix (Fin d) (Fin d) ℂ) (hG₀ : G₀.IsHermitian)
    (hMinors : ∀ (k : ℕ), 1 ≤ k → ∀ (hk : k ≤ d),
      ∃ s : ℝ, 0 < s ∧
        0 < s * RCLike.re
          (leadingSubmatrix G₀ hk - ((1 / 512 : ℝ) : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)).det)
    (W : Matrix r m ℂ) (A₀ A : Matrix m n ℂ) (R : Matrix n r ℂ)
    (hr : 0 < Fintype.card r)
    (hrank : Module.finrank ℂ (LinearMap.range (toEuclidCLM A).toLinearMap) ≤ Fintype.card r)
    (normW normR condErr mapErr total : ℚ)
    (hW0 : 0 ≤ normW) (hW2 : normW ≤ 2) (hW_norm : ‖W‖ ≤ (normW : ℝ))
    (hR0 : 0 ≤ normR) (hR4 : normR ≤ 4) (hR_norm : ‖R‖ ≤ (normR : ℝ))
    (hCond : ‖W * A₀ * R - 1‖ ≤ (condErr : ℝ)) (hErr : condErr < 1 / 2)
    (hMap : frobNorm (A - A₀) ≤ (mapErr : ℝ)) (hMap_lt : mapErr < 1 / 32)
    (Δ : EuclideanSpace ℂ n) (hΔ_ker : Δ ∈ (LinearMap.ker (toEuclidCLM A).toLinearMap)ᗮ)
    (hTot_norm : ‖toEuclidCLM A Δ‖ ≤ (total : ℝ))
    (hTot0 : 0 ≤ total) (hTot_lt : 32 * total < 1 / 1000)
    (E : Matrix (Fin d) (Fin d) ℂ) (hE_le : frobNorm E ≤ ‖Δ‖) :
    (∀ x : Fin d → ℂ, x ≠ 0 →
      (61 / 64000 : ℝ) * ‖WithLp.toLp 2 x‖ ^ 2 <
        RCLike.re (star x ⬝ᵥ (G₀ + hermitianize E) *ᵥ x)) ∧
    ((G₀ + hermitianize E) - ((61 / 64000 : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosDef ∧
    (∀ i : Fin d,
      (61 / 64000 : ℝ) < (hG₀.add (isHermitian_hermitianize E)).eigenvalues i)
```

### Isolated triple

The task is to bound mean two-copy agreement for the specified triple `T0` over all unit pure states in complex dimension six. The cost is `twoCopyAgreement T0 v`. The explicit witness `v0` attains the value in the conclusion. The universal lower bound takes the semidefinite matrix and the sum-of-squares identity as terms. `global_wall_lower_bound_of_congruence_sos` supplies semidefiniteness from the kernel, diagonal dominance and invertibility data. The mixed state `rho` has purity `1/2` and agreement `1/6`, strictly below the pure-state floor. [IsolatedWallGlobal.lean](MUBFullBridge/IsolatedWallGlobal.lean)

```lean
theorem global_wall_lower_bound_of_veronese_sos
    (Q : Matrix (Fin 441) (Fin 441) ℝ) (hQ : Q.PosSemidef)
    (hsos : ∀ v : EuclideanSpace ℂ (Fin 6),
      veroneseLift441 v ⬝ᵥ (Q *ᵥ veroneseLift441 v) =
        3 * (twoCopyAgreement T0 v - ((24 - Real.sqrt 6) / 120) * ‖v‖ ^ 4) * ‖v‖ ^ 4)
    {v : EuclideanSpace ℂ (Fin 6)} (hv : ‖v‖ = 1) :
    (24 - Real.sqrt 6) / 120 ≤ twoCopyAgreement T0 v ∧
      wallFeasibility T0 v ≤ (88 + 3 * Real.sqrt 6) / 100
```

### Modular rank lift

The task is to lower-bound the matrix rank after passing to a characteristic-zero field. The comparison class comprises matrices with the given modular subdeterminant. The cost measure is the dimension of the image of the associated linear map. This transfer also applies to split-prime data once the coefficient maps and equality of the input matrices are supplied. [RankLift.lean](MUBFullBridge/RankLift.lean)

```lean
theorem rank_field_ge_of_scaled_zmod_minor_ne_zero
    {K m n : Type*} {k : ℕ}
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [Field K] [CharZero K]
    (p : ℕ) (A : Matrix m n K) (D : ℤ) (M_int : Matrix m n ℤ)
    (_hD : (D : ZMod p) ≠ 0)
    (hscale : ∀ i j, (D : K) * A i j = (M_int i j : K))
    (r : Fin k → m) (c : Fin k → n)
    (h : ((M_int.submatrix r c).map (Int.castRingHom (ZMod p))).det ≠ 0) :
    k ≤ A.rank
```

### Right-quaternionic rays and equal-sign circles

A ray is represented by a nonzero vector in `Fin 6 → Quaternion ℝ` up to right rescaling. The right-linear inner product uses `∑ k, star (b k) * v k`. Its order matters. For a unit state, the homogeneous unbiasedness equation gives squared overlap `1/6` with a unit basis vector.

Both components of the quaternionic bra are evaluated on the symplectic columns of the candidate. Its decomposable two-form gives the squared measurement overlap and has trace one for a unit ray. The two specified equal-sign rays are unscaled and have squared norm six. For a phase change from `v` to `u`, the four-row bra difference has row Gram matrix `4 |u − v|² I₄`. The coefficient four is exact for the squared Euclidean operator norm. Combining this identity with the Cayley chord estimate gives the chart bound. [Rays and charts](MUBFullBridge/RaysAndCharts.lean) · [Bra perturbation](MUBFullBridge/BraPerturbation.lean) · [Physical coordinates](MUBFullBridge/QuaternionicBridge.lean)

```lean
theorem cayley_surjective (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ c t, t ∈ Set.Icc (-1 : ℝ) 1 ∧ cayley c t = u

theorem cayley_chord_sq_le (c : CayleyChart) (t s : ℝ) :
    ‖cayley c t - cayley c s‖ ^ 2 ≤ 4 * (t - s) ^ 2

theorem normalized_physical_trace (v : RayVector) (hv : Normalized v) :
    (∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) = 1

theorem measurement_on_ray_minors (b v : RayVector) :
    ∑ i, ∑ j, conj (ketOne b i) * conj (ketTwo b j) * rayMinor v i j =
      Complex.ofReal (Quaternion.normSq (innerH b v))

theorem equalSignRay_normSq (l n m : Bool) (u : ℂ) (hu : ‖u‖ = 1) :
    rayNormSq (equalSignRay l n m u) = 6

theorem equalSignBra_delta_op_sq (l n : Bool) (u v : ℂ) :
    ‖equalSignBraMatrix l n u - equalSignBraMatrix l n v‖ ^ 2 =
      4 * Complex.normSq (u-v)

theorem equalSignBra_chart_op_sq_le (l n : Bool) (c : CayleyChart) (t s : ℝ) :
    ‖equalSignBraMatrix l n (cayley c t) - equalSignBraMatrix l n (cayley c s)‖ ^ 2 ≤
      16 * (t-s)^2
```

## Compact equal-sign cover

**Statement** The deposit records contiguous coverage of both parameter intervals for every listed component.

**Holds On (Terms)** The task is to cover the phase of each of the four equal-sign components on `v = i u`. The comparison class consists of the closed East and West Cayley arcs for each listed pair. The cost measure is the number of stored closed parameter intervals, including both endpoints. East is `(1−t²+2it)/(1+t²)`, West is its negative, and each chart uses `−1 ≤ t ≤ 1`. Their common endpoints are `±i`.

| (l, sign) | East | West | Total |
|---|---:|---:|---:|
| (0, +1) | 5,045 | 5,331 | 10,376 |
| (0, -1) | 5,233 | 4,861 | 10,094 |
| (1, +1) | 5,395 | 4,843 | 10,238 |
| (1, -1) | 5,130 | 5,084 | 10,214 |
| **All components** | **20,803** | **20,119** | **40,922** |

The selector uses `negative = false` for sign +1 and `negative = true` for sign −1. Its conclusion includes membership in the chosen arc’s deposited row list. [Cover gluing](MUBFullBridge/CompactCover.lean)

```lean
theorem unit_phase_has_checked_row (l : Fin 2) (negative : Bool) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ (chart : CayleyChart) (t : ℝ) (r : Row),
      t ∈ Set.Icc (-1 : ℝ) 1 ∧ cayley chart t = u ∧
      r ∈ (arcFor l negative chart).2.2.rows ∧ r.valid = true ∧
      t ∈ Set.Icc (parameter r.lo) (parameter r.hi)
```

**Discharges / Extends** Every row uses the cubic branch. There are zero exceptional brackets. The largest recorded normalized cube upper bound is `6249703131903/50000000000000`. Its difference from `1/8` is `296868097/50000000000000`. The SHA-256 of the entire 31,815,027-byte file is `db548f56be67ffd6f3a056a890d1b49293d6d1cb3cd10ac53b8420cdde716ca7`. The field `payload_sha256` inside that file has a different hashing scope. [Certificate](certs/v_eq_iu_compact_cover.json)

For a row write `Z = z_max` and `R = rem_e + norm_l · d_q`. The Rust verifier computes the upward-rounded upper bound for `Z³ R / (8 (1 − d_t Z)³)` with `1 − d_t Z > 0`. A physical trace with `0 ≤ z ≤ Z`, `1 − d_t z ≤ |Tz|` and `|Tz|³ ≤ R z³` would contradict a strict normalized bound below `1/8`.

**Counterexamples / Excluded Scope** Consider the first East row of `(0,+1)`. Its normalized bound is `4114436570089/100000000000000`, while the older coarse bound `8R` is `3139973981257848317963087103/1250000000000000000000000000`, greater than `1/8`. No compact row meets the old coarse threshold. The kernel checks this failure for every row with `deposited_coarse_bound_fails`.

**Lean / Rust / Receipt Pointers** The JSON stores interval endpoints, summaries of the matrix estimates and the resulting scalar bounds. The Rust reader reconstructs the selected rows, approximate kernel matrices `W,V`, approximate right inverses `P_A,P_H` and multiplier `L` for each leaf. It verifies the proposed matrices and compares the recomputed estimates with the deposit. The Lean replay reads every deposited row, checks its scalar inequalities and proves endpoint gluing. `deposited_totals` records the overall count and worst bound. `first_east_endpoint_checked` is a concrete endpoint instance, and `rejects_first_row_wrong_h_ceiling` exercises a corrupted row. [Rust replay](../../../code/rust/math/mub/quaternionic_obstructions/circles_compact_cover.rs) · [Matrix verification](../../../code/rust/math/mub/quaternionic_obstructions/pluecker_kernel.rs)

### From one row to a physical exclusion

`Row.real_trace_terms` proves the normalized real inequality for each valid row. `Row.exclude_normalized_ray` consumes five further terms for a specific candidate. With `z` its corrected kernel coordinate, `q` its quadratic residual, `T` the trace map and `L` the cubic multiplier, the estimates are listed below.

| Term | Estimate to prove for the reconstructed matrices |
|---|---|
| `hz` | Coordinate norm bounded by the row’s `z_max`. |
| `hL` | Operator norm of the bilinear multiplier bounded by `norm_l`. |
| `htrace` | Error between the normalized physical trace and `T z` bounded by `d_t · ‖z‖`. |
| `hquad` | Quadratic residual norm bounded by `d_q · ‖z‖²`. |
| `hresidual` | Cubic residual norm bounded by `rem_e · ‖z‖³`. |

The stored natural numbers in the signature represent scalars in units of `10⁻¹⁴`. The auxiliary coarse bound uses units of `10⁻²⁸`. [Row checker](MUBFullBridge/CompactCoverCore.lean) · [Normalized exclusion and coarse-bound counterexample](MUBFullBridge/CompactCover.lean)

```lean
theorem Row.exclude_normalized_ray {r : Row} (hr : r.valid = true)
    {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup P] [NormedSpace ℂ P]
    (v : RayVector) (hv : Normalized v) (z : E) (q : P)
    (T : E →L[ℂ] ℂ) (L : E →L[ℂ] (P →L[ℂ] ℂ))
    (hz : ‖z‖ ≤ (r.z : ℝ) / 100000000000000)
    (hL : ‖L‖ ≤ (r.normL : ℝ) / 100000000000000)
    (htrace : ‖(∑ i : Fin 6, rayMinor v (.inl i) (.inr i)) - T z‖ ≤
      ((r.dT : ℝ) / 100000000000000) * ‖z‖)
    (hquad : ‖q‖ ≤ ((r.dQ : ℝ) / 100000000000000) * ‖z‖^2)
    (hresidual : ‖(T z)^3 - L z q‖ ≤ ((r.remE : ℝ) / 100000000000000) * ‖z‖^3) : False

theorem deposited_coarse_bound_fails (l : Fin 2) (negative : Bool) (chart : CayleyChart)
    {r : Row} (hm : r ∈ (arcFor l negative chart).2.2.rows) :
    (1 / 8 : ℝ) ≤ (r.z2 : ℝ) / 100000000000000^2
```

### Reconstructing the matrix evidence

At each addressed cell the pinned producer reconstructs an eight-column bra kernel basis `W`, a four-column right inverse `P_A`, a twelve-column measurement kernel basis `V`, a sixteen-column right inverse `P_H`, a 12-by-70 cubic multiplier `L`, and sixteen selected measurement indices. The kernel bases and right inverses are approximations. The transport stores their nonzero signed Gaussian integer entries, the rounded midpoint bra, and the stage bounds. Lean reconstructs the 20 measurement rows, the twelve-entry trace covector, and the 70 quadratic forms from these inputs. The 643 shards hold all 40,922 records, up to 64 per shard. Their compressed size totals 343,550,817 bytes. The decoded frames total 551,933,891 bytes. The deposit uses Zstandard CLI 1.5.7 with `-9 -T1`. The manifest SHA-256 is `b9ded236a306034e30cfa9ca63dcbbe1f2e36010cc3f8574ed75441b8c5afd7a`. Its offsets, arc number and row indices identify the original intervals. [Matrix manifest](certs/matrix_evidence/manifest.json) · [Rust extractor](tools/export_witnesses.py) · [Shard format and checks](tools/witness_shards.py) · [Lean decoder](MUBFullBridge/MatrixEvidenceShard.lean)

For example, the first East cell of `(0,+1)` is `[−1,−2047/2048]`, with midpoint `−4095/4096`. Its multiplier Frobenius ceiling is `1279997704303261/10¹⁴`, its cubic residual ceiling is `148537/25000000000000`, and its normalized upper bound is `4114436570089/10¹⁴`. The first shard is 542,032 bytes. The independent Lean parity check compares all fourteen metadata fields and all nine matrices against Rust for each of the first two cells. The complete direct proof for the second cell took 116.3 seconds and peaked at 7.5 GiB on the review host. Adding one physical unit to the proposed right inverse’s top-left entry breaks the first-stage test. Decreasing the midpoint rounding allowance from three to two fixed-point units also breaks its test. [Stage checks](MUBFullBridge/WitnessStageReplay.lean) · [Midpoint checks](MUBFullBridge/MidpointBraRoundingCell.lean)

### Reading the physical matrix terms

The twenty measurement rows use the first five columns in each of the four bases of `Mub6.Quaternionic.entries`. The five coordinate rows have squared ray length one. The fifteen Fourier rows have squared length six after removing the original extra factor two. The physical measurement frame acts on the 66 increasing pairs of twelve symplectic coordinates. Its operator norm is at most six. Its fixed-point approximation differs by at most `39/10¹⁴` in both Frobenius and Euclidean operator norm. [Original four bases](../MUB/QuaternionicMUB6.lean) · [Canonical row coordinates](MUBFullBridge/PhysicalKernelCoordinates.lean) · [Measurement operator](MUBFullBridge/MeasurementFrame.lean) · [Frame rounding](MUBFullBridge/MeasurementFrameRounding.lean)

`MatrixEvidence.Checked arc index p r` ties a witness to its component, chart, scalar row and position. Ten fields check the address and shapes, midpoint rounding, bra change, each of the two corrected-kernel stages, both Gram defects and the multiplier norm, the rounded measurement rows, the trace, the quadrics, and the cubic residual. Here `H` has shape 20 × 28, `T` has twelve coefficients, and `Q` has 70 × 78 coefficients in lexicographic order. The cubic residual comparison includes all 364 sorted degree-three monomials. [Ten numerical terms](MUBFullBridge/MatrixEvidenceChecks.lean) · [Coordinate rounding](MUBFullBridge/SingleRoundWitness.lean) · [Cubic coefficients](MUBFullBridge/PhysicalCubicWitness.lean)

For the corrected eight-column bra kernel basis with lower stretch `sW` and the corrected twelve-column measurement kernel basis with lower stretch `sV`, the recovered coordinate satisfies `‖z‖ ≤ 1/(sW² sV)`. This estimate applies to every unit candidate satisfying the two quaternionic bra equations and the selected measurement equations. Its cost is Euclidean coordinate norm. The bounds on the trace, quadrics and multiplier all use that same coordinate. [Coordinate recovery](MUBFullBridge/PhysicalKernelCoordinates.lean) · [Exterior-power change](MUBFullBridge/ExteriorPerturbation.lean) · [Transport bounds](MUBFullBridge/RowTransportBounds.lean)

The non-vacuity probe uses the explicit ray `(0,0,√2/2,√2/2,0,0)`. It has norm one and is orthogonal to both family-zero, positive-sign rays at every phase. At the first East endpoint its physical trace is one. This tests the hypotheses preceding the unbiasedness obstruction. [Concrete physical ray](MUBFullBridge/PhysicalRayProbe.lean)

```lean
theorem first_east_ray_probe :
    Normalized twoEntryRay ∧
    (∀ m, innerH (equalSignRay false false m (cayley .east (-1))) twoEntryRay = 0) ∧
    (∑ k : Fin 6, rayMinor twoEntryRay (.inl k) (.inr k)) = 1
```

The per-cell theorem takes the ten numerical tests for one indexed record, scalar validity, closed interval membership, normalization and orthogonality. Its conclusion rules out simultaneous unbiasedness to the twenty measurements, including the sixteen selected for that record. Any vector unbiased to every member of the four original bases would be unbiased to these twenty. [Physical cell theorem](MUBFullBridge/PhysicalCellExclusion.lean)

```lean
theorem checked_cell_excludes (p : Payload) (r : Row) {idx : Nat}
    (hc : Checked p.arc idx p r) (hr : r.valid = true)
    (t : ℝ) (ht : (midpoint r.lo : ℝ) ≤ t ∧ t ≤ (midpoint r.hi : ℝ))
    (v : RayVector) (hv : Normalized v)
    (orth : ∀ m, innerH (equalSignRay (labels p.arc).1 (labels p.arc).2.1 m
      (cayley (labels p.arc).2.2 t)) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v
```

The first East interval has a finished instance of this theorem. The all-phase version takes `EveryPhysicalCell`, expressing one checked matrix witness at each address of the eight scalar lists. `everyPhysicalCell_of_ranges` constructs it from complete indexed ranges. [Closed interval and circle theorems](MUBFullBridge/PhysicalCircleCover.lean) · [Indexed range gluing](MUBFullBridge/MatrixEvidenceRanges.lean)

```lean
def EveryPhysicalCell : Prop :=
  ∀ (l : Fin 2) (negative : Bool) (c : CayleyChart) (i : Nat) (r : Row),
    (arcFor l negative c).2.2.rows[i]? = some r →
      ∃ p, Checked (ordinal l negative c) i p r
```

```lean
theorem first_physical_interval (t : ℝ)
    (ht : (midpoint firstRow.lo : ℝ) ≤ t ∧ t ≤ (midpoint firstRow.hi : ℝ))
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay false false m (cayley .east t)) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v

theorem unit_phase_exclusion (records : EveryPhysicalCell)
    (l : Fin 2) (negative : Bool) (u : ℂ) (hu : ‖u‖ = 1)
    (v : RayVector) (hv : Normalized v)
    (ho : ∀ m, innerH (equalSignRay (decide (l.val = 1)) negative m u) v = 0) :
    ¬ ∀ j, Unbiased (physicalMeasurement j) v
```

### Cubic coefficient and multiplier replay

The task is to bound the cubed trace for every coordinate vector in the selected twelve-dimensional kernel. The comparison class consists of the 364 sorted cubic monomials and the 70 quadratic rows. The costs are the Euclidean norm of the residual coefficient vector and the Frobenius norm of the 12 × 70 multiplier.

At fixed-point scale S = 10¹⁴, three trace coefficients multiply at denominator S³. A multiplier–quadric product has denominator S², so the checker multiplies its Gaussian numerator by S before subtraction. Repeated indices give trace multiplicities 1, 3 or 6. Each distinct choice of linear index contributes one contraction. The energy inequality checks the squared sum over exactly the sorted triples. [Coefficient transport](MUBFullBridge/CubicResidualSound.lean) · [Collected polynomial](MUBFullBridge/PhysicalCubicWitness.lean)

```lean
theorem polynomial_trace_bound_of_checks (p : Payload) (r : Row)
    (hl : p.l.shaped 12 70 = true) (hq : p.q.shaped 70 78 = true)
    (hn : p.normChecks r = true) (hr : p.residualCheck r = true)
    (z : Fin 12 → ℂ) {dq : ℝ}
    (hquad : coeffNorm (quadEval (storedQ p) z) ≤ dq * coeffNorm z ^ 2) :
    ‖traceEval (storedT p) z‖ ^ 3 ≤
      ((r.remE:ℝ)/scale + ((r.normL:ℝ)/scale)*dq) * coeffNorm z^3
```

The first East (0,+1) record has residual ceiling 594,148 ticks and multiplier ceiling 1,279,997,704,303,261 ticks. Raising just the real part of L[7,69] by one changes the z₇³ coefficient ceiling from 9 ticks to 100,000,000,000,007 ticks. Its single coefficient therefore forces the full residual checker to reject the proposed change. [Kernel mutation](MUBFullBridge/CubicResidualControl.lean)

The packed multiplication proof verifies the same `L Q` coefficients by bounding their digits and checking twelve integer row identities. It checks the proposed product against the stored `L` and reconstructed `Q` before applying the original residual test. On the first East interval this step took 30.0 seconds including decoding, with 14.2 seconds in kernel checking. [Packed row identities](MUBFullBridge/PackedRows.lean) · [Concrete first-cell comparison](MUBFullBridge/PackedRowFirstCell.lean)

## Reproduce the checks

Start at the repository root with the pinned toolchain. Run the cache command inside the standalone Lake package so that prebuilt objects unpack beside its pinned dependencies. The full package build completed 2,790 jobs with zero errors and zero warnings.

```sh
(cd fm/lean/MUBFullBridge && lake exe cache get)
lake -d fm/lean/MUBFullBridge build
python3 fm/lean/MUBFullBridge/replay_cover.py
python3 fm/lean/MUBFullBridge/axiom_census.py
cargo test --release --locked --offline --manifest-path code/rust/Cargo.toml -p omega_mub_math
```

The Rust archive tests read the Git LFS payload for `family-minimum.zip`. In a pointer-only checkout, materialize this fixture before running the release command above. Its 184,784,045 bytes have SHA-256 `85d24b5de08aa4c99a109659e1104de1cebec942f87d9affc5815a2cc1fe26d8`.

Using Cargo and rustc 1.100.0, the full release run passed 122 library tests and two integration tests. It regenerated the complete compact cover and compared the resulting bytes with the frozen JSON. Three tests carry an explicit ignore attribute. They generate the archive, invoke a separate pinned Lean build, or require the published Zenodo baseline. Cargo reported 47 unused workspace dependencies and 91 member manifests that do not inherit the workspace lint table. These diagnostics originate in the pinned manifests.

```sh
git lfs pull --include='experiments/mub_derivations/2_mub_invariant_systems_20261201/One_equator_three_axes_verification/kits/family-minimum.zip'
```

Run the following from `fm/lean/MUBFullBridge` with Git, Python, Zstandard and the locked Rust dependencies available. The first command checks the manifest and all shard digests. The second checks the selected row’s matrix comparisons in the Lean kernel. To check a consecutive range, pass its arc, first row and count.

```sh
python3 tools/witness_shards.py verify certs/matrix_evidence
python3 tools/verify_matrix_cells.py 0 0 1
```

Different machines can take disjoint ranges of the same arc or separate arcs. For example, one machine can run `python3 tools/verify_matrix_cells.py 0 0 64 --batch-size 1 --emit receipts` and another can replace the first row index with 64 to check rows 64 through 127. Use the same commit and locked toolchain on both machines. For a team of N machines, assign distinct `MUB_WORKER_INDEX` values from zero through N−1 and set `MUB_WORKERS=N` on each. The manifest order below assigns every shard once. With the defaults a single machine runs the whole deposit. To assemble a full physical theorem, collect the verified ranges under a common receipt directory. Each command below handles an interrupted run by validating completed ranges before continuing. One-cell batches bound the amount held by each Lean process. The finalizer requires every interval in all eight lists, along with the corresponding source, compiled proof and input digest. [Range checker](tools/verify_matrix_cells.py) · [Full assembly](tools/finalize_matrix_cells.py)

```sh
export MUB_RECEIPTS="$PWD/.lake/matrix-receipts"
python3 - <<'PYTHON'
import json, os, subprocess, sys
from pathlib import Path
manifest = json.loads(Path("certs/matrix_evidence/manifest.json").read_bytes())
workers = int(os.environ.get("MUB_WORKERS", "1"))
index = int(os.environ.get("MUB_WORKER_INDEX", "0"))
if not 0 <= index < workers:
    raise SystemExit("Worker index must lie between zero and the worker count minus one")
for shard in manifest["shards"][index::workers]:
    subprocess.run([sys.executable, "tools/verify_matrix_cells.py",
                    str(shard["arc"]), str(shard["first"]), str(shard["count"]),
                    "--batch-size", "1", "--emit", os.environ["MUB_RECEIPTS"]], check=True)
PYTHON
```

After all workers finish, combine their `WaveAMatrixReceipts/` files under `$MUB_RECEIPTS` on the coordinator. From the pinned package directory run the finalizer there.

```sh
python3 tools/finalize_matrix_cells.py "$MUB_RECEIPTS"
```

Use compiled receipts from trusted workers for fast assembly. To reproduce a volunteer’s result independently, run the range command with a fresh empty `--emit` directory on a trusted machine. This regenerates its source from the pinned inputs and rechecks its numerical terms and theorem dependencies. For West row zero of `(0,+1)`, the generated object occupied 1,010,232 bytes and an independent `leanchecker` replay on the pinned toolchain took 83.8 seconds. Budget separately for an independent second pass.

To compare a fresh Rust export with the deposited shard, use the exact pinned Rust source. The shard check compares raw and compressed hashes. The parity command compares all decoded fields and all entries of the reconstructed H, T and Q arrays for the selected cell.

```sh
work=$(mktemp -d)
python3 tools/export_witnesses.py "$work/export"
python3 tools/witness_shards.py reproduce certs/matrix_evidence "$work/export" 0 0 "$work/rebuilt"
"$work/export" certs/v_eq_iu_compact_cover.json 0 0 1 derived > "$work/cell.json"
lake env lean --run tools/check_matrix_parity.lean certs/matrix_evidence/arc-00/000000.mubws.zst 0 64 "$work/cell.json"
```

If the default cache endpoint is unavailable, the official CDN serves the matching prebuilt objects. Run this in place of the first command.

```sh
(cd fm/lean/MUBFullBridge && MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4 lake exe cache get)
```

The [parity check](replay_cover.py) validates the full-file SHA-256 and re-elaborates the data source to check all 40,922 rows, even in a checkout with existing build products. The [census](axiom_census.py) discovers public theorems by declaring module and runs `#print axioms` on each. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay rejected both a byte-only change to the archive and an altered first-row arithmetic bound.

The census covered 823 public theorem entries across 57 package modules, including generated theorems. Eighty-two had no axiom dependencies. Of the others, 130 used only `propext`, two used only `Quot.sound`, 53 used `propext` and `Quot.sound`, and 556 used all three permitted dependencies. The concrete theorem `deposited_totals` had no axiom dependencies.

## Remaining mathematical obligations

- To conclude physical exclusion on all four equal-sign circles, supply `EveryPhysicalCell`. This requires the ten matrix checks for every addressed interval. Each checked interval supplies the corrected coordinates and their physical trace and quadratic estimates. The scalar cover and the matrix corpus have separate reproducibility checks.
- Complete exclusion for the opposite-sign circle-pair curves remains open.
- The classification of rays outside the known strata in quaternionic projective space `ℍP⁵` remains open.
- The global complex dimension-six triplet classification belongs to Wave B.
- The dimension-ten program has its own comparison classes and certificates. Its general extension problem remains open.
