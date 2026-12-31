import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.BandPoles
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Phase.DeterminantPhase

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tube Filter Real NumberField
variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [PairPlaces n P]

noncomputable abbrev pole' (p : P) : ℝ := (pair p).chain.mirror.z

theorem convex_pole' : IsConvex (pole' : P → ℝ) :=
  have U := (Near.Cross.isUnits_pair P).mirror
  have ⟨_, u, e⟩ := Patch.HasUnits.exists_z ⟨U.1, U.2⟩
  ((IsConvex.of_unit u).max .zero).congr fun p => (e p).symm

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)}

variable (P) in
theorem exists_band_with_comparable_poles (hi : i * i = -1) (two : fdeg n = 2) (s : ℝ) : ∃ B : P → ℝ, IsDivisor B ∧
    (∀ p σ, dist σ s ≤ 1 → graph (pair p).det σ ≠ 0 → graph (pair p).det σ ≤ B p) ∧
      ∃ C > 0, ∀ p, 0 < pole p → 0 < B p → pole p ≤ C * pole' p ∧ pole' p ≤ C * pole p := by
  let ψ : ContDiffBump s := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, h⟩ := (Pole.exists_convex_equation_isOrder (n := base n) two (PairPlaces.dets P) ψ.contDiff ψ.hasCompactSupport).exists
  obtain ⟨H, convex, -, -, order⟩ := h 0
  simp only [sub_zero, abs_zero, mul_zero, exp_zero, mul_one] at order
  obtain ⟨N, unit, le, finite⟩ := (PairPlaces.dets P).exists_cover ψ.continuous ψ.hasCompactSupport
  have z (p : P) : (pair p).det.z = pole p := z_eq_of_fieldAnomaly (pair p).first
  have z' (p : P) : (pair p).det.mirror.z = pole' p := by simpa only [Chain.fieldMirror_z] using z_eq_of_fieldAnomaly (pair p).second
  refine ⟨fun p => min (H p - M * (pole p + pole' p)) (N p), (convex.isDivisor.sub ((convex_pole.add convex_pole').isDivisor.const_mul _)).min (.of_unit unit),
    fun p σ d ne => ?_, 2 * exp (|s| + 2), by positivity, fun p pos l => ?_⟩
  · have f := isFinite_of_graph (pair p).det_fixed ne
    have sum := (order p).finite f
    have := le_hasSum sum σ fun _ _ => mul_nonneg (graph_nonneg ..) ψ.nonneg
    rw [ψ.one_of_mem_closedBall d, mul_one] at this
    exact le_min (by simpa [← z, ← z', f.1, f.2]) (this.trans (sum.tsum_eq ▸ le p f))
  obtain ⟨l, l'⟩ := lt_min_iff.1 l
  have pos' : 0 < pole' p := (Chain.z_nonneg _).lt_of_ne' fun e => pos.ne' ((z p).symm.trans (finite p (.inr ((z' p).trans e)) l').1)
  obtain ⟨b, -, hb, -⟩ := (Patch.exists_base_points hi two).choose_spec _ (pair p).det_fixed (z p ▸ pos) (z' p ▸ pos')
  obtain ⟨b, hb, -⟩ := Chain.Motion.exists_isBlurred hb (1 * 𝔸.ratGL (Tube.coords (base n)).mat)
  rw [view, smul_inv_smul] at hb
  have near : dist (Pole.spot (pair p).det) s < 2 := not_le.1 fun far => by
    have := le_of_abs_le ((order p).pole ⟨(pair p).det_fixed, b, hb⟩)
    rw [ψ.zero_of_le_dist far, z, z'] at this
    linarith
  obtain ⟨lo, up⟩ := abs_le.1 (show |Pole.spot (pair p).det| ≤ |s| + 2 by rw [Real.dist_eq] at near; linarith [abs_sub_abs_le_abs_sub (Pole.spot (pair p).det) s])
  have one : exp (-(Pole.depth (pair p).det / pole p)) ≤ 1 := by simpa using div_nonneg (Pole.depth_nonneg _) pos.le
  rw [Pole.spot, z, z'] at lo up
  rw [le_log_iff_exp_le (by positivity), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)] at lo
  rw [log_le_iff_le_exp (by positivity)] at up
  constructor
  · grw [one] at lo
    exact (one_le_div pos).1 (lo.trans_eq (by ring))
  · refine (div_le_iff₀ pos).1 (((le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg])).trans up).trans (by linarith [exp_pos (|s| + 2)]))

end FormsAsCovers.Infinity.Phase
