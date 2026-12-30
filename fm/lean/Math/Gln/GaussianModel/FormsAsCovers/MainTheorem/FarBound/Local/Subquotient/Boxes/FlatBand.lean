import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.Crosses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Boxes.HalfBall.ThetaUnitSeries

noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open Grand Grand.Limit NumberField FormsAsCovers.Infinity FormsAsCovers.Infinity.Pole FormsAsCovers.Graph
open scoped ContDiff

variable {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] [NeZero n] {P : Type} [Divisors P] {c : P → Chain n} {ψ : ℝ → ℝ} {M : ℝ} {V : P → ℝ} {𝒮 : Set P}

theorem IsFlat.smul (h : IsFlat V 𝒮) {t : ℝ} (p : 0 ≤ t) : IsFlat (t • V) 𝒮 := let ⟨A, a, b, c, d⟩ := h
  ⟨t • A, Divisors.smul_mem p a, smul_nonneg p b, smul_add t A V ▸ Divisors.smul_mem p c,
    fun q m => (mul_le_mul_of_nonneg_left (d q m) p).trans_eq (by simp [negPart_def, mul_max_of_nonneg _ _ p])⟩

omit [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] [HasField n] in
theorem zp_eq_anomaly_of_z_eq_zero {c : Chain n} (z : c.z = 0) (m : ℕ) : c.zp m = c.anomaly m := max_eq_left <| by
  obtain rfl | o := eq_or_ne m 0
  · simp [Chain.anomaly, Chain.shrink]
  exact c.sharp_or_blurred.elim (·.anomaly_nonneg o) fun ⟨_, _, b⟩ => absurd z b.1.ne'

theorem isFlat (two : n = 2) (k : IsChains c) (h : True.Base.IsStrict c ψ N d M V) (smooth : ContDiff ℝ ∞ ψ) (compact : HasCompactSupport ψ)
    (legs : ∀ p, 0 < V p → ¬IsFinite (c p) → IsQuaternion (c p)) : IsFlat V {p | IsFinite (c p)} := by
  have anomaly (m : ℕ) : ∃ u ∈ Divisors.units P, ∀ p, u p ≤ (c p).zp m ∧ (IsFinite (c p) → u p = (c p).zp m) :=
    ⟨(c · |>.anomaly m), k.unit _, fun _ => ⟨le_max_left .., fun z => (zp_eq_anomaly_of_z_eq_zero z.1 m).symm⟩⟩
  obtain ⟨C, band⟩ := (exists_convex_equation_isOrder two k smooth compact).exists
  obtain ⟨H, convex, -, -, first⟩ := band 0
  obtain ⟨E, E0, second⟩ := h.order
  obtain ⟨⟨u, mu, hu⟩, v, mv, hv⟩ := And.intro (anomaly N) (anomaly d)
  obtain ⟨a, eq⟩ := Exact.exists_anomaly n
  have pos {D : P → ℝ} (cv : IsConvex D) : IsConvex D⁺ := Divisors.sup_mem cv (Divisors.unit_mem (zero_mem _))
  have both : IsConvex fun p => (c p).z + (c p).mirror.z := by
    simp only [← eq, Chain.mirror_G]; exact Divisors.add_mem (pos (Divisors.unit_mem (k.unit _))) (pos (Divisors.unit_mem (k.unit _)))
  have top := Divisors.add_mem (Divisors.smul_mem (c := 4⁻¹) (by simp) (pos (Divisors.add_mem convex (Divisors.unit_mem (neg_mem (add_mem mu mv))))))
    (Divisors.smul_mem (c := |C| + E + |M|) (by positivity) both)
  simp only [sub_zero, abs_zero, mul_zero, Real.exp_zero, mul_one] at first
  have same {p} (z : IsFinite (c p)) : H p + -(u p + v p) = 4 * V p := by
    rw [((first p).finite z).unique ((second p).finite z), (hu p).2 z, (hv p).2 z, z.1, z.2]; ring
  refine ⟨_, Divisors.add_mem top h.concave, fun p => ?_, by rwa [neg_add_cancel_right], fun p (z : IsFinite _) => ?_⟩ <;>
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.posPart_apply, Pi.zero_apply, smul_eq_mul]
  swap; · rw [same z, z.1, z.2, posPart_def, negPart_def]; clear * -; grind
  have z := (c p).z_nonneg; have z' := (c p).mirror.z_nonneg; have le := le_posPart (H p + -(u p + v p))
  have more : 0 ≤ (|C| + E + |M|) * ((c p).z + (c p).mirror.z) := by positivity
  obtain off | on := le_or_gt (V p) 0
  · linarith [posPart_nonneg (H p + -(u p + v p))]
  by_cases fin : IsFinite (c p)
  · linarith [same fin]
  linarith [(abs_le.1 ((first p).pole (legs p on fin))).1, (abs_le.1 ((second p).pole (legs p on fin))).2, (hu p).1, (hv p).1,
    mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg z z'), mul_le_mul_of_nonneg_right (neg_le_abs M) z, mul_nonneg (abs_nonneg M) z', mul_nonneg E0 (add_nonneg z z')]

end FormsAsCovers.Summit.Far.Boxes
