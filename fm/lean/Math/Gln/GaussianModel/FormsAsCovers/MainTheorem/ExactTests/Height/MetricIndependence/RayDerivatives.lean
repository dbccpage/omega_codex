import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.Defs

noncomputable section

namespace FormsAsCovers.Summit.Height.Metric

open Filter Topology Matrix
open scoped ComplexConjugate

variable {J J' : Type} {k : ℕ} {v w : Fin k → ℂ} {m : Matrix (Fin k) (Fin k) ℂ}

variable (k) in
abbrev Mat := Matrix (Fin k) (Fin k) ℂ

theorem len_nonneg (v : Fin k → ℂ) : 0 ≤ sqLen v := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem len_pos (h : v ≠ 0) : 0 < sqLen v := let ⟨j, n⟩ := Function.ne_iff.1 h; Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, by simp, pow_pos (norm_pos_iff.2 n) _⟩

theorem coe_len (v : Fin k → ℂ) : (sqLen v : ℂ) = ∑ j, v j * conj (v j) := by simp [sqLen, Complex.mul_conj']

theorem len_star (v : Fin k → ℂ) : sqLen (star v) = sqLen v := by simp [sqLen]

theorem len_smul (r : ℂ) (v : Fin k → ℂ) : sqLen (r • v) = ‖r‖ ^ 2 * sqLen v := by simp [sqLen, mul_pow, Finset.mul_sum]

theorem ray_star (v : Fin k → ℂ) (a b) : ray (star v) a b = ray v b a := by simp [ray, len_star, mul_comm]

theorem moved_ne (u : IsUnit m) (h : w ≠ 0) : m *ᵥ w ≠ 0 := ((mulVec_injective_iff_isUnit.2 u).ne_iff' (mulVec_zero m)).2 h

def gain (m : Mat k) (w : Fin k → ℂ) : ℝ := sqLen (m *ᵥ w) / sqLen w

theorem gain_pos (u : IsUnit m) (h : w ≠ 0) : 0 < gain m w := div_pos (len_pos (moved_ne u h)) (len_pos h)

theorem log_gain (u : IsUnit m) (h : w ≠ 0) : Real.log (gain m w) = Real.log (sqLen (m *ᵥ w)) - Real.log (sqLen w) := Real.log_div (len_pos (moved_ne u h)).ne' (len_pos h).ne'

theorem mul_ray (m : Mat k) (w a b) : (m * of (ray w)) a b = (m *ᵥ w) a * conj (w b) / sqLen w ∧ (of (ray w) * mᴴ) a b = w a * conj ((m *ᵥ w) b) / sqLen w := by
  simp only [mul_apply, mulVec, dotProduct, map_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
  constructor <;> congr! 1 <;> simp [ray] <;> ring

theorem conj_ray (m : Mat k) (w a b) : (m * of (ray w) * mᴴ) a b = (m *ᵥ w) a * conj ((m *ᵥ w) b) / sqLen w := by
  rw [mul_apply]; simp only [mul_ray]; generalize (m *ᵥ w) a = x
  simp only [mulVec, dotProduct, map_sum, Finset.mul_sum, Finset.sum_div]; congr! 1; simp; ring

def pairing (m : Mat k) (v w : Fin k → ℂ) : ℝ := ‖v ⬝ᵥ m *ᵥ w‖ ^ 2 / (sqLen v * sqLen w)

def view (m : Mat k) (v w : Fin k → ℂ) := ((ray (mᴴ *ᵥ star v), Real.log (gain mᴴ (star v))), (ray (m *ᵥ w), Real.log (gain m w)), pairing m v w)

theorem scaled {r : ℂ} (h : r ≠ 0) (m : Mat k) (w) : ray (m *ᵥ (r • w)) = ray (m *ᵥ w) ∧ gain m (r • w) = gain m w := by
  refine ⟨funext₂ fun a b => ?_, by simp [gain, mulVec_smul, len_smul, mul_div_mul_left, h]⟩
  simp only [ray, mulVec_smul, len_smul, Pi.smul_apply, smul_eq_mul, _root_.map_mul]
  rw [mul_mul_mul_comm, Complex.mul_conj']; simp [mul_div_mul_left, h]

theorem exists_unit (h : w ≠ 0) : ∃ r ≠ (0 : ℂ), r • w ∈ _root_.Metric.sphere 0 1 := ⟨(‖w‖ : ℂ)⁻¹, by simpa, by simp [norm_smul, h]⟩

theorem continuous_len : Continuous (sqLen (k := k)) := by unfold sqLen; fun_prop

theorem tendsto_view {l : Filter J} {u : J → Mat k} {x y : J → Fin k → ℂ} (a : Tendsto u l (𝓝 m)) (b : Tendsto x l (𝓝 v)) (c : Tendsto y l (𝓝 w)) (unit : IsUnit m) (p : v ≠ 0)
    (q : w ≠ 0) : Tendsto (fun j => view (u j) (x j) (y j)) l (𝓝 (view m v w)) := by
  have len {x} {v : Fin k → ℂ} (h : Tendsto x l (𝓝 v)) := (continuous_len.tendsto _).comp h
  have act {u x} {m : Mat k} {v} (a : Tendsto u l (𝓝 m)) (b : Tendsto x l (𝓝 v)) : Tendsto (fun j => u j *ᵥ x j) l (𝓝 (m *ᵥ v)) := by
    simpa only [Function.comp_def] using ((continuous_fst.matrix_mulVec continuous_snd).tendsto (m, v)).comp (a.prodMk_nhds b)
  have both {u x} {m : Mat k} {v} (a : Tendsto u l (𝓝 m)) (b : Tendsto x l (𝓝 v)) (unit : IsUnit m) (p : v ≠ 0) :
      Tendsto (fun j => (ray (u j *ᵥ x j), Real.log (gain (u j) (x j)))) l (𝓝 (ray (m *ᵥ v), Real.log (gain m v))) :=
    (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => (((act a b).apply_nhds i).mul ((act a b).apply_nhds j).star).div (len (act a b)).ofReal
      (Complex.ofReal_ne_zero.2 (len_pos (moved_ne unit p)).ne')).prodMk_nhds (((len (act a b)).div (len b) (len_pos p).ne').log (gain_pos unit p).ne')
  exact (both a.star b.star unit.star (star_ne_zero.2 p)).prodMk_nhds ((both a c unit q).prodMk_nhds
    (((tendsto_finsetSum _ fun i _ => (b.apply_nhds i).mul ((act a c).apply_nhds i)).norm.pow 2).div ((len b).mul (len c)) (mul_pos (len_pos p) (len_pos q)).ne'))

theorem exists_radius {Λ : Type} [PseudoMetricSpace Λ] {K : Set Λ} {γ : Λ → Mat k} (c : IsCompact K) (h : ∀ x ∈ K, ContinuousAt γ x ∧ IsUnit (γ x)) {ε} (pos : 0 < ε) :
    ∃ r > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ r → ∀ v ≠ 0, ∀ w ≠ 0, dist (view (γ x) v w) (view (γ y) v w) ≤ ε := by
  have ball := isCompact_sphere (0 : Fin k → ℂ) 1
  have each : ContinuousOn (fun x : Λ × (Fin k → ℂ) × (Fin k → ℂ) => view (γ x.1) x.2.1 x.2.2) (K ×ˢ _root_.Metric.sphere 0 1 ×ˢ _root_.Metric.sphere 0 1) := fun x ⟨m, a, b⟩ => by
    have := tendsto_view ((h _ m).1.tendsto.comp (continuous_fst.tendsto x)) (continuous_snd.fst.tendsto x) (continuous_snd.snd.tendsto x) (h _ m).2
      (ne_zero_of_mem_unit_sphere ⟨_, a⟩) (ne_zero_of_mem_unit_sphere ⟨_, b⟩)
    simp only [Function.comp_apply] at this; exact this.mono_left nhdsWithin_le_nhds
  have := (c.prod (ball.prod ball)).uniformContinuousOn_of_continuous each
  refine (_root_.Metric.uniformContinuousOn_iff_le.1 this ε pos).imp fun r => .imp_right fun near x p y q le v a w b => ?_
  obtain ⟨⟨s, s0, a⟩, t, t0, b⟩ := And.intro (exists_unit a) (exists_unit b)
  have same (m : Mat k) : view m (s • v) (t • w) = view m v w := by
    simp only [view, star_smul, scaled t0, scaled (star_ne_zero.2 s0)]
    have := norm_pos_iff.2 s0; have := norm_pos_iff.2 t0
    simp [pairing, len_smul, mulVec_smul]; field_simp
  simpa only [same] using near (x, s • v, t • w) ⟨p, a, b⟩ (y, s • v, t • w) ⟨q, a, b⟩ (by simpa)

def IsRelativelyCompactInGL (u : J → Mat k) : Prop := ∃ K : Set (Mat k), IsCompact K ∧ (∀ m ∈ K, IsUnit m) ∧ ∀ j, u j ∈ K

theorem continuousAt_inverse (u : IsUnit m) : ContinuousAt Inv.inv m :=
  continuousAt_matrix_inv _ (Ring.inverse_eq_inv' (G₀ := ℂ) ▸ continuousAt_inv₀ ((isUnit_iff_isUnit_det _).1 u).ne_zero)

namespace IsRelativelyCompactInGL
variable {u u' : J → Mat k}

theorem const (h : IsUnit m) : IsRelativelyCompactInGL fun _ : J => m := ⟨{m}, isCompact_singleton, by simpa, fun _ => rfl⟩

theorem unit : IsRelativelyCompactInGL u → ∀ j, IsUnit (u j) | ⟨_, _, a, b⟩, j => a _ (b j)

theorem comp : IsRelativelyCompactInGL u → ∀ e : J' → J, IsRelativelyCompactInGL (u <| e ·) | ⟨K, c, a, b⟩, _ => ⟨K, c, a, fun _ => b _⟩

theorem mul : IsRelativelyCompactInGL u → IsRelativelyCompactInGL u' → IsRelativelyCompactInGL fun j => u j * u' j := fun ⟨_, c, a, b⟩ ⟨_, c', a', b'⟩ =>
  ⟨_, c.mul c', Set.forall_mem_image2.2 fun _ x _ y => (a _ x).mul (a' _ y), fun j => Set.mul_mem_mul (b j) (b' j)⟩

theorem inv : IsRelativelyCompactInGL u → IsRelativelyCompactInGL fun j => (u j)⁻¹ := fun ⟨_, c, a, b⟩ => ⟨_, c.image_of_continuousOn fun _ x => (continuousAt_inverse (a _ x)).continuousWithinAt,
  Set.forall_mem_image.2 fun _ x => isUnit_nonsing_inv_iff.2 (a _ x), fun j => ⟨_, b j, rfl⟩⟩

protected theorem star : IsRelativelyCompactInGL u → IsRelativelyCompactInGL fun j => (u j)ᴴ := fun ⟨_, c, a, b⟩ => ⟨_, c.image continuous_star, Set.forall_mem_image.2 fun _ x => (a _ x).star, fun j => ⟨_, b j, rfl⟩⟩

theorem bounded {f : Mat k → ℂ} (h : IsRelativelyCompactInGL u) (c : ∀ m, IsUnit m → ContinuousAt f m) : ∃ B, ∀ j, ‖f (u j)‖ ≤ B := let ⟨_, k, a, b⟩ := h
  (k.exists_bound_of_continuousOn fun _ x => (c _ (a _ x)).continuousWithinAt).imp fun _ l j => l _ (b j)

theorem entry (h : IsRelativelyCompactInGL u) (a b) : ∃ B, ∀ j, ‖u j a b‖ ≤ B := h.bounded (f := (· a b)) fun _ _ => (continuous_id.matrix_elem a b).continuousAt

theorem gains : IsRelativelyCompactInGL u → ∃ a > 0, ∃ b, ∀ j, ∀ w ≠ 0, gain (u j) w ∈ Set.Icc a b := fun ⟨K, c, unit, mem⟩ => by
  obtain ⟨B, le⟩ := (c.prod (isCompact_sphere (0 : Fin k → ℂ) 1)).exists_bound_of_continuousOn (f := fun x => Real.log (gain x.1 x.2)) fun x ⟨a, b⟩ => by
    replace b := ne_zero_of_mem_unit_sphere ⟨_, b⟩
    exact ((ContinuousAt.div (by unfold sqLen; fun_prop) (by unfold sqLen; fun_prop) (len_pos b).ne' :
      ContinuousAt (fun x : Mat k × _ => sqLen (x.1 *ᵥ x.2) / sqLen x.2) x).log (gain_pos (unit _ a) b).ne').continuousWithinAt
  refine ⟨_, Real.exp_pos (-B), Real.exp B, fun j w ne => ?_⟩
  obtain ⟨⟨r, n, one⟩, pos⟩ := And.intro (exists_unit ne) (gain_pos (unit _ (mem j)) ne)
  simpa [scaled n, abs_le, Real.le_log_iff_exp_le pos, Real.log_le_iff_le_exp pos] using le (u j, _) ⟨mem j, one⟩

end IsRelativelyCompactInGL

theorem eventually_segment (h : IsUnit m) : ∀ᶠ r : ℝ in cofinite, IsRelativelyCompactInGL fun t : unitInterval => (⟨r, 1⟩ : ℂ) • (1 : Mat k) + t.1 • (m - (⟨r, 1⟩ : ℂ) • 1) := by
  refine (m.finite_spectrum.image fun μ => μ.re / μ.im).eventually_cofinite_notMem.mono fun r off =>
    ⟨_, isCompact_range (by fun_prop), Set.forall_mem_range.2 fun ⟨t, _⟩ => ?_, Set.mem_range_self⟩
  obtain rfl | zero := eq_or_ne t 0
  · simp [isUnit_iff_isUnit_det, Complex.ext_iff (z := ⟨r, 1⟩)]
  obtain rfl | one := eq_or_ne t 1
  · simpa
  have ne : 1 - t⁻¹ ≠ 0 := by simpa [sub_eq_zero]
  have := (spectrum.notMem_iff (r := (1 - t⁻¹) • (⟨r, 1⟩ : ℂ))).1 fun mem => off ⟨_, mem, by simp only [Complex.smul_re, Complex.smul_im]; simp [ne]⟩
  convert this.smul (Units.mk0 (-t) (by simpa)) using 1
  simp only [Units.smul_mk0, Algebra.algebraMap_eq_smul_one, smul_assoc]
  generalize (⟨r, 1⟩ : ℂ) • (1 : Mat k) = x; match_scalars <;> field_simp <;> ring

variable {R R' : Type} [CommRing R] [CommRing R']

def speed (K L M : Matrix (Fin k) (Fin k) R) : Option (Fin k × Fin k) → R := letI T := K * M + M * L; (·.elim T.trace fun p => (T - T.trace • M) p.1 p.2)

theorem map_speed (φ : R →+* R') (K L M : Matrix (Fin k) (Fin k) R) (o) : φ (speed K L M o) = speed (K.map φ) (L.map φ) (M.map φ) o := by
  cases o <;> simp [speed, trace, mul_apply, Finset.sum_add_distrib]

theorem hasDerivAt_ray {v : ℝ → Fin k → ℂ} {t c : ℝ} (d : ∀ a, HasDerivAt (v · a) ((m *ᵥ v t) a) t) (ne : v t ≠ 0) (pos : 0 < c) (o : Option (Fin k × Fin k)) :
    HasDerivAt (fun s => o.elim (Real.log (sqLen (v s) / c) : ℂ) fun p => ray (v s) p.1 p.2) (speed m mᴴ (of (ray (v t))) o) t := by
  have n := Complex.ofReal_ne_zero.2 (len_pos ne).ne'; have := Complex.ofReal_ne_zero.2 pos.ne'
  have each (a b) : HasDerivAt (fun s => v s a * conj (v s b)) (sqLen (v t) * (m * of (ray (v t)) + of (ray (v t)) * mᴴ) a b) t :=
    ((d a).mul (d b).star).congr_deriv (by simp only [Matrix.add_apply, mul_ray, starRingEnd_apply]; field_simp)
  have sum := HasDerivAt.fun_sum (u := .univ) fun a _ => each a a
  simp only [← coe_len, ← Finset.mul_sum] at sum
  obtain _ | ⟨a, b⟩ := o
  · simp only [Option.elim, Complex.ofReal_log (div_nonneg (len_nonneg _) pos.le), Complex.ofReal_div]
    exact ((sum.div_const _).clog_real (by rw [← Complex.ofReal_div]; exact Complex.ofReal_mem_slitPlane.2 (div_pos (len_pos ne) pos))).congr_deriv (by field_simp; rfl)
  refine ((each a b).div sum n).congr_deriv ?_
  simp only [speed, Option.elim]; generalize m * _ + _ = T
  simp [trace, ray]; field_simp

open scoped Matrix.Norms.Operator in
set_option backward.isDefEq.respectTransparency false in
theorem hasDerivAt_inverse {D : Mat k} {t : ℝ} (u : IsUnit (m + t • D)) (a b) : HasDerivAt (fun s : ℝ => (m + s • D)⁻¹ a b) ((-((m + t • D)⁻¹ * D * (m + t • D)⁻¹)) a b) t := by
  simpa [Function.comp_def, ← nonsing_inv_eq_ringInverse] using! (entryLinearMap ℝ ℂ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasFDerivAt_ringInverse (𝕜 := ℝ) u.unit).comp_hasDerivAt t (((hasDerivAt_id t).smul_const D).const_add m))

def volume (m : Mat k) : ℝ := Real.log (‖m.det‖ ^ 2)

theorem hasDerivAt_volume {D : Mat k} {t : ℝ} (u : IsUnit (m + t • D)) : letI K := D * (m + t • D)⁻¹; HasDerivAt (fun s : ℝ => (volume (m + s • D) : ℂ)) (K + Kᴴ).trace t := by
  rw [isUnit_iff_isUnit_det] at u
  have e (s : ℝ) : m + s • D = (1 + (s - t : ℂ) • (D * (m + t • D)⁻¹)) * (m + t • D) := by rw [add_mul, smul_mul, nonsing_inv_mul_cancel_right _ _ u, one_mul]; module
  generalize D * (m + t • D)⁻¹ = K at e
  have d : HasDerivAt (fun s : ℝ => (m + s • D).det) (K.trace * (m + t • D).det) t := by
    generalize m + t • D = g at e
    have x := (hasDerivAt_id (t : ℂ)).sub_const (t : ℂ)
    simp only [e, det_mul, det_one_add_smul _ K]; generalize Polynomial.divX (R := ℂ) _ = p
    simpa using! ((((x.const_mul K.trace).const_add 1).add (((p.hasDerivAt _).comp _ x).mul (x.pow 2))).mul_const g.det).comp_ofReal
  have := u.ne_zero
  simpa [speed, ray, sqLen, volume, trace_fin_one, mul_apply, Complex.mul_conj', this] using
    hasDerivAt_ray (k := 1) (m := of fun _ _ => K.trace) (v := fun s _ => (m + s • D).det) (by simpa [mulVec, dotProduct] using d) (Function.ne_iff.2 ⟨0, this⟩) one_pos none

end FormsAsCovers.Summit.Height.Metric
