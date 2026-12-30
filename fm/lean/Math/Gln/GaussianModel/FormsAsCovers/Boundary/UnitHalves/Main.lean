import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.CutExistence

noncomputable section
namespace FormsAsCovers.Boundary
open Real MeasureTheory Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology Half
open Grand.Chain (box)
variable {n : ℕ} {w s : ℝ} {P : Type} [Divisors P] {c : P → Chain n}

theorem isCut (hn : n ≠ 0) (hw : 0 < w) : IsCut w fun c : Chain n => cutTime c w := Classical.epsilon_spec (exists_isCut hn hw)

theorem Half.dim_ne_zero (c : P → Chain n) : n ≠ 0 := (c (Divisors.nonempty P).some).dim_ne_zero

theorem lt_cutRadius (h : HasUnits c) (hw : 0 < w) {p} : s < cutRadius (c p) w ↔ (c p).Atomic s ∧ (c p).time 1 s < cutTime (c p) w :=
  have ⟨_, hr, l⟩ := (isCut (dim_ne_zero c) hw).le_stop
  lt_radiusAt hr (isGauged h p) (l _)

theorem half_nonneg (c : Chain n) {φ : Test (Fin n) ℝ} (h : ∀ x, 0 ≤ φ x) (z : φ 0 = 0) : 0 ≤ half c w φ :=
  (integral_nonneg h).trans_eq (c.upto_of_zero z _).symm

theorem tiny_half_mult [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) (a : (Fld n)ˣ) (φ) :
    Tiny c fun p => half (c p) w (multGL n a • φ) - half (c p) w φ := by
  obtain ⟨r, hr, l⟩ := (isCut (dim_ne_zero c) hw).le_stop
  simpa using! tiny_upto_mult hr (isGauged h) f (fun p => l (c p)) a⁻¹ φ

theorem tiny_half_shrink [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) {k : ℚ} (z : k ≠ 0) (φ) :
    Tiny c fun p => half (c p) w (Chain.shrink k φ) - half (c p) w φ := by
  have := tiny_half_mult h f hw (Units.mk0 (k : Fld n) (by simpa))⁻¹ φ
  rwa [map_inv, Chain.multGL_eq_scalarGL z rfl, Chain.scalarGL_smul] at this

theorem tiny_half_narrow [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) : ∃ r > 0, ∀ (D : ℕ) [NeZero D] (φ : Test (Fin n) ℝ),
    (∀ x, φ x ≠ 0 → x ∈ box (r / D) (D : ℚ)⁻¹) → Tiny c fun p => half (c p) w φ - φ 0 * cutTime (c p) w := by
  obtain ⟨r, hr, l⟩ := (isCut (dim_ne_zero c) hw).le_stop
  refine ⟨r, hr, fun D _ φ m => ?_⟩
  have z := NeZero.ne (φ.level : ℚ)
  obtain ⟨C, _, H⟩ := exists_upto_sub hr (fits_shrink (D := D) (M := φ.level) ⟨fun {x} h => (m x h).2, φ.hasLevel.periodic⟩ dvd_rfl)
  have : Tiny c fun p => half (c p) w (Chain.shrink φ.level φ) - φ 0 * cutTime (c p) w := by
    have Z := (Tiny.fibre (c := c) (NeZero.ne (D * φ.level))).mul (D * φ.level : ℕ)
    refine (((Z.add tiny_z).mul C).add (Z.mul (φ 0)).abs).of_le fun p => ?_
    have := H (isGauged h p) (sub_le_self _ (mul_nonneg (D * φ.level).cast_nonneg (fibre_nonneg (c p) (D * φ.level)))) (l (c p))
    rw [sum_eq fun a ne e => ?_, Chain.shrink_apply z, smul_zero, sub_sub_cancel] at this
    · grw [← this, ← abs_sub]; exact le_of_eq (congrArg _ (by unfold half cutRadius; ring))
    have := (m _ (Chain.shrink_apply z φ _ ▸ e)).1
    rw [real_qsmul, norm_smul, Rat.cast_natCast, norm_natCast, ← le_div_iff₀' (mod_cast φ.level_pos), div_div] at this
    linarith [stopTime_le_time hr (isGauged h p) ne (by simpa [Window.point] using this), l (c p)]
  exact (this.sub (tiny_half_shrink h f hw z φ)).congr (by simp)

theorem tiny_half_of_subset [HasField n] (h : HasUnits c) (f : ∀ p, (c p).IsFixed) (hw : 0 < w) :
    ∃ U ∈ 𝓝 (0 : Fin n → 𝔸), ∀ φ : Test (Fin n) ℝ, tsupport φ ⊆ U \ {0} → Tiny c fun p => half (c p) w φ := by
  obtain ⟨r, hr, H⟩ := tiny_half_narrow h f hw
  refine ⟨_, Chain.box_mem_nhds hr one_ne_zero, fun φ s => ?_⟩
  simpa [image_eq_zero_of_notMem_tsupport fun m => (s m).2 rfl] using H 1 φ fun x m => by simpa using (s (subset_tsupport _ m)).1

namespace Half
variable {c : Chain n} {u : Fin n → 𝔸} {a b δ : ℝ}

theorem upto_gap (m : u ∈ c.fwd.stab s) (l : s ≤ a) (f) : c.upto a (gap f 1 u) = c.G (gap f 1 u) := by
  have := c.mem_stab_iff.1 m (Test.cell f 0 (1 : ℕ)) _ l
  simp only [gap, map_sub] at this ⊢; linarith

theorem upto_mono {φ : Test (Fin n) ℝ} (h : ∀ x, 0 ≤ φ x) (l : a ≤ b) : c.upto a φ ≤ c.upto b φ :=
  sub_nonneg.1 ((integral_nonneg h).trans_eq (c.upto_sub l φ).symm)

def excess (δ : ℝ) (u : Fin n → 𝔸) : Test (Fin n) ℝ := (2 : ℝ) • gap (round _ δ) 1 u - bump (round _ δ) 1 0

theorem excess_le (hδ : 0 < δ) (m : u ∈ c.fwd.stab a) (l : a ≤ b) : c.upto b (excess δ u) ≤ c.upto a (excess δ u) := by
  simp only [excess, map_sub, map_smul, upto_gap m l, upto_gap m le_rfl]
  exact sub_le_sub_left (upto_mono ((isBump_round hδ).bump_nonneg 0) l) _

theorem exists_excess_le (n : ℕ) (K : ℝ) : ∃ C, ∀ {c : Chain n} (B : Blurred c) {δ τ t u b}, 0 < δ → spread c τ ≤ δ → B.Apart τ 1 δ 1 →
    Steady c (τ + K * c.z) u → τ ≤ t → c.radius 1 t ≤ b → c.upto b (excess δ u) ≤ c.upto (c.radius 1 t) (excess δ u) + C * c.z := by
  obtain ⟨G, _, grow⟩ := Infinity.Patch.exists_growth n
  obtain ⟨A, hA, eA⟩ : ∃ A ≥ 0, A = 2 * (π * n * exp K ^ 2) := ⟨_, by positivity, rfl⟩
  refine ⟨A * (G * (A + 1) ^ (n + n + 2)) * 2, fun {c} B δ τ t u b hδ sp ap st l lb => ?_⟩
  have p := B.z_pos
  have all (t : ℝ) : t ∈ c.times 1 := by simp [c.times_of_z_pos _ p]
  have mass (r : ℝ) (l : τ ≤ r) : c.mass 1 r (excess δ u) ≤ A * (G * (A + 1) ^ (n + n + 2)) * exp (-|r - τ| / c.z) := by
    have h := st.le 1 r (isBump_round hδ)
    have k := grow B hδ sp ap l
    have o := mass_bump_nonneg (c := c) (M := 1) (isBump_round hδ) 1 r 0
    have one := one_le_exp (div_nonneg (sub_nonneg.2 l) p.le)
    rw [show (τ + K * c.z - r) / c.z = K - (r - τ) / c.z by field_simp; ring, exp_sub] at h
    rw [excess, map_sub, map_smul, smul_eq_mul, abs_of_nonneg (sub_nonneg.2 l), neg_div, exp_neg]
    generalize exp ((r - τ) / c.z) = y, c.mass 1 r (bump (round _ δ) 1 0) = m at *
    trans (A * y⁻¹ - 1) * m
    · grw [h, div_pow, ← le_self_pow₀ one two_ne_zero, eA]; exact le_of_eq (by ring)
    obtain big | big := le_total (A + 1) y
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mul_inv_le_one_of_le₀ (by linarith) (by linarith))) o).trans (by positivity)
    · grw [sub_le_self _ zero_le_one, k, mul_right_comm, pow_le_pow_left₀ (by linarith) big]
  have early (b : ℝ) (lb : c.radius 1 t ≤ b) (a : c.Atomic b) :
      c.upto b (excess δ u) ≤ c.upto (c.radius 1 t) (excess δ u) + A * (G * (A + 1) ^ (n + n + 2)) * 2 * c.z := by
    have le := (c.time_radius (all t)).ge.trans ((c.timed 1).mono.monotoneOn (a.mono lb) a lb)
    obtain ⟨i, e⟩ := (hasTotal_peak p τ).mul (A * (G * (A + 1) ^ (n + n + 2)))
    simp only [mul_zero, zero_mul, sub_zero] at i e
    rw [← sub_le_iff_le_add', ← a.radius_time 1, ← c.integral_mass 1 (all _) le, mul_assoc _ 2, ← e]
    refine (intervalIntegral.integral_mono_on le (c.intervalIntegrable_mass 1 (all _) le _) i.intervalIntegrable fun r m => mass r (l.trans m.1)).trans ?_
    rw [intervalIntegral.integral_of_le le]
    exact setIntegral_le_integral i (.of_forall fun _ => by positivity)
  obtain ⟨a, -⟩ | ⟨e, a, core, -⟩ := c.atomic_cases
  · exact early b lb (a b)
  obtain lt | le := lt_or_ge b e
  · exact early b lb ((a b).2 lt)
  exact (excess_le hδ (core ▸ st.mem_core) le).trans (le_of_tendsto (x := 𝓝[<] e) (c.continuous_upto _).continuousWithinAt
    (mem_of_superset (Ioo_mem_nhdsLT ((a _).1 (c.atomic_radius (all t)))) fun b m => early b m.1.le ((a b).2 m.2)))

theorem radiusAt_eq {t : ℝ} (m : t ∈ c.times 1) : radiusAt c t = c.radius 1 t := by
  have i : Iio t ⊆ c.times 1 := fun r l => c.isLowerSet_times 1 (le_of_lt l) m
  rw [radiusAt, ← image_radius i]
  exact tendsto_nhds_unique (((c.strictMonoOn_radius 1).monotoneOn.mono i).tendsto_nhdsLT
    ⟨_, forall_mem_image.2 fun r l => c.radius_le_radius 1 (le_of_lt l) m⟩) (c.continuousAt_radius 1 m).continuousWithinAt

end Half

open Pointwise in
theorem exists_dirty_compact (h : HasUnits c) (hw : 0 < w) : ∃ Q ⊆ box (ι := Fin n) (2 * w) 6⁻¹, IsCompact Q ∧ 0 ∉ Q ∧ ∃ U ∈ 𝓝 (0 : Fin n → 𝔸),
    IsCompact U ∧ ∃ C Z, Tiny c Z ∧ ∀ p b, ((c p).fwd.green (cutRadius (c p) w) b).real U ≤ C * ((c p).fwd.green (cutRadius (c p) w) b).real Q + Z p := by
  have hδ : 0 < w / 4 := by positivity
  have B := isBump_round (E := Euc (Fin n)) hδ
  obtain ⟨K, low⟩ := (isCut (dim_ne_zero c) hw).stop_le
  obtain ⟨C, H⟩ := exists_excess_le n (max K (log (w / (w / 4))))
  let Q := (Window.of 6 1).point '' shell n _ w + box (w / 4) 1
  have cQ : IsCompact Q := ((isCompact_shell w).image (by unfold Window.point; fun_prop)).add (Chain.isCompact_box ..)
  refine ⟨Q, ?_, cQ, ?_, {x | 2⁻¹ ≤ bump (round _ (w / 4)) 1 0 x},
    (Test.continuous _).continuousAt.eventually (le_mem_nhds (by rw [bump_self, B.zero]; norm_num)),
    (Chain.isCompact_box (w / 4) 1).of_isClosed_subset (isClosed_le continuous_const (Test.continuous _)) fun x m =>
      sub_zero x ▸ (near_of_bump B (lt_of_lt_of_le (by simp) m).ne').symm, 4, _, (tiny_z.mul (2 * C)).abs, fun p b => ?_⟩
  · rintro _ ⟨_, ⟨x, m, rfl⟩, y, k, rfl⟩
    refine ⟨?_, by simpa using! add_mem (Window.inCell_lift x.2).mem (one_le_lattice (by simp) k.2)⟩
    grw [map_add, norm_add_le, k.1, Window.point, real_vec, norm_le_of_shell m]; linarith
  · rintro ⟨_, ⟨x, m, rfl⟩, y, k, e⟩
    obtain rfl := eq_neg_of_add_eq_zero_right e
    exact not_within_of_shell (δ := w / 4) m (by linarith) ⟨(Window.inCell_lift _).unique (Window.inCell_zero.2 (by simpa [Window.point] using k.2)),
      by simpa [Window.point] using k.1⟩
  obtain le | le := le_total b (cutRadius (c p) w)
  · simp only [(c p).fwd.eq_zero le, measureReal_zero_apply]; positivity
  obtain ⟨x, m, e⟩ := (atomsOf (c p) 6).exists_entered (by simp) hw
  rw [stop_atomsOf] at e
  obtain ⟨u, r, i, key⟩ : ∃ u, real u = x.1 ∧ Window.InCell _ (finite u) x.2 ∧
      (c p).upto b (excess (w / 4) u) ≤ (c p).upto (cutRadius (c p) w) (excess (w / 4) u) + C * (c p).z := by
    obtain s | z := z_cases (c p)
    · obtain ⟨y, i, g⟩ : x ∈ (c p).atoms _ (stopTime (c p) w) := by
        obtain ⟨-, l⟩ | ⟨-, m⟩ | - := e
        exacts [(Atoms.addr_mem_atoms _ s).2 fun _ => l, m, by simpa [blur_of_sharp s] using! zero_mem _]
      refine ⟨vec x.1 y, rfl, i, (excess_le hδ ?_ le).trans (by simp [s])⟩
      by_cases a : (c p).Atomic (cutRadius (c p) w)
      · exact a.group_time 1 ▸ (c p).group_mono 1 (le_trans (by simpa [s] using low (c p))
          (not_lt.1 fun l => ((lt_cutRadius h hw).2 ⟨a, l⟩).false)) g
      · exact (c p).mem_core.1 ((c p).group_le_core _ _ g) _ a
    obtain ⟨L⟩ := (atomsOf (c p) 6).nonempty_lift z
    obtain ⟨u, r, i, st⟩ : ∃ u, real u = x.1 ∧ Window.InCell _ (finite u) x.2 ∧ Steady (c p) (stopTime (c p) w) u := by
      obtain ⟨ne, l⟩ | ⟨s, -⟩ | l := e
      · exact ⟨_, L.real_eq _, L.inCell _, L.steady_atom (by simpa [L.size_emb ne, div_le_iff₀ z])⟩
      · exact (z.ne' s).elim
      · exact ⟨_, real_vec .., Window.inCell_zero.2 (zero_mem _), L.steady_axis l⟩
    have T : stopTime (c p) w - max K (log (w / (w / 4))) * (c p).z ≤ cap (c p) (w / 4) (stopTime (c p) w) := by
      grw [← le_max_right, mul_comm]; exact stopTime_sub_le_cap hδ (by linarith)
    rw [cutRadius, radiusAt_eq (by simp [(c p).times_of_z_pos _ z])] at le ⊢
    exact ⟨u, r, i, H L.toBlurred hδ ((le_cap hδ).1 T).2
      (by simpa using L.apart (((le_stopTime hw 6).1 ((le_cap hδ).1 T).1).2.2.mono le_rfl (by linarith)) one_ne_zero) (by simpa)
      (by grw [← le_max_left]; exact low _) le⟩
  refine le_trans ?_ (add_le_add le_rfl (le_abs_self _))
  have a := mul_meas_ge_le_integral_of_nonneg (.of_forall (B.bump_nonneg (M := 1) 0)) ((c p).fwd.integrable _ (cutRadius (c p) w) b) 2⁻¹
  have d : ∫ y, bump (round _ (w / 4)) 1 u y ∂(c p).fwd.green (cutRadius (c p) w) b ≤ ((c p).fwd.green (cutRadius (c p) w) b).real Q := by
    rw [← integral_indicator_one cQ.measurableSet]
    refine integral_mono ((c p).fwd.integrable ..) ((integrableOn_const cQ.measure_lt_top.ne).integrable_indicator cQ.measurableSet)
      (le_indicator (fun y _ => (le_abs_self _).trans ((B.lives 1 u).abs_le y)) fun y o => le_of_eq (not_imp_comm.1 (fun z => ?_) o))
    obtain ⟨f, near⟩ := near_of_bump B z
    exact ⟨_, ⟨x, m, rfl⟩, y - Window.point _ x, ⟨by simpa [r, Window.point] using near, by simpa using! add_mem f (lattice_le_one i)⟩, by simp⟩
  rw [← (c p).upto_sub le] at a d
  simp only [excess, gap_eq, map_sub, map_smul, smul_eq_mul] at key
  linarith

theorem exists_dirty (h : HasUnits c) (hw : 0 < w) : ∃ Q ⊆ box (ι := Fin n) (2 * w) 6⁻¹, IsCompact Q ∧ 0 ∉ Q ∧ ∃ U ∈ 𝓝 (0 : Fin n → 𝔸),
    ∃ C Z, Tiny c Z ∧ ∀ p b, ((c p).fwd.green (cutRadius (c p) w) b).real U ≤ C * ((c p).fwd.green (cutRadius (c p) w) b).real Q + Z p :=
  have ⟨Q, s, k, z, U, o, _, H⟩ := exists_dirty_compact h hw
  ⟨Q, s, k, z, U, o, H⟩

end FormsAsCovers.Boundary
