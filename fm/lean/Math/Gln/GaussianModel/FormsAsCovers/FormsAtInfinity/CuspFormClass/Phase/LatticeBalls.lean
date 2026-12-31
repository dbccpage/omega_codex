import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.SmallCharts
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.BallRealPoints

namespace FormsAsCovers.Infinity.Phase
open Grand Grand.𝔸 Grand.Chain Grand.Limit FormsAsCovers.Graph FormsAsCovers.Tube Filter Topology Set Real
open FormsAsCovers.Tests.Flat (IsUnits Clear pts Label std frame arrive comb)
open FormsAsCovers.Graph.Horoball (move)
open scoped Matrix
variable {n : ℕ} {b t : ℝ}

noncomputable def dil (n : ℕ) (t : ℝ) : GL (Fin n) ℝ := Matrix.GeneralLinearGroup.scalar _ (.mk0 (exp t) (exp_ne_zero t))

noncomputable abbrev stretch (n : ℕ) (t : ℝ) : GL (Fin n) 𝔸 := join (dil n t) 1

@[simp] theorem val_dil : (dil n t).1 = exp t • 1 := (Matrix.smul_one_eq_diagonal _).symm

theorem dil_neg : dil n (-t) = (dil n t)⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (by simp [smul_smul, ← exp_add]))

theorem stretch_neg : stretch n (-t) = (stretch n t)⁻¹ := by rw [stretch, dil_neg, Horoball.join_inv]

theorem stretch_eq : stretch n t = Matrix.GeneralLinearGroup.scalar _ (idele (.mk0 (exp t) (exp_ne_zero t)) 1) := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  change ((Matrix.diagonal (fun _ => exp t) i j, ((1 : Matrix _ _ Zhat) i j : 𝔸f)) : 𝔸) = Matrix.diagonal (fun _ => (idele _ 1).1) i j
  by_cases e : i = j <;> simp [e, val_idele, Matrix.one_apply]

theorem stretch_comm (g : GL (Fin n) 𝔸) : stretch n t * g = g * stretch n t := by
  rw [stretch_eq]; exact Units.ext (Matrix.scalar_commute _ (Commute.all _) g.1)

theorem absDet_stretch : absDet (stretch n t) = exp t ^ n := by simp [Horoball.absDet_join]

theorem dual_stretch : dualGL (stretch n t) = (stretch n t)⁻¹ := by
  rw [Horoball.join_dual, Horoball.join_inv]; congr 1
  exact Units.ext (show (dil n t)⁻¹.1ᵀ = _ by simp only [← dil_neg]; simp)

section
variable {c : Chain n}

theorem stop_notMem (s : Stays c) (no : ∀ N ≠ 0, c.zp N = 0) : stop c ∉ c.times 1 := fun T => by
  have div {N : ℕ} (o : N ≠ 0) {t x} (T : t ∈ c.times 1) (m : x ∈ c.group 1 t) : (N : ℚ)⁻¹ • x ∈ c.group 1 t := by
    obtain ⟨r, R, rfl⟩ := T
    obtain ⟨r', k⟩ := (s.fixes o).exists_next R
    refine c.group_mono 1 (by simpa [no N o] using (s.fixes o).time_le (isInt_nat o) s.sharp k R) ?_
    rwa [(k.atomic'.2 R).group_time 1, k.mem, natScalarGL, scalarGL_mulVec, smul_inv_smul₀ (by simpa), ← Atomic.group_time 1 R]
  have inside {N : ℕ} (o : N ≠ 0) {x} (m : x ∈ c.group 1 (stop c)) (w : x ∈ box 0 (1 : ℕ)) : x ∈ box 0 (N * 1 : ℕ) := by
    have : NeZero N := ⟨o⟩
    rw [c.group_of_mem T] at m
    obtain ⟨b, l, B⟩ := (c.atomic_radius T).exists_gt
    have sharp := c.beginsSharp s.sharp
    have sub : (box 0 (N * 1 : ℕ) : Set (Fin n → 𝔸)) ⊆ box 0 (1 : ℕ) := fun y k => by
      rw [mem_box_zero] at k ⊢
      exact ⟨k.1, by simpa using (isInt_nat o).le ((mem_adelicLattice_natGL_iff o).2 (by simpa using k.2))⟩
    have time {r} (R : c.Atomic r) : c.time (N * 1) r = c.time 1 r := by
      have e := (c.carries_scale (NeZero.ne (N : ℚ))).time_eq (preimage_zeroAtom 1 _) R
      rw [scalarGL_smul] at e
      change _ + c.anomaly N = _ at e
      rw [anomaly_eq s.sharp o, no N o, add_zero] at e
      exact ((latticeParameter_box_zero s.sharp _).le (latticeParameter_box_zero s.sharp 1) R fun _ _ k => sub k).antisymm
        (e.ge.trans ((sharp.timed _).mono.monotoneOn (R.mono (sharp.scale_le R o)) R (sharp.scale_le R o)))
    have eq := sharp.time_sub (N * 1) B l.le
    rw [time B, time (B.mono l.le), sharp.time_sub 1 B l.le, MeasureTheory.measureReal_eq_measureReal_iff (isCompact_box ..).measure_ne_top
      (isCompact_box ..).measure_ne_top] at eq
    have k := (MeasureTheory.ae_eq_of_subset_of_measure_ge sub eq.le (isCompact_box ..).nullMeasurableSet (isCompact_box ..).measure_ne_top).mem_iff
    obtain ⟨y, a, p⟩ := MeasureTheory.Measure.exists_mem_of_measure_ne_zero_of_ae (sharp.box_ne_zero B l (NeZero.ne ((N * 1 : ℕ) : ℚ)))
      (MeasureTheory.ae_restrict_of_ae (MeasureTheory.ae_of_ae_map (measurable_const_add x).aemeasurable ((m _ b le_rfl).symm ▸ k)))
    have b := sub a
    simp only [mem_box_zero, map_add] at a b p w ⊢
    exact ⟨w.1, (add_mem_cancel_right a.2).1 (p.2 ⟨by rw [w.1, a.1, add_zero], add_mem w.2 b.2⟩).2⟩
  have bound {x} (m : x ∈ c.group 1 (stop c)) (r : real x = 0) : finite x ∈ lattice (Fin n) 1 := by
    obtain ⟨D, o, i⟩ := (divisible_ne_zero.and (eventually_mem_lattice (finite x))).exists
    have := inside o (nsmul_mem m D) (mem_box_zero.2 ⟨by rw [map_nsmul, r, nsmul_zero], by
      rw [← Nat.cast_smul_eq_nsmul ℚ, map_smul]; simpa [o] using smul_mem_lattice (D : ℚ) i⟩)
    rw [← mulVec_mem_adelicLattice_iff (g := natScalarGL o), mem_adelicLattice_natGL_iff, natScalarGL, scalarGL_mulVec, Nat.cast_smul_eq_nsmul]
    simpa only [mul_one] using (mem_box_zero.1 this).2
  refine (s.lt_stop T fun u m => ?_).false
  obtain ⟨N, ne, k⟩ : ∃ N : ℕ, N ≠ 0 ∧ N • u ∈ grid n := by
    let f (j : ℕ) : Fin n → ℝ := (j • u - ι fun i => ⌊j * u i⌋).ofLp
    obtain ⟨i, j, l, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (f := f) (t := Icc 0 1 ∩ Horoball.ball c _) (ht := Horoball.finite_ball (c.atomic_radius T) isCompact_Icc) fun j => by
      exact ⟨⟨fun i => by simp [f], fun i => by simp [f, (Int.fract_lt_one _).le]⟩, (Horoball.mem_points (c.atomic_radius T)).1 <| by
        rw [c.time_radius T]; exact sub_mem (nsmul_mem m j) (s.grid_le_iff.2 s.start_lt.le (ι_mem _))⟩
    refine ⟨j - i, by omega, ?_⟩
    rw [sub_nsmul _ l.le, ← sub_eq_add_neg, sub_eq_sub_iff_sub_eq_sub.1 (WithLp.ofLp_injective 2 e.symm)]
    exact sub_mem (ι_mem _) (ι_mem _)
  obtain ⟨⟨y, hy, ry, -⟩, x, hx, rfl, int⟩ := And.intro (s.start_mem.2.ge k) m
  replace hy := div ne s.start_mem.1 hy
  replace ry : real ((N : ℚ)⁻¹ • y) = real x := by rw [map_smul, ry, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (by simpa)]
  have := bound (sub_mem hx (c.group_mono 1 s.start_lt.le hy)) (by rw [map_sub, ry, sub_self])
  rw [map_sub] at this
  exact s.start_mem.2.le ⟨_, hy, ry, by simpa only [sub_sub_cancel] using sub_mem int this⟩

structure Ends (c : Chain n) (b : ℝ) : Prop where
  sharp : c.z = 0
  clear : Clear c (Metric.ball 0 2⁻¹) b
  out : b ∉ c.times 1

theorem Ends.smul (h : Ends c b) (pos : 0 ≤ t) : Ends (stretch n t • c) (b - c.G ((stretch n t)⁻¹ • origin n)) := by
  refine ⟨by simpa using h.sharp, fun a l => ?_, by simpa only [mem_times_smul, sub_add_cancel] using h.out⟩
  obtain ⟨T, k⟩ := h.clear _ (lt_sub_iff_add_lt.1 l)
  refine ⟨(mem_times_smul ..).2 T, fun v m small => (smul_eq_zero_iff_right (inv_ne_zero (exp_ne_zero t))).1 (k _ ?_ ?_)⟩
  · refine (points_smul (dil n t) 1).1 ?_
    convert show WithLp.toLp 2 v ∈ points _ a from m
    simp [Matrix.smul_mulVec, smul_smul]
  · exact (balanced_ball_zero (𝕜 := ℝ)).smul_mem (by simpa using inv_le_one_of_one_le₀ (one_le_exp pos)) small

theorem Ends.ends_inv_smul_mirror {g : GL (Fin n) 𝔸} (h : Ends ((dualGL g)⁻¹ • c.mirror) b) : Ends (g⁻¹ • c).mirror (absDet g * b) := by
  have q := absDet_pos g
  have z : (g⁻¹ • c).mirror.z = 0 := by simpa using h.sharp
  have stab (r) := Tube.mirror_stab (c := c) (g := g⁻¹) (r := r)
  have green (a b) := mirror_green (c := c) (g := g⁻¹) (a := a) (b := b)
  have upto (a b φ) : (g⁻¹ • c).mirror.upto b φ - (g⁻¹ • c).mirror.upto a φ =
      absDet g * (((dualGL g)⁻¹ • c.mirror).upto b φ - ((dualGL g)⁻¹ • c.mirror).upto a φ) := by simp [mirror_upto, upto_smul]
  rw [inv_inv] at green
  rw [map_inv] at stab green
  generalize (g⁻¹ • c).mirror = X at *
  generalize (dualGL g)⁻¹ • c.mirror = Y at *
  have atomic {r} : X.Atomic r ↔ Y.Atomic r := by rw [Atomic, Atomic, stab]
  have top (c : Chain n) := c.tendsto_upto_atTop (integral_origin c.dim_ne_zero)
  replace upto (a) : X.upto a (origin n) = absDet g * Y.upto a (origin n) := by
    simpa using tendsto_nhds_unique (((top X).sub_const _).congr (upto a · _)) (((top Y).sub_const _).const_mul _)
  have time {r} (R : Y.Atomic r) : X.time 1 r = absDet g * Y.time 1 r := by
    refine sub_eq_zero.1 ((tendsto_const_nhds_iff.1 (((latticeParameter_box_zero z 1).tendsto.sub ((latticeParameter_box_zero h.sharp 1).tendsto.const_mul (absDet g))).congr' ?_)).trans (by simp))
    filter_upwards [eventually_le_atBot r] with a l
    have := (latticeParameter_box_zero z 1).sub (atomic.2 R) l
    rw [green, MeasureTheory.measureReal_ennreal_smul_apply, ENNReal.toReal_ofReal q.le, ← (latticeParameter_box_zero h.sharp 1).sub R l] at this
    linarith [upto a]
  refine ⟨z, fun t l => ?_, fun ⟨r, R, e⟩ => h.out ⟨r, atomic.1 R, mul_left_cancel₀ q.ne' ((time (atomic.1 R)).symm.trans e)⟩⟩
  obtain ⟨t, rfl⟩ := mul_left_surjective₀ q.ne' t
  obtain ⟨⟨r, R : Y.Atomic r, rfl⟩, k⟩ := h.clear t (lt_of_mul_lt_mul_left l q.le)
  have e : pts X (X.time 1 r) = pts Y (Y.time 1 r) := by simp only [pts, points, R.group_time 1, (atomic.2 R).group_time 1, stab]
  beta_reduce
  rw [← time R, e]
  exact ⟨(atomic.2 R).time_mem 1, k⟩

end

def columns (h : GL (Fin n) ℝ) : Label n := fun i j => h.1 j i

theorem seen_columns (c : Chain n) (h) : Tests.Flat.seen c (columns h) = move c h := by
  rw [Tests.Flat.seen, show frame (columns h) = h from (dite_eq_left h.isUnit).trans (Units.ext rfl)]

theorem eventually_columns {ε : ℝ} (pos : 0 < ε) : ∀ᶠ h : GL (Fin n) ℝ in 𝓝 1, dist (columns h) std < ε :=
  Metric.tendsto_nhds.1 (Continuous.tendsto' (f := columns) Units.continuous_val.matrix_transpose 1 std
    (by ext; simp [columns, std, Matrix.one_apply, Pi.single_apply])) ε pos

variable {P : Type} [Divisors P] {c : P → Chain n} (U : IsUnits c)
include U

theorem exists_depth {N : Set (GL (Fin n) ℝ)} (m : N ∈ 𝓝 1) : ∃ (A : P → ℝ) (g : P → Label n) (ε : ℝ), IsDivisor A ∧ Graph.IsLabel (fun p => (c p).z) A g ∧
    (∀ p, (c p).z = 0 → 0 < A p → ∃ h ∈ N, Stays (move (c p) h) ∧ A p ≤ duration (move (c p) h) ∧ (dist (g p) std < ε → A p = duration (move (c p) h))) ∧
      ∀ᶠ h in 𝓝 1, ∀ p, Stays (move (c p) h) → 0 < A p ∧ dist (g p) std < ε := by
  obtain ⟨δ, pδ, mem⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Tests.Flat.tendsto_frame.eventually m)
  obtain ⟨ε, ⟨A, g, div, near, le, central⟩, pε, l₁, l₂, l₃⟩ := (U.exists_patch.and <| eventually_mem_nhdsWithin.and <| (Tests.Flat.eventually_small 2 pδ).and <|
    (Tests.Flat.eventually_small 2 (r := 16⁻¹)).and (Tests.Flat.eventually_small (n * 2) (r := 8⁻¹))).exists
  refine ⟨A, g, ε, div, fun u M ⟨_, dom⟩ l => ?_, fun p z pos => ⟨_, mem ((near.dist_le ⟨z, pos⟩).trans l₁), near.stays ⟨z, pos⟩, le p z pos,
    fun d => (central p _ d.le (near.stays ⟨z, pos⟩)).2⟩, (eventually_columns pε).mono fun h d p s => ?_⟩
  · refine (Tests.Flat.exists_weighs (Z := {p | (c p).z = 0}) (fun _ => U) (x := std) (g := g) (C := |M|) (fun i => by simp) dom
      (fun p z _ => z) fun p z ne => ?_).imp fun _ => .imp_right fun k f K a b => (k K f a b).imp fun _ => .imp_right fun e _ z => (e z).symm
    have m : (c p).z = 0 ∧ 0 < A p := ⟨z, not_le.1 fun k => ne (by simpa [k] using l p)⟩
    have d : n * dist (g p) std ≤ 8⁻¹ := by grw [near.dist_le m, ← mul_assoc, l₃]
    obtain ⟨a, spans, -⟩ := Tests.Flat.exists_spans (near.stays m) d
    refine ⟨(near.dist_le m).trans l₂, fun i => ?_⟩
    obtain ⟨lone, early⟩ := (spans 1).lone z le_rfl d (Finset.mem_univ i)
    exact ⟨_, lone, (l p).trans (mul_le_mul (le_abs_self M) ((max_eq_left m.2.le).trans_le (by linarith [le p z m.2])) (le_max_right ..) (abs_nonneg _))⟩
  · rw [← seen_columns] at s
    obtain ⟨e, a⟩ := central p _ d.le s
    exact ⟨a ▸ s.duration_pos, e ▸ d⟩

theorem exists_half {I : Type} [Finite I] {e : I → Fin n → ℤ} (ne : ∀ i, e i ≠ 0) : ∃ (X : P → ℝ) (S : Set P) (y : I → P → ℝ), IsConvex (fun p => -X p) ∧
    (∀ i, FlatOn S (y i)) ∧ (∀ {p b}, Ends (c p) b → X p = b) ∧ ∀ᶠ h in 𝓝 1, ∀ p, Stays (move (c p) h) → (∀ N ≠ 0, (c p).zp N = 0) →
      Ends (c p) (X p) ∧ p ∈ S ∧ ∀ i, y i p = duration (move (c p) h) + -X p + age (move (c p) h) (e i) := by
  obtain ⟨X, convex, S, -, tiny⟩ := U.exists_tiny (Metric.ball_mem_nhds 0 (show (0 : ℝ) < 2⁻¹ by simp))
  have eq {p b} (h : Ends (c p) b) : X p = b := (not_lt.1 fun l => h.out ((tiny p h.sharp).1 b l).1).antisymm ((tiny p h.sharp).2 b h.clear)
  obtain ⟨δ, pδ, flat⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun i => U.flat_arrive (ne i))).exists
  obtain ⟨ε, ⟨A, g, -, near, -, central⟩, pε, l₁, l₂⟩ := (U.exists_patch.and <| eventually_mem_nhdsWithin.and <| (Tests.Flat.eventually_small 2 pδ).and
    (Tests.Flat.eventually_small n (r := 8⁻¹))).exists
  refine ⟨X, {p | (c p).z = 0 ∧ 0 < A p}, _, convex, fun i => (GraphBandOrders.flatOn_of (flat i _ g ⟨fun m => (near.dist_le m).trans l₁, near.stays⟩)).neg, eq,
    (eventually_columns pε).mono fun h d p => ?_⟩
  rw [← seen_columns]
  generalize columns h = h at d
  intro s no
  obtain ⟨rfl, dur⟩ := central p h d.le s
  replace d : n * dist (g p) std ≤ 8⁻¹ := by grw [d, l₂]
  have z : (c p).z = 0 := by simpa [Tests.Flat.seen] using s.sharp
  obtain ⟨a, spans, enter⟩ := Tests.Flat.exists_spans s d
  have ends : Ends (c p) (a + duration (Tests.Flat.seen (c p) (g p))) := by
    refine ⟨z, (spans 1).clear le_rfl d, fun T => stop_notMem s (by simpa [Tests.Flat.seen] using no) ?_⟩
    obtain ⟨⟨r, shift⟩, i, zero⟩ := And.intro (Tests.Flat.exists_shift (c p) d) (Tests.Flat.exists_age s)
    have := (s.mem_points (v := Pi.single i 1) (by simp)).1 (((shift (a - r)).2 (Tests.Flat.int (Pi.single i 1))).2 (by simpa using (spans 1).mem (Finset.mem_univ i)))
    exact (shift _).1.2 ((c p).isLowerSet_times 1 (by unfold duration; linarith) T)
  exact ⟨eq ends ▸ ends, ⟨z, dur ▸ s.duration_pos⟩, fun i => by rw [eq ends, enter _ (ne i)]; ring⟩

end FormsAsCovers.Infinity.Phase
