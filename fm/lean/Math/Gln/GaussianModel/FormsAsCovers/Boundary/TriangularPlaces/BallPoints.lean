import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.GaussianTails

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology Real
variable {n : ℕ} {c : Chain n} {O K : Set (Fin n → 𝔸)} {φ : Test (Fin n) ℝ} {a b s s' t κ κ' : ℝ} {u v : Fin n → 𝔸} {r : ℚ}

theorem Whole.mirror (w : Whole c) : Whole c.mirror := ⟨w.bwd, w.fwd⟩

theorem Keeps.mono (h : Keeps c s κ u) (l : s ≤ s') (k : κ' ≤ κ) : Keeps c s' κ' u := fun _ m b φ p e =>
  (mul_le_mul_of_nonneg_right k (integral_nonneg p)).trans (h (l.trans m) b φ p e)

theorem points_mono (c : Chain n) : Monotone (points c) := fun _ _ l _ h => Keeps.mono h l le_rfl

theorem keeps_of_stab (m : u ∈ c.fwd.stab s) (k : κ ≤ 1) : Keeps c s κ u := fun a l b φ p _ =>
  (mul_le_of_le_one_left (integral_nonneg p) k).trans (integral_translate_of_map (m a b l) φ).ge

theorem points_of_stab (m : u ∈ c.fwd.stab s) : u ∈ points c s := keeps_of_stab m (by simp [pi_nonneg])

theorem Keeps.smul (h : Keeps c s κ u) (z : r ≠ 0) : Keeps c (c.fwd.scale r s) κ (r • u) := fun a l b φ p e => by
  obtain ⟨a, rfl⟩ := (c.fwd.scale r).surjective a
  obtain ⟨b, rfl⟩ := (c.fwd.scale r).surjective b
  have := h ((c.fwd.scale r).le_iff_le.1 l) b (shrink r φ) (by simp [shrink_apply z, p]) (by simp [shrink_apply z, e])
  rw [← c.fwd.map_smul z, integral_map (continuous_const_smul r).aemeasurable (Test.continuous _).aestronglyMeasurable,
    integral_map (continuous_const_smul r).aemeasurable (Test.continuous _).aestronglyMeasurable]
  simpa only [Test.translate_apply, shrink_apply z, smul_sub] using this

theorem mem_stab_of_le (h : IsBall c.fwd.1 s) (l : a < b) (k : b ≤ s) (p : 0 < κ) (le : ∀ φ : Test (Fin n) ℝ, (∀ x, 0 ≤ φ x) → (∀ x, φ (-x) = φ x) →
    κ * ∫ x, φ x ∂c.fwd.green a b ≤ ∫ x, Test.translate u φ x ∂c.fwd.green a b) : u ∈ c.fwd.stab s := by
  by_contra no
  obtain ⟨θ, i⟩ := exists_isPositiveDefiniteBump (U := {x | x + u ∉ c.fwd.stab s})
    (((c.isClosed_stab s).isOpen_compl.preimage (continuous_add_const u)).mem_nhds (by simpa using no))
  refine ((mul_pos p (integral_green_pos c l i.nonneg (by simp [i.zero]))).trans_le (le θ i.nonneg i.even)).ne' (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_mono (c.fwd.green_mono le_rfl k) (h.1 a)] with x m
  exact not_imp_comm.1 (i.mem (x := x - u)) (by simpa using m)

theorem keeps_gap (g : Gap c.fwd.1) {z} (m : z ∈ g.H) (t) : Keeps c (g.ρ t) (exp (-(π * exp (-2 * t)) * ‖arg z‖ ^ 2)) (pt z) := fun a l b φ p e => by
  obtain k | k := le_total b a
  · simp [c.fwd.eq_zero k]
  set κ := exp (-(π * exp (-2 * t)) * ‖arg z‖ ^ 2)
  let F (s) := c.upto s (Test.translate (pt z) φ) - κ * c.upto s φ
  have iff {a b} (l : a ≤ b) : κ * ∫ x, φ x ∂c.fwd.green a b ≤ ∫ x, Test.translate (pt z) φ x ∂c.fwd.green a b ↔ F a ≤ F b := by
    simp only [← c.upto_sub l, F]; constructor <;> intro <;> linarith
  have inside {r r'} (l : t ≤ r) (k : r ≤ r') : F (g.ρ r) ≤ F (g.ρ r') := by
    refine (iff (g.mono.monotone k)).1 ((mul_le_mul_of_nonneg_right ?_ (integral_nonneg p)).trans (shift_le g m k p e))
    unfold κ; gcongr exp (-(π * exp ?_) * _); linarith
  by_cases B : b ∈ range g.ρ
  · obtain ⟨r', rfl⟩ := B
    obtain ⟨r, rfl⟩ : a ∈ range g.ρ := not_not.1 fun A => have ⟨_, x, _, _, y⟩ := exists_top g A l; (y r').not_ge (x.trans k)
    exact (iff k).2 (inside (g.mono.le_iff_le.1 l) (g.mono.le_iff_le.1 k))
  obtain ⟨σ, le, h, T, lt⟩ := exists_top g B (l.trans k)
  have late : Keeps c σ κ (pt z) := keeps_of_stab (mem_stab_of_le h (g.mono one_pos) (lt 1).le (exp_pos _) fun _ => shift_le g m zero_le_one)
    (exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity))
  by_cases A : a ∈ range g.ρ
  · obtain ⟨r, rfl⟩ := A
    have C : Continuous F := (c.continuous_upto _).sub ((c.continuous_upto _).const_mul _)
    exact (iff k).2 ((ge_of_tendsto ((C.tendsto σ).comp T) ((eventually_ge_atTop r).mono fun _ => inside (g.mono.le_iff_le.1 l))).trans
      ((iff le).1 (late le_rfl b φ p e)))
  · obtain ⟨σ', le, -, T', -⟩ := exists_top g A l
    exact late (tendsto_nhds_unique T' T ▸ le) b φ p e

theorem keeps_of_le (g : Gap c.fwd.1) {z} {L : ℝ} (m : z ∈ g.H) (l : ‖arg z‖ ≤ L * exp t) : Keeps c (g.ρ t) (exp (-(π * L ^ 2))) (pt z) := by
  refine (keeps_gap g m t).mono le_rfl (exp_le_exp.2 ?_)
  have e : exp (-2 * t) * exp t ^ 2 = 1 := by simp [← exp_nat_mul, ← exp_add]
  grw [neg_mul (π * _), l]; exact le_of_eq (by linear_combination π * L ^ 2 * e)

theorem points_gap (g : Gap c.fwd.1) {z} (m : z ∈ g.H) (l : ‖arg z‖ ≤ exp t) : pt z ∈ points c (g.ρ t) := by
  simpa [points] using keeps_of_le g m (l.trans (one_mul _).ge)

theorem exists_le_near (o : O ∈ 𝓝 0) : ∃ C > 0, ∀ {c : Chain n} {a b u}, a ≤ b → u ∈ points c a →
    .ofReal (C * (bumpMass c b - bumpMass c a)) ≤ c.fwd.green a b ((-u + ·) ⁻¹' O) := by
  obtain ⟨θ, i⟩ := exists_isPositiveDefiniteBump o
  obtain ⟨C, p, h⟩ := exists_le_integral i.nonneg (by simp [i.zero])
  refine ⟨exp (-π) * C, by positivity, fun {c a b u} l m => ?_⟩
  grw [mul_assoc, h c l, m le_rfl b θ i.nonneg i.even]
  exact integral_le_measure (fun _ _ => i.le_one _) fun x no => (not_imp_comm.1 (i.mem (x := x - u)) (neg_add_eq_sub u x ▸ no)).le

theorem exists_graph_point (o : O ∈ 𝓝 0) : ∃ L > 0, ∀ {c : Chain n} {g : Gap c.fwd.1}, g.m ≤ n + 2 → ∀ {t u}, u ∈ points c (g.ρ t) →
    ∃ z ∈ g.H, ‖arg z‖ ≤ L * exp t ∧ pt z - u ∈ O := by
  obtain ⟨K, o, s, k⟩ := local_compact_nhds o
  obtain ⟨C, p, h⟩ := exists_le_near o
  obtain ⟨L, L0, δ, δ0, core⟩ := exists_core k p
  refine ⟨L, L0, fun {c g} hm t u m => ?_⟩
  have := core hm (measurable_const_add (-u) k.measurableSet) subset_rfl (period_gap g t ▸ h (le_next g t) m)
  obtain ⟨z, a, b⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ((ENNReal.ofReal_pos.2 (mul_pos δ0 (period_gap_pos g t))).trans_le this).ne'
    (ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le g.haar.ae_mem))
  exact ⟨z, b, a.1, neg_add_eq_sub u (pt z) ▸ s a.2⟩

theorem Whole.mem_stab (w : Whole c) (h : IsBall c.fwd.1 s) (m : u ∈ points c s) : u ∈ c.fwd.stab s := c.mem_stab_of_forall_gt fun a l => by
  obtain k | ⟨g, hm, t, rfl⟩ := w.fwd a
  · exact mem_stab_of_le k l le_rfl (exp_pos _) (m le_rfl a)
  obtain ⟨σ, le, -, -, lt⟩ := exists_bot g (s := s) (fun ⟨t, e⟩ => not_ball g t (e ▸ h)) l.le
  refine g.mem_stab ((g.haar.isClosed.preimage continuous_pair).closure_subset (mem_closure_iff_nhds.2 fun W o => ?_)) t
  obtain ⟨X, x, Y, y, sub⟩ := mem_nhds_prod_iff.1 o
  obtain ⟨L, -, k⟩ := exists_graph_point ((continuous_add_const u).tendsto' 0 u (zero_add u) y)
  obtain ⟨ε, p, e⟩ := Metric.mem_nhds_iff.1 x
  obtain ⟨r, small⟩ := ((tendsto_exp_atBot.const_mul L).eventually (gt_mem_nhds ((mul_zero L).trans_lt p))).exists
  obtain ⟨z, a, b, d⟩ := k hm (points_mono c (le.trans (lt r).le) m)
  exact ⟨(arg z, pt z), sub ⟨e (mem_ball_zero_iff.2 (b.trans_lt small)), by simpa using d⟩, by rwa [mem_preimage, pair_arg (g.waste_eq a)]⟩

theorem Whole.points_eq (w : Whole c) (h : IsBall c.fwd.1 s) : points c s = c.fwd.stab s := Set.ext fun _ => ⟨w.mem_stab h, points_of_stab⟩

theorem exists_le_period (k : IsCompact K) :
    ∃ C > 0, ∀ {c : Chain n} {s}, Whole c → Disjoint (points c s) K → ∀ a, (c.fwd.green a s).real K ≤ C * period c 2 s := by
  obtain ⟨C, p, h⟩ := exists_ball_le k
  obtain ⟨D, -, d⟩ := exists_real_le' k
  refine ⟨exp ((n + 3) ^ 2) * C, by positivity, fun {c s} w no a => ?_⟩
  have := period_nonneg c 2 s
  have zero {b} (h : IsBall c.fwd.1 b) (l : b ≤ s) : c.fwd.green a b K = 0 :=
    measure_eq_zero_iff_ae_notMem.2 ((h.1 a).mono fun _ m => no.notMem_of_mem_left (points_mono c l (points_of_stab m)))
  obtain b | ⟨g, hm, t, rfl⟩ := w.fwd s
  · rw [Measure.real, zero b le_rfl, ENNReal.toReal_zero]; positivity
  have key (r) : (c.fwd.green (g.ρ r) (g.ρ t)).real K ≤ exp ((n + 3) ^ 2) * C * period c 2 (g.ρ t) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    obtain l | l := le_total t r
    · simp [c.fwd.eq_zero (g.mono.monotone l)]
    have := h hm t 0
    simp only [zero_add, preimage_id'] at this
    grw [g.green_eq l, shell_le hm k.measurableSet fun z a b => le_of_not_ge fun l => no.notMem_of_mem_left (points_gap g a l) b, this,
      ← ENNReal.ofReal_mul (exp_pos _).le, mul_assoc]
  by_cases A : ∃ r, g.ρ r ≤ a
  · exact A.elim fun r l => (ENNReal.toReal_mono k.measure_ne_top (c.fwd.green_mono l le_rfl K)).trans (key r)
  obtain ⟨σ, le, b, T, lt⟩ := exists_bot g (s := a) (t := 0) (fun ⟨r, e⟩ => A ⟨r, e.le⟩) (le_of_not_ge fun l => A ⟨0, l⟩)
  have T := (((((continuous_bumpMass c).tendsto σ).comp T).sub_const (bumpMass c σ)).const_mul D).add_const (exp ((n + 3) ^ 2) * C * period c 2 (g.ρ t))
  rw [sub_self, mul_zero, zero_add] at T
  refine ge_of_tendsto T ((eventually_le_atBot t).mono fun r l => ?_)
  rw [Measure.real, ← c.fwd.add le (lt t).le, Measure.add_apply, zero b (lt t).le, zero_add, ← c.fwd.add (lt r).le (g.mono.monotone l)]
  exact ENNReal.toReal_add_le.trans (add_le_add (d c (lt r).le) (key r))

theorem exists_sub (o : O ∈ 𝓝 0) (k : κ < 1) : ∃ r ≠ 0, ∀ {c : Chain n} {s u v}, Whole c → u ∈ points c s → v ∈ points c s →
    ∃ x, x - (u - v) ∈ O ∧ Keeps c (max s (c.fwd.scale r s)) κ x := by
  obtain ⟨W, w, half⟩ := exists_nhds_half_neg o
  obtain ⟨L, -, h⟩ := exists_graph_point w
  have T : Tendsto (fun N : ℕ => exp (-(π * (2 * L / N) ^ 2))) atTop (𝓝 1) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (2 * L)).pow 2).const_mul π).neg.rexp
  obtain ⟨N, N0, le⟩ := ((eventually_gt_atTop 0).and (T.eventually (le_mem_nhds k))).exists
  have z : (N : ℚ) ≠ 0 := by positivity
  refine ⟨N, z, fun {c s u v} w a b => ?_⟩
  obtain i | ⟨g, hm, t, rfl⟩ := w.fwd s
  · exact ⟨u - v, by simpa using mem_of_mem_nhds o, (keeps_of_stab (sub_mem (w.mem_stab i a) (w.mem_stab i b)) k.le).mono (le_max_left ..) le_rfl⟩
  obtain ⟨x, mx, lx, nx⟩ := h hm a
  obtain ⟨y, my, ly, ny⟩ := h hm b
  refine ⟨pt (x - y), by convert half _ nx _ ny using 1; rw [map_sub]; abel, .mono ?_ (le_max_right ..) le⟩
  rw [g.scale_eq z]
  refine keeps_of_le g (sub_mem mx my) ?_
  grw [map_sub, norm_sub_le, lx, ly, exp_add, Rat.cast_natCast, exp_log (by positivity)]
  exact le_of_eq (by field)

end FormsAsCovers.Boundary.Bars
