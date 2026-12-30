import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.IdeleImageAtoms
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.ArrivalTimes
import Gln.GaussianModel.AllRanks.Limit.PlaceSymmetries

noncomputable section

namespace Grand.Series.Twist
open Filter Topology 𝔸 Set Chain Tube Limit Label
open Matrix hiding vec

section
variable {P X : Type} [Divisors P] [PseudoMetricSpace X] {g g' : P → X} {S S' : Set P} {v : P → ℝ} {K : Set X}

theorem trivial_of_local (k : IsCompact K) (m : ∀ p ∈ S, g p ∈ K) (h : ∀ y ∈ K, ∃ O ∈ 𝓝 y, Trivial g (S ∩ g ⁻¹' O) v) : Trivial g S v := by
  have : ∀ᶠ C in atTop, ∀ a ∈ S, g a ∈ K → ∀ δ > 0, ∃ U ∈ units P, SizeLE U C ∧
      ∀ p ∈ S, dist (g p) (g a) ≤ δ → dist (g p) (g a) ≤ C⁻¹ → |v p - U p| ≤ C * δ * majorant p := by
    refine k.induction_on (by simp) (fun _ _ s h => h.mono fun _ h a u v => h a u (s v))
      (fun _ _ h h' => (h.and h').mono fun _ h a u v => v.elim (h.1 a u) (h.2 a u)) fun y m => ?_
    obtain ⟨O, o, A, h⟩ := h y m
    obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.1 o
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y (half_pos pos)), ?_⟩
    filter_upwards [eventually_ge_atTop A, tendsto_inv_atTop_zero.eventually_lt_const (half_pos pos)] with C l small a u (near : dist _ _ < _) δ hδ
    refine (h a ⟨u, sub (near.trans (half_lt_self pos))⟩ δ hδ).imp fun U h => ⟨h.1, h.2.1.mono l, fun p w d d' => ?_⟩
    have := majorant_pos p
    exact (h.2.2 p ⟨w, sub (Metric.mem_ball.2 (by linarith [dist_triangle (g p) (g a) y]))⟩ d).trans (by gcongr)
  obtain ⟨C, h, o⟩ := (this.and (eventually_ge_atTop 1)).exists
  refine ⟨3 * C * C, fun a u δ hδ => (h a u (m a u) δ hδ).imp fun U k => ⟨k.1, k.2.1.mono (by nlinarith), fun p w d => ?_⟩⟩
  have := majorant_pos p
  rcases le_total (dist (g p) (g a)) C⁻¹ with l | l
  · exact (k.2.2 p w d l).trans (by gcongr ?_ * _ * _; nlinarith)
  obtain ⟨V, -, s, b⟩ := h p w (m p w) 1 one_pos
  linarith [b p w (by simp) (by rw [dist_self]; positivity), s.abs_le p, k.2.1.abs_le p, abs_sub_abs_le_abs_sub (v p) (V p), abs_sub (v p) (U p),
    mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by positivity)).1 (l.trans d)) (by positivity : 0 ≤ C * majorant p)]

theorem trivial_comp (h : Trivial g' S' v) {f : P → P} (s : IsSymmetry f) (u : ∀ U ∈ units P, (fun p => U (f p)) ∈ units P) {A} {L : X → X} (l : LipschitzWith A L)
    (e : ∀ p ∈ S, f p ∈ S' ∧ g' (f p) = L (g p)) : Trivial g S fun p => v (f p) := by
  obtain ⟨C, h⟩ := h
  obtain ⟨B, pos, le⟩ := s.exists_le
  refine ⟨B * C * (A + 1), fun a m δ hδ => ?_⟩
  obtain ⟨U, mem, size, near⟩ := h _ (e a m).1 ((A + 1) * δ) (by positivity)
  have := size.nonneg
  refine ⟨_, u U mem, (size.comp le).mono (le_mul_of_one_le_right (by positivity) (by simp)), fun p k d => ?_⟩
  grw [near _ (e p k).1 (by rw [(e p k).2, (e a m).2]; exact (l.dist_le_mul ..).trans (by gcongr; simp)), le p]
  exact le_of_eq (by ring)

end

variable {n M M' : ℕ} {c : Chain n} {t : ℝ} {j : ℤ}

def toCols (N : Window) : Coord n →L[ℝ] Fin n → Euc (Fin n) := LinearMap.toContinuousLinearMap
  ⟨⟨fun x j => WithLp.toLp 2 fun i => (N.den : ℝ)⁻¹ * x.g i j, fun _ _ => by ext; simp [mul_add]⟩, fun _ _ => by ext; simp [mul_left_comm]⟩

def ofCols (N : Window) : (Fin n → Euc (Fin n)) →L[ℝ] Coord n := LinearMap.toContinuousLinearMap
  ⟨⟨fun y => .mk (of fun i j => N.den * y j i) 0 0, fun _ _ => by ext <;> simp [mul_add]⟩, fun _ _ => by ext <;> simp [mul_left_comm]⟩

theorem ofCols_cols {N} (U : Chart n N) (c) : ofCols N (cols U c) = U.point c :=
  congrArg (Coord.mk · 0 0) (Matrix.ext fun _ _ => mul_inv_cancel_left₀ (den_pos N).ne' _)

theorem Inside.of_free [NeZero M] [NeZero M'] {g : GL (Fin n) 𝔸} (h : Inside M M' g) {H : AddSubgroup (Fin n → 𝔸)} (f : Free ((Window.sym M').image H)) {u : Fin n → 𝔸}
    (m : u ∈ H) (r : real u = 0) : (finiteGL g).1 *ᵥ finite u ∈ lattice _ M ↔ finite u ∈ lattice _ M' := by
  refine ⟨fun i => ?_, h.lower⟩
  have l : finite u ∈ lattice _ (M' : ℚ)⁻¹ := h.upper (one_le_lattice (NeZero.ne M) (lattice_le_one (N := M) i))
  obtain ⟨b, k⟩ := ((Window.sym M').exists_inCell (y := finite u)).2 l
  have e : (real u, b) = 0 := f (real u, b) (Window.mem_image.2 ⟨finite u, k, by rwa [vec_real_finite]⟩) r
  rw [(Prod.mk_eq_zero.1 e).2] at k
  exact (Window.inCell_zero (N := .sym M')).1 k

namespace Twister
variable [HasField n] [NeZero M] [NeZero M'] (T : Twister n) {U : Chart n (.sym M)} {V : Chart n (.sym M')} {φ : Test (Fin n) ℝ}
  {W : AtomicBall n (.sym M') → ℝ} {F : AtomicBall n (.sym M) → ℝ}

def slope (U : Chart n (.sym M)) (φ : Test (Fin n) ℝ) (c : Chain n) : ℝ := (T.A • c).mass M (U.enter c - T.lag c) φ

def rest (U : Chart n (.sym M)) (φ : Test (Fin n) ℝ) (c : Chain n) : ℝ := (T.A • c).before M (U.enter c - T.lag c) φ - T.slope U φ c * (U.enter c - T.lag c)

structure Twists (W : AtomicBall n (.sym M') → ℝ) (χ : AtomicBall n (.sym M) → ℝ) (c : Chain n) : Prop where
  zero : W 0 = χ 0
  eq : ∀ t ∈ c.times M', W (c.ball _ t) = χ (c.ball _ (T.time M M' c t))

variable {T}

omit [NeZero M] in
theorem omega_origin {N} (U : Chart n N) : U.ω 0 = 0 := U.datum.sum_of_rank _ (by simpa using (HasField.pos n).ne)

theorem Twists.half_blurred (w : T.Twists W (exactCut (.sym M) j 0) c) (s : 0 < c.z) (φ) : half W φ c = half (exactCut (.sym M') j 0) φ c :=
  total_congr (by simp only [w.zero, exactCut_origin c.dim_ne_zero]) fun t m => by rw [w.eq t m, time_blurred s, exactCut_level s (.sym M') (.sym M)]

theorem Twists.step_blurred (w : T.Twists W (U.step j (j + 1)) c) (s : 0 < c.z) (sh : V.IsSheet U) (m : c ∈ V.patch) (φ) : half W φ c = half (V.step j (j + 1)) φ c := by
  refine total_congr (by simp only [w.zero, Chart.step, omega_origin, zero_mul]) fun t k => ?_
  suffices U.ω (c.ball _ t) = V.ω (c.ball _ t) by simp only [w.eq t k, time_blurred s, Chart.step, this, exactCut_level s (.sym M') (.sym M)]
  by_cases h : ∃ x, V.Meets c t x
  · rw [h.choose_spec.ω_eq, (sh.meets h.choose_spec).ω_eq, sh.box]
  · rw [not_not.1 (mt (Chart.exists_meets k) h)]
    exact not_not.1 (mt (Chart.exists_meets (mem_times_of_pos s ..)) (by simpa only [sh.meets_iff m s] using h))

theorem Twists.step_away (w : T.Twists W (U.step j (j + 1)) c) (f : c.IsFixed) (m : c ∉ U.patch) (φ) : half W φ c = 0 := by
  refine (total_congr (W' := 0) (by simp [w.zero, Chart.step, omega_origin]) fun t k => ?_).trans (by simp [total])
  simp [w.eq t k, Chart.step, not_not.1 (mt (Chart.exists_meets (U := U) (time_mem (T := T) f k)) fun h => m ⟨_, h⟩)]

variable (d : fieldLevel n ∣ M) (l : φ.level ∣ M)
include d l

variable (T) in
theorem mass_eq (f : c.IsFixed) (s : U.IsSharp c) (m : t + T.lag c ∈ Ico (U.enter c) (U.leave c)) : (T.A • c).mass M t φ = T.slope U φ c := by
  obtain ⟨_, _, e⟩ := T.exists_datum U d
  have eq {t} (m) := (Chain.mass_eq_ball _ (.sym M) (T.time_of_mem (t := t) f s m) (Window.fits_of_level l l)).trans (congrArg (·.mass φ) (e f s m))
  exact (eq m).trans (eq (by simpa using s.enter_lt)).symm

variable (T) in
theorem before_eq (f : c.IsFixed) (s : U.IsSharp c) (m : t + T.lag c ∈ Ico (U.enter c) (U.leave c)) : (T.A • c).before M t φ = T.rest U φ c + T.slope U φ c * t := by
  rw [before_eq_add (T.time_of_mem f s (by simpa using s.enter_lt)) (sub_le_iff_le_add.2 m.1) fun u h => T.mass_eq d l f s ⟨by linarith [h.1], by linarith [h.2, m.2]⟩, rest]
  ring

variable (T U) in
theorem trivialOn_rest (P : Type) [FixedPlaces n P] : TrivialOn U fun p : P => T.rest U φ (chain p) := by
  obtain ⟨d', Γ, e⟩ := T.exists_datum U d
  refine trivial_of_local ((isBounded_cols U).isCompact_closure.inter_right (U.box.isCompact.isClosed.preimage (ofCols (.sym M)).continuous))
    (fun p s => ⟨subset_closure ⟨_, rfl⟩, by simpa only [mem_preimage, ofCols_cols] using! s.point_mem⟩) fun y m => ?_
  have pr := Box.proper (b := U.box) m.2
  obtain ⟨g, hg⟩ := exists_gl pr ((d'.isSharp_ball pr).2 ⟨rfl, rfl⟩)
  obtain ⟨R, k⟩ := heightLE_sharp (g * Γ)
  let V : Chart n (.sym M) := ⟨.about k, d', U.three_le⟩
  let L := between 1 Γ.1 ∘L ofCols (.sym M)
  let a : linearGL n := ⟨_, T.linear⟩
  have unit (u) (h : u ∈ units P) : (fun p : P => u (a • p)) ∈ units P := by
    obtain ⟨ψ, rfl⟩ := mem_units.1 h
    simp only [chain_smul, smul_G]
    exact sub_mem (sub_mem (G_mem_units _) ((units P).smul_mem (ψ 0) (G_mem_units _))) ((units P).smul_mem (∫ x, ψ x) (G_mem_units _))
  have hL (c) : L (cols U c) = .mk (U.g c * Γ.1) 0 0 := by simp [L, ofCols_cols, Chart.point]
  refine ⟨L ⁻¹' Metric.closedBall (L y) (radius n R), L.continuous.continuousAt (Metric.closedBall_mem_nhds _ (radius_pos k.pos)), ?_⟩
  have meets {p : P} (h : p ∈ placesNotOverInfinity P U ∩ (fun p => cols U (chain p)) ⁻¹' (L ⁻¹' Metric.closedBall (L y) (radius n R))) :
      V.Meets (T.A • chain p) (U.enter (chain p) - T.lag (chain p)) (L (cols U (chain p))) ∧ V.IsSharp (T.A • chain p) := by
    have t : U.enter (chain p) - T.lag (chain p) + T.lag (chain p) ∈ Ico (U.enter (chain p)) (U.leave (chain p)) := by simpa using h.1.enter_lt
    refine (and_iff_left_of_imp fun k => ⟨k.patch, (smul_z ..).trans h.1.z_eq⟩).2 ⟨T.time_of_mem (isFixed p) h.1 t, ⟨⟨.zero, .zero⟩, ?_⟩, hL _ ▸ e (isFixed p) h.1 t⟩
    simpa [V, show L y = .mk (g.1 * Γ.1) 0 0 by simp [L, hg], dist_eq_norm] using h.2
  refine (trivial_comp (trivialOn_before V (Window.fits_of_level l l)) (isSymmetry_smul a) unit (toCols (.sym M) ∘L L).lipschitzWith
    fun p h => ?_).congr fun p h => ?_ <;> obtain ⟨u, s⟩ := meets h <;> simp only [mem_ofPred_eq, chain_smul]
  · exact ⟨s, by unfold cols; rw [u.g_eq]; rfl⟩
  · have t := (s.meets_iff.1 u).1
    rw [rest, slope, s.before_eq (Window.fits_of_level l l) (Ico_subset_Icc_self t), Label.mass_eq s (Window.fits_of_level l l) t]; ring

variable (h : T.High M M') (f : c.IsFixed)
include h f

theorem Twists.half_eq {χ} {κ : ℝ} (w : T.Twists W χ c) (s : U.IsSharp c) (e : ∀ t ∈ c.times M, χ (c.ball (.sym M) t) = if t < U.enter c then χ 0 else if t < U.leave c then κ else 0) :
    half W (T.A⁻¹ • φ) c = χ 0 * (T.rest U φ c + T.slope U φ c * (U.enter c - T.lag c) + φ 0 * c.G (T.A⁻¹ • origin n)) + κ * (U.leave c - U.enter c) * T.slope U φ c := by
  rw [rest, sub_add_cancel, ← w.zero, ← sub_sub_sub_cancel_right (U.leave c) _ (T.lag c)]
  refine half_track (Window.fits_of_level (h.level l) (h.level l)) (sub_lt_sub_right s.enter_lt _) (fun t m => ?_) fun t m => ?_
  · rw [← add_mem_Ico_iff_left] at m
    exact ⟨T.time_of_mem f s m, T.mass_eq d l f s m⟩
  · simp only [w.eq t m, T.ball_time f s.z_eq m, e _ ((T.mem_times f s.z_eq).1 (track_mem m)), w.zero, lt_sub_iff_add_lt]

theorem Twists.half_sharp (w : T.Twists W (exactCut (.sym M) j 0) c) (s : U.IsSharp c) (A : U.Adapted j) :
    half W (T.A⁻¹ • φ) c = T.slope U φ c * (U.cutTime j c - T.lag c) + (T.rest U φ c + φ 0 * c.G (T.A⁻¹ • origin n)) := by
  rw [w.half_eq d l h f s fun t m => by rw [exactCut_origin c.dim_ne_zero, s.exactCut_eq A m], exactCut_origin c.dim_ne_zero, Chart.cutTime]; ring

theorem Twists.step_sharp (w : T.Twists W (fun B => U.ω B * F B) c) (s : U.IsSharp c) : half W (T.A⁻¹ • φ) c = T.slope U φ c * U.E (fun x => F (U.datum.ball x)) c := by
  rw [w.half_eq (κ := U.box.ω (U.point c) * F (U.ball c)) d l h f s fun t m => ?_, U.E_sharp s.z_eq, s.time_eq]
  · simp only [omega_origin, smul_eq_mul, Chart.ball, Chart.point]; ring
  by_cases k : t ∈ Ico (U.enter c) (U.leave c)
  · rw [ite_eq_right k.1.not_gt, ite_eq_left k.2, (s.meets k).ω_eq, (s.meets k).ball]; rfl
  · rw [not_not.1 (mt (Chart.exists_meets (U := U) m) fun ⟨_, u⟩ => k (s.meets_iff.1 u).1), omega_origin, zero_mul, zero_mul]
    split_ifs with a b
    exacts [rfl, (k ⟨not_lt.1 a, b⟩).elim, rfl]

theorem Twists.half_sheet (w : T.Twists W (exactCut (.sym M) j 0) c) (sh : V.IsSheet U) (s : V.IsSharp c) (A : U.Adapted j) :
    (V.ball c).mass ⇑(T.A⁻¹ • φ) = T.slope U φ c ∧
      half (exactCut (.sym M') j 0) (T.A⁻¹ • φ) c - half W (T.A⁻¹ • φ) c = T.slope U φ c * (V.cutTime j c - (U.cutTime j c - T.fibre c)) := by
  have fit : (Window.sym M').Fits ⇑(T.A⁻¹ • φ) := Window.fits_of_level (h.level l) (h.level l)
  have key {t} (m : t ∈ Ico (V.enter c) (V.leave c)) : c.before M' (V.enter c) (T.A⁻¹ • φ) + (t - V.enter c) * (V.ball c).mass ⇑(T.A⁻¹ • φ) =
      T.rest U φ c + T.slope U φ c * (t - c.G (T.A⁻¹ • origin n)) + φ 0 * c.G (T.A⁻¹ • origin n) := by
    obtain ⟨mem, e⟩ := s.mem_Ico_iff.1 m
    have eq := track_eq (g := T.A) (M := M) (M' := M') s.z_eq mem fun u => h.inside.of_free (H := c.group M' t) (by have := free_lattice s sh.clean.1; rwa [← e] at this)
    rw [← s.before_eq fit (Ico_subset_Icc_self m), before_track (M := M) mem, ← eq_sub_of_add_eq eq, T.before_eq d l f (sh.isSharp s)]
    refine (sh.isSharp s).mem_Ico ((T.mem_times f s.z_eq).1 (track_mem mem)) ?_
    rw [← T.ball_time f s.z_eq mem, (h.meets f sh (s.meets m)).ball, sh.point_eq s.mem]; rfl
  have a := key ⟨le_rfl, s.enter_lt⟩
  obtain ⟨t, lt, lt'⟩ := exists_between s.enter_lt
  have e : (V.ball c).mass ⇑(T.A⁻¹ • φ) = T.slope U φ c := mul_left_cancel₀ (sub_pos.2 lt).ne' (by linear_combination key ⟨lt.le, lt'⟩ - a)
  rw [w.half_sharp d l h f (sh.isSharp s) A, s.half_eq (sh.adapted A) 0 fit, s.before_eq fit (s.cutTime_mem j), e, lag]
  exact ⟨rfl, by linear_combination a⟩

end Twister
end Grand.Series.Twist
