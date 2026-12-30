import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.Chart
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.SmoothDomination
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Units.HarmonicJets

noncomputable section

set_option maxSynthPendingDepth 3

namespace FormsAsCovers.Infinity.Unit

open Set Filter Topology Real MeasureTheory

variable {n M₀ : ℕ} {x : Point n} {R ρ K c κ A : ℝ} {φ : Vec n → ℝ} {h : Point n → ℝ}

def nearby (x : Point n) : Filter (Set (Coords n) × ℕ) := (𝓝 (coords x)).smallSets.curry atTop

theorem nearby_set {P : Coords n → Prop} (h : ∀ᶠ z in 𝓝 (coords x), P z) : ∀ᶠ w in nearby x, ∀ z ∈ w.1, P z :=
  eventually_curry_iff.2 ((eventually_smallSets_forall.2 h).mono fun _ h => .of_forall fun _ => h)

theorem nearby_level {P : ℕ → Prop} (h : ∀ᶠ M in atTop, P M) : ∀ᶠ w in nearby x, P w.2 := eventually_curry_iff.2 (.of_forall fun _ => h)

theorem nearby_pair {P : Coords n × Coords n → Prop} (h : ∀ᶠ z in 𝓝 (coords x, coords x), P z) : ∀ᶠ w in nearby x, ∀ a ∈ w.1, ∀ b ∈ w.1, P (a, b) := by
  rw [nhds_prod_eq] at h
  obtain ⟨V, m, sub⟩ := mem_prod_self_iff.1 h
  exact (nearby_set m).mono fun _ k a p b q => sub ⟨k a p, k b q⟩

theorem nearby_jet {F : Coords n → ℝ} (s : ContDiffAt ℝ 2 F (coords x)) : ∃ C > 0, ∀ᶠ w in nearby x, ∀ a ∈ w.1, ∀ {Y : Type} (u : Y → Coords n), (∀ y, u y ∈ w.1) →
    Jet (fun y => u y - a) (fun y => F (u y)) C := by
  obtain ⟨r, r0, ev⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (s.eventually (by simp))
  obtain ⟨C, z, j⟩ := exists_jet (convex_closedBall _ _) (isCompact_closedBall _ _) ev
  exact ⟨C, z, (nearby_set (Metric.closedBall_mem_nhds _ r0)).mono fun _ sub a ha _ u hu => j a (sub _ ha) fun y => sub _ (hu y)⟩

theorem hasWeight_main (b : Bump φ) (t) : HasWeight (-if t = 0 then φ 0 else 0) (mainTerm t φ) := fun c d e y ne => by
  unfold mainTerm; split_ifs
  · exact (pole_smul b _ ne (left_ne e)).trans (by ring)
  rw [neg_zero, zero_mul, add_zero, eq_comm, newton, ← integral_add_right_eq_self _ (log ‖c‖), newton]
  congr 1; ext τ; congr 1
  · rw [weight, weight, alphaAt_rescale, norm_mul, mul_pow, mul_add, exp_add, mul_assoc (exp _)]; congr 4
    rw [neg_mul, ← mul_neg, ← log_inv, inv_eq_of_mul_eq_one_right (norm_mul c d ▸ e), two_mul, exp_add, exp_log (norm_pos_iff.2 (right_ne e)), sq]
  · exact (blur_exp_smul _ _ _ (left_ne e) _).symm

theorem mainTerm_const_mul (t) (k : ℝ) (φ : Vec n → ℝ) (y) : mainTerm t (fun v => k * φ v) y = k * mainTerm t φ y := by
  simp only [mainTerm, pole_const_mul, newton, blur_const_mul, mul_left_comm _ k, integral_const_mul, mul_ite]

namespace Chart

variable (χ : Chart x)

def seen (a y : Point n) : Point n := move (χ.turn (coords a)) (χ.sec (coords y))

def scale (y : Point n) : ℝ := log (len y.2.1) - log (len (χ.sec (coords y)).2.1)

theorem smooth_scale (ne : x.2.1 ≠ 0) : ContDiffAt ℝ 2 (fun z => log (len (χ.sec z).2.1)) (coords x) :=
  ContDiffAt.comp (g := fun p => log (len p)) _ (smooth_len (by rwa [χ.sec_self])) χ.sec_smooth.snd.fst

theorem touch_unit (r : Reg x.2.1 φ) (t : Atom n) (k : ℝ) : ∀ᶠ w in nearby x, Touch w.2 (leafPatch n R ρ ∩ coords ⁻¹' w.1)
    fun a y => k * (cellGreen w.2 t φ (χ.seen a y) - (if t = 0 then φ 0 else 0) * χ.scale y) := by
  filter_upwards [nearby_set χ.turn_le, nearby_set χ.orbit, nearby_level (eventually_centre t), nearby_level (eventually_ne_atTop 0)] with w le orbit e ne
  have u := (LeafUnits.affine (M := w.2) (X := ↥(leafPatch n R ρ ∩ coords ⁻¹' w.1)) r.bump r.integral t (fun a => χ.turn (coords a.1)) (fun _ => 0) zero_le_two
    (fun a => le _ a.2.2) fun _ => le_rfl).mul (c := fun _ => k) _ fun _ => le_rfl
  simp only [add_zero] at u
  refine Touch.congr (f := fun a y => k * cellGreen w.2 t φ (move (χ.turn (coords a)) y)) ⟨_, u, fun _ => ⟨rfl, fun _ _ => le_rfl⟩⟩ fun a _ y m => ?_
  obtain ⟨c, d, one, eq⟩ := orbit _ m.2 y m.1.1.p_ne rfl
  have := (cell_rescale one ((m.1.1.move (χ.turn (coords a))).integrable w.2 ne t φ r.bump r.integral)).2
  rw [show rescale c d (move (χ.turn (coords a)) y) = χ.seen a y by simp [seen, eq, move, rescale], e] at this
  rw [this, scale, eq, log_len_rescale one m.1.1.p_ne]; ring

theorem weight_eq (w : HasWeight κ h) : ∀ᶠ w in nearby x, ∀ y ∈ leafPatch n R ρ ∩ coords ⁻¹' w.1, h y = h (χ.sec (coords y)) + κ * χ.scale y := by
  filter_upwards [nearby_set χ.orbit] with _ orbit y m
  obtain ⟨c, d, one, eq⟩ := orbit _ m.2 y m.1.1.p_ne rfl
  rw [scale, eq, log_len_rescale one m.1.1.p_ne, w c d one y m.1.1.p_ne]; ring

theorem exists_bound (ne : x.2.1 ≠ 0) : ∃ S > 0, ∀ᶠ w in nearby x, ∀ a, coords a ∈ w.1 → ∀ y ∈ leafPatch n R ρ ∩ coords ⁻¹' w.1,
    Tame (χ.seen a y) ∧ BoundedLabel S (χ.seen a y) ∧ ‖(χ.seen a y).2.1‖ ∈ Icc S⁻¹ S := by
  have lim := χ.smooth.continuousAt.tendsto
  rw [χ.turn_self, χ.sec_self] at lim
  obtain ⟨S, s1, s2, s3⟩ := ((eventually_gt_atTop ‖x‖).and ((eventually_ge_atTop (R * 2)).and (tendsto_inv_atTop_zero.eventually_lt_const (norm_pos_iff.2 ne)))).exists
  refine ⟨S, (norm_nonneg _).trans_lt s1, ?_⟩
  filter_upwards [nearby_set χ.turn_le, nearby_set χ.orbit, nearby_pair (lim.norm.eventually_le_const s1), nearby_pair (lim.snd_nhds.fst_nhds.norm.eventually_const_le s3)] with w le orbit b1 b2 a ha y m
  obtain ⟨c, d, one, eq⟩ := orbit _ m.2 y m.1.1.p_ne rfl
  have b1 : ‖χ.seen a y‖ ≤ S := b1 _ ha _ m.2
  simp only [norm_prod_le_iff] at b1
  refine ⟨by rw [seen, eq]; exact (m.1.1.rescale one).move _, ⟨b1.1, fun v => ?_⟩, b2 _ ha _ m.2, b1.2.1⟩
  rw [seen, mulVec_move, eq]; grw [← s2, mul_assoc]
  exact (m.1.2.1.2 v).trans (mul_le_mul_of_nonneg_left (le _ ha _).2 ((norm_nonneg _).trans m.1.2.1.1))

variable (m : Master n R ρ K c M₀)
include m

theorem touch_main (ne : x.2.1 ≠ 0) (r : Regular x.2.1 (order n + 1) φ) (t) (z : 0 < A) : ∀ᶠ w in nearby x, Touch w.2 (leafPatch n R ρ ∩ coords ⁻¹' w.1)
    fun a y => A * polar K y + (mainTerm t φ (χ.seen a y) - (if t = 0 then φ 0 else 0) * χ.scale y) := by
  obtain ⟨S, s0, bound⟩ := χ.exists_bound (R := R) (ρ := ρ) ne
  obtain ⟨β, rβ, pos, -, le⟩ := eventually_abs_le_norm_sq_mul ne r
  obtain ⟨B, jβ⟩ := jet_pole rβ.eight ne s0
  have sm : ContDiff ℝ 2 fun y : Point n => ((y.1, y.2.1, herm y.2.2) : Displacement₂ n) := contDiff_fst.prodMk (contDiff_snd.fst.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun k =>
    (contDiff_pi.1 contDiff_snd.snd i).mul (Complex.conjCLE.contDiff.comp (contDiff_pi.1 contDiff_snd.snd k))))
  obtain ⟨C, c0, N, mem, pull⟩ := exists_pull (sm.comp_contDiffAt _ χ.smooth)
  obtain ⟨D, -, jD⟩ := nearby_jet (χ.smooth_scale ne)
  obtain ⟨η, ⟨⟨η1, η3⟩, η2⟩, η0 : 0 < η⟩ := (((((eventually_le_nhds one_pos).and ((tendsto_id.mul_const (β 0)).neg.abs.eventually_le_const (u := A) (by simpa))).and ((tendsto_id.mul_const ((B + 3) * C + |β 0| * D)).eventually_le_const (u := A * c)
    (by simpa using mul_pos z m.gap_pos))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have lim := ((χ.smooth.continuousAt.tendsto.snd_nhds.fst_nhds.sub_const x.2.1).norm.pow 2).eventually_le_const (u := η) (by simpa [χ.turn_self, χ.sec_self])
  filter_upwards [jD, bound, nearby_set mem, nearby_pair lim, nearby_level (le S s0 η η0), nearby_level (jet_error r.pred s0 t η0), nearby_level (jet_error rβ s0 0 one_pos),
    nearby_level (eventually_ge_atTop M₀), χ.touch_unit (R := R) (ρ := ρ) r.pred t 1, χ.touch_unit (R := R) (ρ := ρ) rβ 0 (-η)] with ⟨V, M⟩ jD bound sub close le j1 j2 big u1 u2
  have key := m.touch M big (S := leafPatch n R ρ ∩ coords ⁻¹' V) inter_subset_left (k := -(η * β 0)) z η3 (m.mild_of_jet (f := fun a y =>
    η * (cellGreen M 0 β (χ.seen a y) - late M x.2.1 0 β (χ.seen a y) - ‖(χ.seen a y).2.1 - x.2.1‖ ^ 2) - (cellGreen M t φ (χ.seen a y) - mainTerm t φ (χ.seen a y) - late M x.2.1 t φ (χ.seen a y)) +
    η * (β 0 * log (len (χ.sec (coords y)).2.1)))
    inter_subset_left fun a ha => by
      let Y := ↥(leafPatch n R ρ ∩ coords ⁻¹' V)
      replace j1 := j1 0 (χ.seen a a) (fun y : Y => χ.seen a y.1) (by simpa using s0.le) (bound a ha.2 a ha).2.1 fun y => bound a ha.2 _ y.2
      replace j2 := j2 0 (χ.seen a a) (fun y : Y => χ.seen a y.1) (by simpa using s0.le) (bound a ha.2 a ha).2.1 fun y => bound a ha.2 _ y.2
      have j3 := (jβ 0 (fun y : Y => (0, (χ.seen a y.1).2.1)) fun y => (bound a ha.2 _ y.2).2.2).comp (δ := fun y => displacement₃ x.2.1 (χ.seen a a) (χ.seen a y.1)) (LinearMap.prodMap 0 (.fst ℝ _ _)) le_rfl
        (fun v => by simpa using (norm_fst_le v.2).trans (norm_snd_le v)) fun y => by simp [displacement₃]
      have j4 : Jet (fun y : Y => displacement₃ x.2.1 (χ.seen a a) (χ.seen a y.1)) (fun y => ‖(χ.seen a y.1).2.1 - x.2.1‖ ^ 2) 1 := ⟨0, 0, by simp, by simp, fun y => by
        simp only [sub_zero, ContinuousLinearMap.zero_apply, abs_pow, abs_norm, one_mul]
        exact ⟨(close _ ha.2 _ y.2.2).trans η1, by gcongr; exact (norm_fst_le (displacement₃ x.2.1 (χ.seen a a) (χ.seen a y.1)).2).trans (norm_snd_le _)⟩⟩
      refine (((pull _ (sub _ ha.2) (fun y : Y => coords y.1) (fun y => sub _ y.2.2) ((((j2.add j3).sub j4).const_mul η).sub j1) fun y => ?_).add (((jD _ ha.2 (fun y : Y => coords y.1) (·.2.2)).const_mul (β 0)).const_mul η)).mono ?_).congr fun y => ?_
      · exact Prod.ext rfl (Prod.ext (congrArg ((χ.seen a y.1).2.1 - ·) (χ.turn_sec (coords a)).symm) rfl)
      · rw [abs_of_pos η0]; exact le_of_eq_of_le (by simp only [id]; ring) η2
      · simp only [add_zero, show ∀ y, mainTerm 0 β y = pole β 0 y.2.1 from fun _ => if_pos rfl]; ring)
  refine ((key.add u1).add u2).mono fun a ha => ?_
  have le (y) (hy : y ∈ leafPatch n R ρ ∩ coords ⁻¹' V) := le t 0 _ (bound a ha.2 y hy).1 (bound a ha.2 y hy).2.1
  simp only [add_zero] at le
  simp only [scale, ite_true]
  refine ⟨?_, fun y hy => ?_⟩
  · have e : (χ.seen a a).2.1 = x.2.1 := χ.turn_sec _
    have l (t φ) : late M x.2.1 t φ (χ.seen a a) = 0 := by simp [late, largeTimes, e, (exp_pos _).not_gt]
    rw [l, l, e, sub_self, norm_zero]; ring
  · have : ‖(χ.seen a y).2.1 - x.2.1‖ ^ 2 ≤ η := close _ ha.2 _ hy.2
    linarith [(abs_le.1 (le y hy)).2, mul_le_mul_of_nonneg_right this (pos.late M x.2.1 (χ.seen a y))]

theorem touch_harmonic (ne : x.2.1 ≠ 0) {J} (mem : J ∈ harmonic x) : ∃ f, ContDiffAt ℝ 2 f x ∧ jet f x = J ∧ ∀ k, ∀ A > 0, ∀ᶠ w in nearby x,
    Touch w.2 (leafPatch n R ρ ∩ coords ⁻¹' w.1) fun a y => A * polar K y + k * (f (χ.seen a y) + J.1 (spin 1 (-1) x) * χ.scale y) := by
  induction mem using Submodule.span_induction with
  | mem J h =>
    obtain ⟨_, ⟨s, t, φ, r, rfl⟩, rfl⟩ := h
    refine ⟨_, s, rfl, fun k A z => (χ.touch_main m ne (r.const_mul k) t z).mono fun w h => h.congr fun _ _ _ _ => ?_⟩
    simp only [jet]
    rw [fderiv_spin (hasWeight_main r.bump t) (s.differentiableAt (by simp)) ne (by simp), mainTerm_const_mul, Complex.one_re]; split_ifs <;> ring
  | zero =>
    obtain ⟨φ, r, -⟩ := exists_regular ne (order n + 1) (contDiff_const (c := 0)) 0
    exact ⟨fun _ => 0, contDiffAt_const, jet_const 0, fun k A z => (χ.touch_main m ne (r.const_mul 0) 0 z).mono fun w h => h.congr fun _ _ _ _ => by rw [mainTerm_const_mul]; simp⟩
  | add J J' _ _ p q =>
    obtain ⟨f, s, rfl, p⟩ := p; obtain ⟨g, t, rfl, q⟩ := q
    refine ⟨_, s.add t, jet_add s t, fun k A z => ?_⟩
    filter_upwards [p k _ (half_pos z), q k _ (half_pos z)] with w p q
    exact (p.add q).congr fun _ _ _ _ => by simp; ring
  | smul r J _ p =>
    obtain ⟨f, s, rfl, p⟩ := p
    exact ⟨_, contDiffAt_const.mul s, jet_const_mul s r, fun k A z => (p (k * r) A z).mono fun w h => h.congr fun _ _ _ _ => by simp; ring⟩

include χ in
theorem touch_flat (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (w : HasWeight κ h) (s : ContDiffAt ℝ 2 h x) (flat : FlatJet x (jet h x)) (z : 0 < A) :
    ∀ᶠ w in nearby x, Touch w.2 (leafPatch n R ρ ∩ coords ⁻¹' w.1) fun _ y => A * polar K y + h y := by
  have c0 := m.gap_pos
  obtain ⟨C, C0, lip⟩ := (χ.sec_smooth.differentiableAt (by simp)).isBigO_sub.exists_pos
  have e0 : 0 < A * c / 12 / C ^ 2 := by positivity
  obtain ⟨J, mem, first, second⟩ := exists_harmonic hp hα flat e0
  obtain ⟨f, sf, rfl, touch⟩ := χ.touch_harmonic m hp mem
  have sd := s.add ((contDiffAt_const (c := -1)).mul sf)
  obtain ⟨N, hN, taylor⟩ := strict_taylor sd e0
  have jd := (jet_add s ((contDiffAt_const (c := -1)).mul sf)).trans (congrArg _ (jet_const_mul sf (-1)))
  have sF : ContDiffAt ℝ 2 (fun w : Coords n × Coords n => h (χ.sec w.2) - f (move (χ.turn w.1) (χ.sec w.2))) (coords x, coords x) :=
    (ContDiffAt.comp (g := h) _ (by rwa [χ.sec_self]) χ.sec_smooth.snd').sub (ContDiffAt.comp (g := f) _ (by rwa [χ.turn_self, χ.sec_self]) χ.smooth)
  have lim := χ.sec_smooth.continuousAt.tendsto
  rw [χ.sec_self] at lim lip
  obtain ⟨V, hV, stable⟩ := stable_touch sF (ε := A * c / 6) (by positivity) (by
    filter_upwards [lim.eventually hN, lip.bound] with y a b
    have t := (abs_le.1 (taylor x (mem_of_mem_nhds hN) _ a)).1
    rw [show fderiv ℝ (fun y => h y + -1 * f y) x = _ from congrArg Prod.fst jd, jd] at t
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, first, smul_eq_mul] at t
    have : A * c / 12 / C ^ 2 * ‖χ.sec y - x‖ ^ 2 ≤ A * c / 12 * ‖y - coords x‖ ^ 2 := by grw [b]; exact le_of_eq (by field_simp)
    simp only [χ.turn_self, χ.sec_self]
    linarith [second (χ.sec y - x), mul_nonneg e0.le (sq_nonneg ‖χ.sec y - x‖)])
  rw [show 3 * (A * c / 6) = A / 2 * c by ring] at stable
  filter_upwards [nearby_set hV, touch 1 _ (half_pos z), χ.weight_eq (R := R) (ρ := ρ) w, nearby_level (eventually_ge_atTop M₀)] with v sub u eq big
  refine ((m.touch v.2 big inter_subset_left (k := 0) (half_pos z) (by simpa using (half_pos z).le) (m.mild_of_le (f := fun a y => h (χ.sec (coords y)) - f (χ.seen a y)) inter_subset_left _
    fun a ha => ⟨(stable _ (sub _ ha.2)).1, (stable _ (sub _ ha.2)).2.imp fun _ k => ⟨k.1, fun y hy => k.2 _ (sub _ hy.2)⟩⟩)).add u).congr fun a _ y hy => ?_
  rw [first, eq y hy]; simp only [jet]
  rw [fderiv_spin w (s.differentiableAt (by simp)) hp (by simp), Complex.one_re]; ring

end Chart

theorem Touch.subset {M} {S T : Set (Point n)} {f} (t : Touch M S f) (sub : T ⊆ S) : Touch M T f := by
  obtain ⟨U, u, k⟩ := t
  refine ⟨fun a => U (inclusion sub a), ?_, fun a => ⟨(k (inclusion sub a)).1, fun y m => (k (inclusion sub a)).2 y (sub m)⟩⟩
  clear k
  induction u with
  | const b => exact .const (b.imp fun _ h _ => h _)
  | cell t b => exact .cell t ⟨fun _ => b.1 _, fun _ => b.2 _, b.3.imp fun _ h _ => h _, fun k => (b.4 k).imp fun _ h _ => h _⟩
  | add _ _ p q => exact p.add q

theorem saturate_subset (V : Set (Coords n)) : saturate (coords ⁻¹' V) ⊆ coords ⁻¹' V := fun y ⟨_, _, e, m⟩ => by rwa [mem_preimage, coords_rescale e] at m

theorem Master.near (m : Master n R ρ K c M₀) (x : Point n) (κ h) (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (w : HasWeight κ h) (s : ContDiffAt ℝ 2 h x) :
    ∃ C > 0, ∃ N ∈ 𝓝 x, ∀ M ≥ M₀, LeafDominates M (leafPatch n R ρ ∩ saturate N) (fun x => C * polar K x) h := by
  obtain ⟨χ⟩ := exists_chart hp hα
  obtain ⟨C, z, j⟩ := nearby_jet ((ContDiffAt.comp (g := h) _ (by rwa [χ.sec_self]) χ.sec_smooth).sub ((contDiffAt_const (c := κ)).mul (χ.smooth_scale hp)))
  obtain ⟨V, hV, ev⟩ := (eventually_curry_iff.1 (j.and (χ.weight_eq (R := R) (ρ := ρ) w))).exists_mem_of_smallSets
  obtain ⟨_, j, eq⟩ := ev.exists
  have c0 := m.gap_pos
  refine ⟨C / c + |κ|, by positivity, _, continuousAt_coords hp hV, fun M l => dominates_of_touch fun k hk => Touch.subset ?_ (inter_subset_inter_right _ (saturate_subset V))⟩
  refine (m.touch M l inter_subset_left (A := C / c + |κ|) (k := k * κ) (by positivity) (by rw [abs_mul, hk, one_mul]; exact le_add_of_nonneg_left (by positivity))
    (m.mild_of_jet (f := fun _ y => k * (h (χ.sec (coords y)) - κ * log (len (χ.sec (coords y)).2.1))) inter_subset_left fun a ha =>
      ((j _ ha.2 (fun y : ↥(leafPatch n R ρ ∩ coords ⁻¹' V) => coords y.1) (·.2.2)).const_mul k).mono ?_)).congr fun _ _ y hy => by rw [eq y hy, Chart.scale]; ring
  rw [hk, one_mul, add_mul, div_mul_cancel₀ _ c0.ne']; exact le_add_of_nonneg_right (by positivity)

theorem Master.flat (m : Master n R ρ K c M₀) (x : Point n) (κ h) (hp : x.2.1 ≠ 0) (hα : x.2.2 ≠ 0) (w : HasWeight κ h) (s : ContDiffAt ℝ 2 h x)
    (zero : hessian (fun y => (h y : ℂ)) x = 0) (ε) (z : 0 < ε) : ∃ N ∈ 𝓝 x, ∃ M₁, ∀ M ≥ M₁, LeafDominates M (leafPatch n R ρ ∩ saturate N) (fun x => ε * polar K x) h := by
  obtain ⟨χ⟩ := exists_chart hp hα
  have key (k : ℝ) := χ.touch_flat m hp hα (h := fun y => k * h y) (κ := k * κ) (fun c d e y ne => by simp only [w c d e y ne]; ring) (contDiffAt_const.mul s)
    (by rw [jet_const_mul s]; exact (flatJets x).smul_mem k (flatJet_of_hessian w s hp zero)) z
  obtain ⟨V, hV, ev⟩ := (eventually_curry_iff.1 ((key 1).and (key (-1)))).exists_mem_of_smallSets
  refine ⟨_, continuousAt_coords hp hV, eventually_atTop.1 (ev.mono fun M t => dominates_of_touch fun k hk => Touch.subset ?_ (inter_subset_inter_right _ (saturate_subset V)))⟩
  obtain rfl | rfl := eq_or_eq_neg_of_abs_eq hk
  exacts [t.1, t.2]

end FormsAsCovers.Infinity.Unit
