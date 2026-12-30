import Gln.GaussianModel.AllRanks.Chart.Patch

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set Filter Topology

variable {n : ℕ} {N : Window} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {c : Chain n} {t t' : ℝ} {x : Coord n} {k : ℤ}

namespace Tube

theorem mass_zero (φ : (Fin n → 𝔸) → ℝ) : (0 : AtomicBall n N).mass φ = φ 0 := by
  refine (AtomicBall.mass_ball _ φ).trans ((tsum_eq_single 0 fun a z => (z (Prod.ext (Subsingleton.elim _ _) (Subtype.ext a.2.2))).elim).trans ?_)
  simp only [map_zero, BallForms.m]
  simp [BallForms.quad, ← Prod.zero_eq_mk]

theorem zeroMass_sharp {B : AtomicBall n N} (h : B.IsSharp) (φ) : B.zeroMass φ = φ 0 := by
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp [AtomicBall.zeroMass, ((AtomicBall.isSharp_ball f).1 h).2]

theorem isSharp_zero : (0 : AtomicBall n N).IsSharp := (AtomicBall.isSharp_ball _).2 ⟨rfl, rfl⟩

theorem bddAbove_ball (s : c.z = 0) (m : t ∈ c.times N.mod) : BddAbove {u | u ∈ c.times N.mod ∧ c.atoms N u = c.atoms N t} := by
  by_contra z
  have k (u) : u ∈ c.times N.mod ∧ c.atoms N u ≤ c.atoms N t := by
    obtain ⟨v, ⟨a, b⟩, l⟩ := not_bddAbove_iff.1 z u
    exact ⟨c.isLowerSet_times _ l.le a, b ▸ c.atoms_mono N l.le⟩
  have i : Fin n := ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩
  have : Nonempty (Fin n) := ⟨i⟩
  have f := (c.finite_atoms N s m 1).image Prod.fst
  obtain ⟨u, a, b⟩ := (infinite_of_mem_nhds (0 : Euc (Fin n)) (Metric.ball_mem_nhds _ one_pos)).exists_notMem_finite f
  have r : Continuous (𝔸.real (ι := Fin n)) := (PiLp.continuous_toLp _ _).comp (by fun_prop)
  have o := ((Metric.isOpen_ball (x := 0) (ε := 1)).sdiff f.isClosed).preimage r |>.mem_nhds (x := 𝔸.vec u 0) ⟨a, b⟩
  have p : ∀ᶠ y in 𝓝 (𝔸.vec u 0), ∀ i, (y i).2 ∈ 𝔸.multiples N.mod := eventually_all.2 fun i =>
    ((continuous_snd.comp (continuous_apply i)).tendsto (𝔸.vec u 0)).eventually (𝔸.hasBasis_multiples.mem_of_mem (NeZero.ne N.mod))
  obtain ⟨y, w, ⟨a, b⟩, p⟩ := (c.dense_iUnion_group _ s (eq_univ_of_forall fun u => (k u).1)).inter_nhds_nonempty (inter_mem o p)
  obtain ⟨v, w⟩ := mem_iUnion.1 w
  exact b ⟨(𝔸.real y, 0), ⟨(k v).2 ⟨𝔸.finite y, Window.inCell_zero.2 (𝔸.mem_lattice.2 p), w⟩, (mem_ball_zero_iff.1 a).le⟩, rfl⟩

theorem exists_interval (s : c.z = 0) (m : t ∈ c.times N.mod) (r : (c.ball N t).rank = n) :
    ∃ a b, ∀ u, u ∈ Ico a b ↔ u ∈ c.times N.mod ∧ c.atoms N u = c.atoms N t := by
  let S := {u | u ∈ c.times N.mod ∧ c.atoms N u = c.atoms N t}
  have ne : t ∈ S := ⟨m, rfl⟩
  have up : BddAbove S := bddAbove_ball s m
  have lo : BddBelow S := by
    obtain ⟨j, f, e⟩ := (c.ball N t).exists_frame
    obtain rfl : j = n := by simpa [← e] using r
    obtain ⟨a, ha⟩ := eventually_atBot.1 (c.eventually_atoms N s ‖(f.addr (1, 0)).1‖)
    refine ⟨a, fun u h => le_of_not_ge fun l => ?_⟩
    have := ha u l (f.addr (1, 0)) (by rw [h.2, ← c.points_ball N s m, ← e, AtomicBall.points_ball]; exact ⟨_, rfl⟩) le_rfl
    rw [map_eq_zero_iff _ (AtomicBall.IsSharp.injective (e ▸ isSharp_of_z s N t))] at this
    exact one_ne_zero (congrFun (congrArg Prod.fst this) ⟨0, Nat.pos_of_ne_zero c.dim_ne_zero⟩)
  have next {u} (h : u ∈ S) : ∃ v ∈ S, u < v := by
    obtain ⟨v, l, w⟩ := Eventually.exists_gt ((c.isOpen_times N.mod).eventually_mem h.1)
    let T := {v // u < v ∧ v ∈ c.times N.mod}
    have : Nonempty T := ⟨⟨v, l, w⟩⟩
    have b (v : T) := (precedes v.2.2 v.2.1.le).density_le
    have p := AtomicBall.density_pos r
    rw [c.ball_of_sharp N s, ← h.2, ← c.ball_of_sharp N s] at p
    obtain ⟨v, hv⟩ := exists_lt_of_ciInf_lt (f := fun v : T => (c.ball N v).density) (b := 2 * ⨅ v : T, (c.ball N v).density) (by linarith [le_ciInf b])
    refine ⟨v, ⟨v.2.2, h.2 ▸ le_antisymm (fun y e => c.mem_atoms_of_forall_gt N fun w l => ?_) (c.atoms_mono N v.2.1.le)⟩, v.2.1⟩
    rcases le_total v.1 w with a | a
    · exact c.atoms_mono N a e
    have o := c.isLowerSet_times _ a v.2.2
    have := ciInf_le (f := fun v : T => (c.ball N v).density) ⟨_, forall_mem_range.2 b⟩ ⟨w, l, o⟩
    rwa [← c.points_ball N s o, ← (isSharp_of_z s N w).eq_of_density (isSharp_of_z s N v) (points_mono s v.2.2 a) (by linarith), c.points_ball N s v.2.2]
  refine ⟨sInf S, sSup S, fun u => ⟨fun ⟨a, b⟩ => ?_, fun h => ⟨csInf_le lo h, (lt_csSup_iff up ⟨t, ne⟩).2 (next h)⟩⟩⟩
  obtain ⟨v, h, l⟩ := exists_lt_of_lt_csSup ⟨t, ne⟩ b
  refine ⟨c.isLowerSet_times _ l.le h.1, le_antisymm (h.2 ▸ c.atoms_mono N l.le) fun y e => c.mem_atoms_of_forall_gt N fun w l => ?_⟩
  obtain ⟨v, h, l⟩ := exists_lt_of_csInf_lt ⟨t, ne⟩ (a.trans_lt l)
  exact c.atoms_mono N l.le (h.2 ▸ e)

theorem integral_origin {f : ℝ → ℝ} {a τ : ℝ} (h : Integrable fun t => f t - (Iic τ).indicator (fun _ => a) t) :
    Integrable (fun t => f t - (Iic 0).indicator (fun _ => a) t) ∧
      ∫ t, (f t - (Iic 0).indicator (fun _ => a) t) = a * τ + ∫ t, (f t - (Iic τ).indicator (fun _ => a) t) := by
  have i (u v : ℝ) : Integrable ((Ioc u v).indicator fun _ => a) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ioc
  have e (t) : f t - (Iic 0).indicator (fun _ => a) t =
      (Ioc 0 τ).indicator (fun _ => a) t - (Ioc τ 0).indicator (fun _ => a) t + (f t - (Iic τ).indicator (fun _ => a) t) := by
    simp only [indicator_apply, mem_Iic, mem_Ioc]; grind
  simp only [e]
  refine ⟨((i _ _).sub (i _ _)).add h, ?_⟩
  rw [integral_add ((i _ _).sub' (i _ _)) h, integral_sub (i _ _) (i _ _)]
  simp [← sub_mul, mul_comm a]

end Tube

namespace Chart

variable (U : Chart n N)

def enter (c : Chain n) : ℝ := sInf {t | ∃ x, U.Meets c t x}

def leave (c : Chain n) : ℝ := sSup {t | ∃ x, U.Meets c t x}

def point (c : Chain n) : Coord n := .mk (U.g c) 0 0

def ball (c : Chain n) : AtomicBall n N := U.datum.ball (U.point c)

def cutTime (k : ℤ) (c : Chain n) : ℝ := U.enter c + stepAt k (U.ball c).density * (U.leave c - U.enter c)

structure IsSharp (c : Chain n) : Prop where
  mem : c ∈ U.patch
  z_eq : c.z = 0

namespace IsSharp

variable {U} (h : U.IsSharp c)

include h

theorem exists_meets : ∃ t, U.Meets c t (U.point c) := by obtain ⟨t, x, m⟩ := h.mem; exact ⟨t, by rwa [point, ← m.eq_mk h.z_eq]⟩

theorem point_mem : U.point c ∈ U.box := h.exists_meets.choose_spec.mem

theorem proper : (U.point c).Proper := Box.proper h.point_mem

theorem isSharp_ball : (U.ball c).IsSharp := (U.datum.isSharp_ball h.proper).2 ⟨rfl, rfl⟩

theorem points_ball : (U.ball c).points = U.datum.lattice (U.g c) := U.datum.points_ball h.proper

theorem density_ball : (U.ball c).density = Nat.card U.datum.tors / |(U.g c).det| := by
  rw [ball, U.datum.density_ball h.proper, Coord.density_sharp rfl rfl]; rfl

theorem det_ne_zero : (U.g c).det ≠ 0 := fun z => by
  simpa [h.density_ball, z] using AtomicBall.density_pos (B := U.ball c) (U.datum.rank_ball _)

theorem meets_iff_atoms : (∃ x, U.Meets c t x) ↔ t ∈ c.times N.mod ∧ c.atoms N t = U.datum.lattice (U.g c) :=
  ⟨fun ⟨x, m⟩ => ⟨m.time, by rw [← c.points_ball N h.z_eq m.time, m.ball, Datum.points_ball _ m.proper, m.g_eq]⟩,
    fun ⟨m, e⟩ => ⟨_, m, h.point_mem, by rw [c.ball_of_sharp N h.z_eq, e, ← h.points_ball, h.isSharp_ball.sharp_points, ball]⟩⟩

theorem mem_Ico_iff : t ∈ Ico (U.enter c) (U.leave c) ↔ t ∈ c.times N.mod ∧ c.atoms N t = U.datum.lattice (U.g c) := by
  obtain ⟨u, m⟩ := h.exists_meets
  obtain ⟨a, b, e⟩ := exists_interval h.z_eq m.time m.heightLE.rank_eq
  have l := nonempty_Ico.1 ⟨u, (e u).2 ⟨m.time, rfl⟩⟩
  rw [(h.meets_iff_atoms.1 ⟨_, m⟩).2] at e
  simp only [enter, leave, h.meets_iff_atoms, ← e]
  change t ∈ Ico (sInf (Ico a b)) (sSup (Ico a b)) ↔ _
  rw [csInf_Ico l, csSup_Ico l]

theorem meets_iff : U.Meets c t x ↔ t ∈ Ico (U.enter c) (U.leave c) ∧ x = U.point c := by
  rw [h.mem_Ico_iff, ← h.meets_iff_atoms]
  exact ⟨fun m => ⟨⟨x, m⟩, m.eq_mk h.z_eq⟩, fun ⟨⟨y, m⟩, e⟩ => by rwa [e, point, ← m.eq_mk h.z_eq]⟩

theorem enter_lt : U.enter c < U.leave c := nonempty_Ico.1 (h.exists_meets.imp fun _ m => (h.meets_iff.1 m).1)

theorem meets (m : t ∈ Ico (U.enter c) (U.leave c)) : U.Meets c t (U.point c) := h.meets_iff.2 ⟨m, rfl⟩

theorem meets_enter : U.Meets c (U.enter c) (U.point c) := h.meets ⟨le_rfl, h.enter_lt⟩

theorem mem_times (l : t < U.leave c) : t ∈ c.times N.mod :=
  (le_total t (U.enter c)).elim (fun a => c.isLowerSet_times _ a h.meets_enter.time) fun a => (h.meets ⟨a, l⟩).time

theorem mem_Ico (m : t ∈ c.times N.mod) (e : c.ball N t = U.ball c) : t ∈ Ico (U.enter c) (U.leave c) := (h.meets_iff.1 ⟨m, h.point_mem, e⟩).1

theorem density_early (l : t < U.enter c) : 2 * (c.ball N t).density ≤ (U.ball c).density := le_of_not_gt fun z =>
  l.not_ge (h.mem_Ico (h.mem_times (l.trans h.enter_lt)) ((isSharp_of_z h.z_eq N t).eq_of_density h.isSharp_ball
    ((points_mono h.z_eq h.meets_enter.time l.le).trans_eq (congrArg _ h.meets_enter.ball)) z).symm).1

theorem two_mul_density_le_of_leave_le (m : t ∈ c.times N.mod) (l : U.leave c ≤ t) : 2 * (U.ball c).density ≤ (c.ball N t).density := le_of_not_gt fun z =>
  l.not_gt (h.mem_Ico m (h.isSharp_ball.eq_of_density (isSharp_of_z h.z_eq N t)
    ((congrArg _ h.meets_enter.ball).ge.trans (points_mono h.z_eq m (h.enter_lt.le.trans l))) z)).2

theorem exactCut_eq (A : U.Adapted k) (m : t ∈ c.times N.mod) (a) :
    exactCut N k a (c.ball N t) = if t < U.enter c then 1 else if t < U.leave c then stepAt k (U.ball c).density else 0 := by
  obtain ⟨u, v⟩ := density_near h.point_mem
  have p := U.density_pos
  rw [← ball] at u v
  rw [exactCut, (isSharp_of_z h.z_eq N t).move_eq]
  split_ifs with a b
  · exact Tube.stepAt_eq_one (by linarith [h.density_early a, A.upper])
  · rw [(h.meets ⟨not_lt.1 a, b⟩).ball, ball]
  · exact Tube.stepAt_eq_zero (by linarith [h.two_mul_density_le_of_leave_le m (not_lt.1 b), A.lower])

theorem cutTime_mem (k) : U.cutTime k c ∈ Icc (U.enter c) (U.leave c) := by
  constructor <;> unfold cutTime <;> nlinarith [h.enter_lt, stepAt_nonneg k (U.ball c).density, stepAt_le_one k (U.ball c).density]

theorem cutTime_eq_enter (l : k + 1 ≤ U.index) : U.cutTime k c = U.enter c := by simp [cutTime, ball, stepAt_eq_zero h.point_mem l]

theorem cutTime_eq_leave (l : U.index + 2 ≤ k) : U.cutTime k c = U.leave c := by simp [cutTime, ball, stepAt_eq_one h.point_mem l]

theorem integral_cut {f χ : ℝ → ℝ} {a b κ τ : ℝ} (i : IntegrableOn (fun t => f t - a) (Iic (U.enter c))) (l : U.enter c ≤ τ)
    (e : ∀ t ∈ Ico (U.enter c) τ, f t = b) (d : ∀ t, χ t = if t < U.enter c then f t else if t < τ then κ * f t else 0) :
    ∫ t, (χ t - (Iic 0).indicator (fun _ => a) t) = a * U.enter c + (∫ t in Iic (U.enter c), (f t - a)) + κ * (τ - U.enter c) * b := by
  have _ := h
  have i₁ := i.integrable_indicator measurableSet_Iic
  have i₂ : Integrable ((Ico (U.enter c) τ).indicator fun _ => κ * b) := (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  have : (fun t => (Iic (U.enter c)).indicator (fun t => f t - a) t + (Ico (U.enter c) τ).indicator (fun _ => κ * b) t) =ᵐ[volume]
      fun t => χ t - (Iic (U.enter c)).indicator (fun _ => a) t := by
    filter_upwards [Measure.ae_ne volume (U.enter c)] with t z
    have := e t
    simp only [indicator_apply, mem_Iic, mem_Ico, d] at this ⊢; grind
  rw [(integral_origin ((i₁.add i₂).congr this)).2, ← integral_congr_ae this, integral_add i₁ i₂, integral_indicator measurableSet_Iic]
  simp [l]; ring

theorem total_cut (A : U.Adapted k) (a) {W : AtomicBall n N → ℝ} (i : IntegrableOn (fun t => W (c.ball N t) - W 0) (Iic (U.enter c))) :
    c.total N (fun B => exactCut N k a B * W B) =
      W 0 * U.enter c + (∫ t in Iic (U.enter c), (W (c.ball N t) - W 0)) + (U.cutTime k c - U.enter c) * W (U.ball c) := by
  rw [Chain.total, exactCut_of_rank (B := 0) (by simpa using c.dim_ne_zero.symm), one_mul, cutTime, add_sub_cancel_left]
  refine h.integral_cut i h.enter_lt.le (fun t m => congrArg W (h.meets m).ball) fun t => ?_
  by_cases m : t ∈ c.times N.mod
  · simp [m, h.exactCut_eq A m]
  · simp [m, mt h.mem_times m, mt (fun l : t < U.enter c => h.mem_times (l.trans h.enter_lt)) m]

theorem hodge_eq (A : U.Adapted k) (a φ) : hodge (exactCut N k a) φ c = φ 0 * U.cutTime k c := by
  rw [hodge, h.total_cut A] <;> simp [zeroMass_sharp, isSharp_zero, isSharp_of_z h.z_eq, h.isSharp_ball]
  ring

theorem before_eq {φ : Test (Fin n) ℝ} (f : N.Fits φ) (m : t ∈ Icc (U.enter c) (U.leave c)) :
    c.before N.mod t φ = c.before N.mod (U.enter c) φ + (t - U.enter c) * (U.ball c).mass φ := by
  have e : EqOn (fun _ => (U.ball c).mass φ - φ 0) (fun u => c.mass N.mod u φ - φ 0) (Ioo (U.enter c) t) := fun u l => by
    have k := h.meets ⟨l.1.le, l.2.trans_le m.2⟩
    simp only [c.mass_eq_ball N k.time f, k.ball, ball]
  rw [Chain.before, Chain.before, ← Iic_union_Ioc_eq_Iic m.1, setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
    (c.integrableOn_Iic _ h.meets_enter.time φ) (((integrableOn_const (by simp)).congr_fun e measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm),
    integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_fun measurableSet_Ioo e]
  simp [m.1]; ring

theorem half_eq (A : U.Adapted k) (a) {φ : Test (Fin n) ℝ} (f : N.Fits φ) : half (exactCut N k a) φ c = c.before N.mod (U.cutTime k c) φ := by
  have e : EqOn (fun u => c.mass N.mod u φ - φ 0) (fun u => (c.ball N u).mass φ - (0 : AtomicBall n N).mass φ) (Iic (U.enter c)) := fun u l => by
    simp only [c.mass_eq_ball N (h.mem_times (lt_of_le_of_lt l h.enter_lt)) f, mass_zero]
  rw [half, h.total_cut A a ((c.integrableOn_Iic _ h.meets_enter.time φ).congr_fun e measurableSet_Iic), h.before_eq f (h.cutTime_mem k),
    ← setIntegral_congr_fun measurableSet_Iic e, mass_zero, Chain.before]

theorem integrand (F : Coord n → V) : (c.times N.mod).indicator (fun t => U.ω (c.ball N t) • F (U.coords (c.ball N t))) =
    (Ico (U.enter c) (U.leave c)).indicator fun _ => U.box.ω (U.point c) • F (U.point c) := funext fun t => by
  by_cases m : t ∈ Ico (U.enter c) (U.leave c)
  · rw [indicator_of_mem m, indicator_of_mem (h.meets m).time, (h.meets m).ω_eq, (h.meets m).coords_eq]
  rw [indicator_of_notMem m, indicator_apply_eq_zero]
  exact fun l => by rw [not_not.1 (mt (Chart.exists_meets l) fun ⟨x, k⟩ => m (h.meets_iff.1 k).1), zero_smul]

theorem time_eq : U.time c = (U.leave c - U.enter c) * U.box.ω (U.point c) := by
  rw [time, E, ← integral_indicator (c.isOpen_times _).measurableSet, h.integrand fun _ => (1 : ℝ)]
  simp [h.enter_lt.le]

theorem total_eq {W : AtomicBall n N → ℝ} (w : ∀ B, W B ≠ 0 → U.density ≤ 19 / 10 * B.density ∧ B.density ≤ 19 / 10 * U.density) :
    c.total N W = (U.leave c - U.enter c) * W (U.ball c) := by
  have z : W 0 = 0 := by_contra fun z => U.density_pos.not_ge <| by
    simpa [AtomicBall.density_of_rank (B := (0 : AtomicBall n N)) (by simpa using c.dim_ne_zero.symm)] using (w 0 z).1
  rw [Tube.total_eq z, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ico (U.enter c) (U.leave c)) (c.isOpen_times _).measurableSet
    (fun t m => h.mem_times m.2), setIntegral_congr_fun measurableSet_Ico (g := fun _ => W (U.ball c)) fun t m => congrArg W (h.meets m).ball]
  · simp [h.enter_lt.le]
  · exact fun t m => by_contra fun z => m.2 (h.mem_Ico m.1 ((h.meets_enter.ball_eq h.z_eq m.1 (w _ z).1 (w _ z).2).trans h.meets_enter.ball))

end IsSharp

variable {F F' : Coord n → V}

theorem integrableOn (k : ContinuousOn F {x | x ∈ U.box}) (c : Chain n) :
    IntegrableOn (fun t => U.ω (c.ball N t) • F (U.coords (c.ball N t))) (c.times N.mod) := by
  have o := (c.isOpen_times N.mod).measurableSet
  by_cases m : c ∈ U.patch
  swap
  · exact integrableOn_zero.congr_fun (fun t l => by simp [not_not.1 (mt (exists_meets l) fun ⟨x, k⟩ => m k.patch)]) o
  rcases c.z_nonneg.eq_or_lt' with s | s
  · rw [← integrable_indicator_iff o, IsSharp.integrand ⟨m, s⟩]
    exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico
  obtain ⟨t, x, h⟩ := m
  have := ((h.integrable s k).comp_div s.ne').comp_sub_right t
  simp only [← h.integrand s, mul_div_cancel₀ _ s.ne', add_sub_cancel] at this
  exact this.integrableOn

theorem E_add (k : ContinuousOn F {x | x ∈ U.box}) (k' : ContinuousOn F' {x | x ∈ U.box}) (c) :
    U.E (fun x => F x + F' x) c = U.E F c + U.E F' c := by
  simp only [E, smul_add, integral_add (U.integrableOn k c) (U.integrableOn k' c)]

theorem E_sub (k : ContinuousOn F {x | x ∈ U.box}) (k' : ContinuousOn F' {x | x ∈ U.box}) (c) :
    U.E (fun x => F x - F' x) c = U.E F c - U.E F' c := by
  simp only [E, smul_sub, integral_sub (U.integrableOn k c) (U.integrableOn k' c)]

theorem E_sum {A : Type*} {s : Finset A} {F : A → Coord n → V} (k : ∀ a ∈ s, ContinuousOn (F a) {x | x ∈ U.box}) (c) :
    U.E (fun x => ∑ a ∈ s, F a x) c = ∑ a ∈ s, U.E (F a) c := by
  simp only [E, Finset.smul_sum, integral_finsetSum s fun a m => U.integrableOn (k a m) c]

theorem norm_E_le {M : ℝ} (h : ∀ t x, U.Meets c t x → ‖F x‖ ≤ M) : ‖U.E F c‖ ≤ M * U.time c := by
  rw [mul_comm, ← smul_eq_mul, ← E_const]
  refine norm_integral_le_of_norm_le (U.integrableOn (F := fun _ => M) continuousOn_const c)
    (ae_restrict_of_forall_mem (c.isOpen_times _).measurableSet fun t m => ?_)
  rcases eq_or_ne (U.ω (c.ball N t)) 0 with z | z
  · simp [z]
  obtain ⟨x, k⟩ := exists_meets m z
  rw [norm_smul_of_nonneg (U.ω_nonneg _), k.coords_eq]
  exact mul_le_mul_of_nonneg_left (h t x k) (U.ω_nonneg _)

end Chart

end Grand
