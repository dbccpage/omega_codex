import Gln.GaussianModel.AllRanks.Chart.Sheets
import Gln.GaussianModel.AllRanks.Chart.Atlas
import Gln.GaussianModel.AllRanks.Ample.Balls
import Gln.GaussianModel.AllRanks.Limit.BoundedSums

noncomputable section

namespace Grand

open MeasureTheory Matrix Tube Set Limit

variable {n : ℕ} {N : Window} {c : Chain n} {R R' t : ℝ} {x : Coord n} {B : AtomicBall n N}

namespace Tube

variable (n N) in
abbrev Index := (atlas n).Index × Datum.reps n N

variable (n N) in
def indices (R : ℝ) : Finset (Index n N) := (atlas n).upTo R ×ˢ .univ

theorem mem_indices {i : Index n N} : i ∈ indices n N R ↔ ((atlas n).box i.1).height ≤ R := by simp [indices, Atlas.mem_upTo]

theorem indices_mono (l : R ≤ R') : indices n N R ⊆ indices n N R' := fun _ h => mem_indices.2 ((mem_indices.1 h).trans l)

@[simps] def _root_.Grand.Chart.of (h : 3 ≤ N.size) (i : Index n N) : Chart n N := ⟨(atlas n).box i.1, i.2, h⟩

theorem Atlas.counted (A : Atlas n) : Counted fun i => (A.box i).height := by
  obtain ⟨C, h⟩ := A.card_le.exists_le
  refine .of_card 1 C fun T t s l => le_trans (Nat.cast_le.2 (Finset.card_le_card (t := A.upTo T) fun i m => ?_)) (by simpa [big_eq t] using h T)
  exact A.mem_upTo.2 (le_of_abs_le (l i m))

theorem counted_index : Counted fun i : Index n N => ((atlas n).box i.1).height :=
  (atlas n).counted.prod (Counted.of_finite (S := fun _ => 0)) .self (.const _)

theorem card_reps : (Datum.reps n N).card ≤ (N.size ^ (n * n)) ^ 2 := by
  classical
  let π := ((Int.castAddHom (ZMod N.size)).compLeft (Fin n)).toIntLinearMap
  refine (Finset.card_le_card_of_surjOn (s := .univ)
    (fun p : (Fin n → N.Cell n) × (Fin n → N.Cell n) => (⟨(Submodule.span ℤ (range p.1)).toAddSubgroup, of p.2⟩ : Datum n N)) fun d _ => ?_).trans_eq
    (by simp [pow_mul, sq])
  obtain ⟨j, b⟩ := (d.tors.toIntSubmodule.comap π).basisOfPid (Pi.basisFun ℤ (Fin n))
  have l : j ≤ n := by simpa using (b.linearIndependent.map' _ (Submodule.ker_subtype _)).fintype_card_le_finrank
  refine ⟨(fun i => if h : i.1 < j then π (b ⟨i, h⟩) else 0, of.symm d.cell), by simp, Datum.ext (le_antisymm ?_ fun a m => ?_) rfl⟩
  · refine (Submodule.span_le (p := d.tors.toIntSubmodule)).2 (range_subset_iff.2 fun i => ?_)
    dsimp only; split_ifs; exacts [(b _).2, zero_mem _]
  obtain ⟨u, rfl⟩ : ∃ u, π u = a := ⟨fun i => (a i).cast, by ext; simp [π]⟩
  rw [show u = _ from congrArg Subtype.val (b.sum_repr ⟨u, m⟩).symm]
  simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, Submodule.mem_toAddSubgroup]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castLE l, by simp⟩)

theorem bounded_indices {ι : Type*} {S T : ι → ℝ} {N : ι → Window} (s : Bounded S fun i => ((N i).size : ℝ)) (h : Bounded S T) :
    Bounded S fun i => ((indices n (N i) (T i)).card : ℝ) :=
  ((((atlas n).card_le.comp T).trans h).mul ((s.pow (n * n)).pow 2)).of_nonneg (fun _ => by positivity) fun i => by
    simp only [indices, Finset.card_product, Finset.card_univ, Fintype.card_coe]; norm_cast; exact Nat.mul_le_mul_left _ card_reps

def cover (N : Window) (R : ℝ) (B : AtomicBall n N) : ℝ := ∑ i ∈ indices n N R, i.2.1.sum ((atlas n).box i.1).ω B

theorem cover_eq_sum (h : 3 ≤ N.size) (R) (B : AtomicBall n N) : cover N R B = ∑ i ∈ indices n N R, (Chart.of h i).ω B := rfl

theorem Box.finite_support (b : Box n) (v : x.Valid) : (Function.support fun γ => b.ω (x.act γ)).Finite := by
  rcases (Function.support fun γ => b.ω (x.act γ)).eq_empty_or_nonempty with e | ⟨δ, z⟩
  · simp [e]
  refine ((turns n (2 * b.height * (2 * b.height))).finite_toSet.image (δ * ·)).subset fun γ w =>
    ⟨δ⁻¹ * γ, mem_turns (Box.heightLE (b.mem_of_ne (v.act δ) z)).1 ?_, by simp⟩
  simpa [Coord.act_act] using (Box.heightLE (b.mem_of_ne (v.act γ) w)).1

theorem Box.sum_reps (b : Box n) (f : FramedBall n N n) : ∑ d : Datum.reps n N, d.1.sum b.ω f.ball = f.coords.sum b.ω := by
  classical
  obtain ⟨s, hs⟩ := (b.finite_support f.proper.1).exists_finset_coe
  have k (d : Datum n N) : d.sum b.ω f.ball = ∑ γ ∈ s, if (f.datum.turn γ).atoms = d.atoms then b.ω (f.coords.act γ) else 0 := by
    rw [Datum.sum_ball, finsum_eq_sum_of_support_subset (s := s)]
    simp [hs]
  rw [Finset.sum_coe_sort (Datum.reps n N) fun d => d.sum b.ω f.ball, Coord.sum, finsum_eq_sum_of_support_subset _ hs.ge]
  simp only [k]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun γ _ => ?_)
  obtain ⟨d, ⟨m, e⟩, u⟩ := (f.datum.turn γ).existsUnique_rep
  rw [Finset.sum_eq_single_of_mem d m, ite_eq_left e]
  exact fun d' m z => ite_eq_right fun e => z (u d' ⟨m, e⟩)

theorem cover_ball (f : FramedBall n N n) : cover N R f.ball = ∑ i ∈ (atlas n).upTo R, f.coords.sum ((atlas n).box i).ω := by
  simp only [cover, indices, Finset.sum_product, Box.sum_reps]

theorem cover_nonneg (R) (B : AtomicBall n N) : 0 ≤ cover N R B := Finset.sum_nonneg fun _ _ => Datum.sum_nonneg _ (fun x _ => Box.nonneg _ x) B

theorem Box.heightLE_of_sum (b : Box n) {d : Datum n N} (h : d.sum b.ω B ≠ 0) : B.HeightLE (2 * b.height) := by
  obtain ⟨x, p, rfl, z⟩ := Datum.exists_of_sum_ne h
  exact (d.heightLE_ball p).2 ⟨1, by simpa using Box.heightLE (b.mem_of_ne p.1 z)⟩

theorem heightLE_of_cover (h : cover N R B ≠ 0) : B.HeightLE (2 * R) := by
  obtain ⟨i, m, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (Box.heightLE_of_sum _ z).mono (by linarith [mem_indices.1 m])

theorem cover_le_one (R) (B : AtomicBall n N) : cover N R B ≤ 1 := by
  rcases eq_or_ne (cover N R B) 0 with z | z
  · simp [z]
  obtain ⟨f, rfl, -⟩ := heightLE_of_cover z
  exact (cover_ball f).trans_le ((atlas n).sum_le_one f.proper.1 _)

theorem cover_eq_one (h : B.HeightLE R) (l : 2 * R ≤ R') : cover N R' B = 1 := by
  obtain ⟨f, rfl, h⟩ := h
  exact (cover_le_one _ _).antisymm (((cover_ball f).trans ((atlas n).sum_eq_one h)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (indices_mono l) fun _ _ _ => Datum.sum_nonneg _ (fun x _ => Box.nonneg _ x) _))

theorem height_lt {h : 3 ≤ N.size} {i} (z : (Chart.of h i).ω B ≠ 0) (l : B.HeightLE R) : ((atlas n).box i.1).height < 2 * R := by
  obtain ⟨x, p, rfl, w⟩ := Datum.exists_of_sum_ne z
  obtain ⟨γ, l⟩ := (Datum.heightLE_ball _ p).1 l
  exact (atlas n).height_lt w l

theorem exists_heightLE (h : B.rank = n) : ∃ R, B.HeightLE R := by
  obtain ⟨d, x, p, rfl⟩ := AtomicBall.exists_datum h
  have k {A : Matrix (Fin n) (Fin n) ℝ} (a : A.PosSemidef) : ∀ᶠ R in Filter.atTop, ∀ t, quad A t ≤ R * (t ⬝ᵥ t) :=
    (Filter.eventually_ge_atTop _).mono fun R l t =>
      (quad_le_of_diag a (Finite.le_ciSup fun i => A i i) t).trans (mul_le_mul_of_nonneg_right l (dot_nonneg t))
  obtain ⟨T, a, b, c⟩ := ((k p.posSemidef).and ((Filter.eventually_ge_atTop 1).and (Filter.eventually_ge_atTop x.density))).exists
  obtain ⟨R, u, v, w⟩ := ((k p.posSemidef).and ((k p.q').and (Filter.eventually_ge_atTop (T ^ (n + 2))))).exists
  exact ⟨R, (d.heightLE_ball p).2 ⟨1, x.act_one.symm ▸ ⟨⟨p.1, (one_le_pow₀ b).trans w,
    fun t => (Coord.lower_of_density p.posDef b a c t).trans (mul_le_mul_of_nonneg_right w (p.nonneg t)), u⟩, v⟩⟩⟩

theorem exists_mem_omega (h : c.InTube) (N) : ∃ R, c ∈ Omega N R := by
  obtain ⟨t, m, r⟩ := (c.inTube_iff N).1 h
  exact (exists_heightLE r).imp fun R l => ⟨t, m, l⟩

theorem measurableSet_heightLE (c : Chain n) (N R) : MeasurableSet {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R} := by
  classical
  convert measurableSet_support (Ample.measurable_ball (N := N) (F := fun B => if B.HeightLE R then 1 else 0) (fun B => ?_) c) using 1
  · ext; simp
  refine .ite ?_ measurable_const measurable_const
  by_cases r : B.rank = n
  swap
  · simp [fun a => mt (AtomicBall.HeightLE.rank_eq (B := B.move a) (R := R)) (by simpa)]
  obtain ⟨d, x, p, rfl⟩ := AtomicBall.exists_datum r
  have : Countable (GL (Fin n) ℤ) := (of.symm.injective.comp Units.val_injective).countable
  simp only [d.move_ball p, d.heightLE_ball (p.flow (Real.exp_pos _)), Coord.flow_act, ofPred_exists]
  refine .iUnion fun γ => OrdConnected.measurableSet ⟨fun a (ha : Coord.HeightLE _ _) b (hb : Coord.HeightLE _ _) u m => ?_⟩
  have v (a) := (p.act γ).1.flow (Real.exp_pos (2 * a)).le
  have k {a b} (l : a ≤ b) (t) : quad ((x.act γ).flow (Real.exp (2 * b))).Q t ≤ quad ((x.act γ).flow (Real.exp (2 * a))).Q t := by
    simpa [Coord.flow_flow, ← Real.exp_add] using (v a).flow_le (Real.one_le_exp (x := 2 * b - 2 * a) (by linarith)) t
  refine ⟨⟨v u, ha.one_le, fun t => (hb.lower t).trans (mul_le_mul_of_nonneg_left (k m.2 t) ha.pos.le), fun t => (k m.1 t).trans (ha.upper t)⟩,
    fun ξ => le_trans ?_ (hb.blur ξ)⟩
  have := quad_nonneg (p.act γ).q' ξ
  simp only [Coord.q'_flow, quad_smul]; gcongr; exact m.2

theorem exists_heightLE_subset (c : Chain n) (N R) : ∃ a b, {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R} ⊆ Icc a b := by
  by_cases m : c ∈ Omega N R
  swap
  · exact ⟨0, 0, fun t h => (m ⟨t, h⟩).elim⟩
  let S := {t // t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R}
  obtain ⟨t, a, h⟩ := id m
  have r := h.one_le
  have up (t : S) := t.2.2.shapeLE.density_le le_rfl
  have lo (t : S) : (R ^ n)⁻¹ ≤ (c.ball N t).density := (inv_le_iff_one_le_mul₀' (by positivity)).2 t.2.2.shapeLE.le_density
  have o : 0 < (R ^ n)⁻¹ := by positivity
  rcases c.z_nonneg.eq_or_lt' with s | s
  · have : Nonempty S := ⟨⟨t, a, h⟩⟩
    have L := ciInf_le ⟨_, forall_mem_range.2 lo⟩
    have U := le_ciSup ⟨_, forall_mem_range.2 up⟩
    obtain ⟨u, hu⟩ := exists_lt_of_ciInf_lt (lt_two_mul_self (o.trans_le (le_ciInf lo)))
    obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup (half_lt_self ((o.trans_le (lo u)).trans_le (U u)))
    obtain ⟨a, _, ha⟩ := exists_interval s u.2.1 u.2.2.rank_eq
    obtain ⟨_, b, hb⟩ := exists_interval s v.2.1 v.2.2.rank_eq
    have k (u v : S) (l : u.1 ≤ v) (d : (c.ball N v).density < 2 * (c.ball N u).density) : c.atoms N v = c.atoms N u := by
      rw [← c.points_ball N s u.2.1, ← c.points_ball N s v.2.1, (isSharp_of_z s N u).eq_of_density (isSharp_of_z s N v) (points_mono s v.2.1 l) d]
    exact ⟨a, b, fun t m => ⟨(le_total t u).elim (fun l => ((ha t).2 ⟨m.1, (k ⟨t, m⟩ u l (by linarith [L ⟨t, m⟩])).symm⟩).1) ((ha u).2 ⟨u.2.1, rfl⟩).1.trans,
      (le_total t v).elim ((hb v).2 ⟨v.2.1, rfl⟩).2.le.trans' fun l => ((hb t).2 ⟨m.1, k v ⟨t, m⟩ l (by linarith [U ⟨t, m⟩])⟩).2.le⟩⟩
  obtain ⟨f, e, h⟩ := h
  replace e := e.symm.trans f.ball_coords.symm
  obtain ⟨a, b, k⟩ := Coord.exists_flow_le (forms_ne_zero s f.proper e).1 (forms_ne_zero s f.proper e).2 (2 * R + R ^ n * (R ^ n) ^ 2)
  refine ⟨t + c.z * a, t + c.z * b, fun u ⟨_, l⟩ => ?_⟩
  suffices ‖f.coords.flow (Real.exp (2 * ((u - t) / c.z)))‖ ≤ 2 * R + R ^ n * (R ^ n) ^ 2 by
    constructor <;> linarith [(le_div_iff₀ s).1 (k _ this).1, (div_le_iff₀ s).1 (k _ this).2]
  rw [ball_eq_move s N t u, e, Datum.move_ball _ f.proper] at l
  have σp := Real.exp_pos (2 * ((u - t) / c.z))
  generalize Real.exp (2 * ((u - t) / c.z)) = σ at l σp ⊢
  have p := f.proper.flow σp
  obtain ⟨γ, l⟩ := (Datum.heightLE_ball _ p).1 l
  have z : 0 ≤ R ^ n * (R ^ n) ^ 2 := by positivity
  refine Coord.norm_le (by positivity) (fun i j => ((f.coords.abs_g_le i j).trans h.norm_le).trans (by linarith))
    (abs_entry_le p.q fun t => (quad_le_form (f.coords.flow σ).g _ p.q' t).trans ?_) fun i j => (abs_entry_le p.q' l.blur i j).trans (by linarith)
  rcases le_total 1 σ with w | w
  · exact ((h.flow_le w t).trans (h.upper t)).trans (mul_le_mul_of_nonneg_right (by linarith) (dot_nonneg t))
  refine (upper_of_lower p.posDef r (fun t => (h.lower t).trans ?_) t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_of_le (by linarith) ?_) (dot_nonneg t))
  · gcongr; simpa using h.le_flow σp w le_rfl t
  · gcongr; simpa using Coord.det_le l.posDef l.le_density

theorem volume_heightLE (c : Chain n) (N R) : volume {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R} ≠ ⊤ := by
  obtain ⟨a, b, h⟩ := exists_heightLE_subset c N R
  exact measure_ne_top_of_subset h (by simp)

theorem stay_eq (N R) (c : Chain n) : stay N R c = volume.real {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R} := by
  classical
  rw [stay, total_eq (ite_eq_right (mt AtomicBall.HeightLE.rank_eq (by simpa using c.dim_ne_zero.symm))),
    ← integral_indicator (c.isOpen_times _).measurableSet, ← integral_indicator_one (measurableSet_heightLE c N R)]
  simp [indicator_apply, ite_and]

theorem stay_nonneg (N R) (c : Chain n) : 0 ≤ stay N R c := by simp [stay_eq]

theorem stay_mono (l : R ≤ R') (c : Chain n) : stay N R c ≤ stay N R' c := by
  rw [stay_eq, stay_eq]; exact measureReal_mono (fun t h => ⟨h.1, h.2.mono l⟩) (volume_heightLE c N R')

theorem stay_of_notMem (h : c ∉ Omega N R) : stay N R c = 0 := by
  rw [stay_eq, eq_empty_of_forall_notMem (s := {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R}) fun t m => h ⟨t, m⟩, measureReal_empty]

theorem z_le_stay (h : c ∈ Omega N R) : c.z ≤ 2 * stay N (2 * R) c := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · linarith [stay_nonneg N (2 * R) c]
  obtain ⟨t, -, f, e, h⟩ := h
  have : Icc (t - c.z / 4) (t + c.z / 4) ⊆ {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE (2 * R)} := fun u m => ⟨mem_times_of_pos s _ u, by
    have k {v} (l : v ≤ c.z / 4) : Real.exp (2 * (v / c.z)) ≤ 2 := by
      rw [← Real.le_log_iff_exp_le two_pos]; linarith [Real.log_two_gt_d9, (div_le_iff₀ s).2 (by linarith : v ≤ 4⁻¹ * c.z)]
    rw [ball_eq_move s N t u, ← e, ← f.ball_coords, Datum.move_ball _ f.proper, Datum.heightLE_ball _ (f.proper.flow (Real.exp_pos _))]
    refine ⟨1, (Coord.act_one _).symm ▸ h.flow (Real.exp_pos _) (k (by linarith [m.2])) ?_⟩
    rw [← Real.exp_neg, ← mul_neg, ← neg_div]; exact k (by linarith [m.1])⟩
  have := measureReal_mono this (volume_heightLE c N _)
  rw [← stay_eq, Real.volume_real_Icc_of_le (by linarith)] at this; linarith

theorem abs_total_le {W : AtomicBall n N → ℝ} {M : ℝ} (h : ∀ B, W B ≠ 0 → B.HeightLE R) (l : ∀ B, |W B| ≤ M) (c : Chain n) :
    |c.total N W| ≤ M * stay N R c := by
  rw [total_eq (by_contra fun z => c.dim_ne_zero (by simpa using (h 0 z).rank_eq.symm)), stay_eq,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R}) (c.isOpen_times _).measurableSet
      (fun _ => And.left) fun t m => by_contra fun z => m.2 ⟨m.1, h _ z⟩]
  exact norm_setIntegral_le_of_norm_le_const (f := fun t => W (c.ball N t)) (volume_heightLE c N R).lt_top fun t _ => l _

theorem total_cover (h : 3 ≤ N.size) (R) (c : Chain n) : c.total N (cover N R) = ∑ i ∈ indices n N R, (Chart.of h i).time c := by
  rw [total_eq (by_contra fun z => c.dim_ne_zero (by simpa using (heightLE_of_cover z).rank_eq.symm))]
  simpa [cover_eq_sum h, Chart.E] using integral_finsetSum (indices n N R) fun i _ => (Chart.of h i).integrableOn (F := fun _ => (1 : ℝ)) continuousOn_const c

theorem stay_le_sum (h : 3 ≤ N.size) (R) (c : Chain n) : stay N R c ≤ ∑ i ∈ indices n N (2 * R), (Chart.of h i).time c := by
  have i := integrable_finsetSum (indices n N (2 * R)) fun i _ => (Chart.of h i).integrableOn (F := fun _ => (1 : ℝ)) continuousOn_const c
  simp only [smul_eq_mul, mul_one, ← cover_eq_sum] at i
  rw [← total_cover, total_eq (by_contra fun z => c.dim_ne_zero (by simpa using (heightLE_of_cover z).rank_eq.symm)), stay_eq]
  refine le_trans ?_ (setIntegral_mono_set i (.of_forall fun _ => cover_nonneg _ _)
    (LE.le.eventuallySubset (s := {t | t ∈ c.times N.mod ∧ (c.ball N t).HeightLE R}) fun _ => And.left))
  rw [setIntegral_congr_fun (measurableSet_heightLE c N R) (g := fun _ => 1) fun t m => cover_eq_one m.2 le_rfl]; simp

theorem sum_le_stay (h : 3 ≤ N.size) (R) (c : Chain n) : ∑ i ∈ indices n N R, (Chart.of h i).time c ≤ stay N (2 * R) c := by
  simpa [total_cover h] using le_of_abs_le (abs_total_le (M := 1) (fun B => heightLE_of_cover (N := N) (R := R))
    (fun B => (abs_of_nonneg (cover_nonneg _ B)).trans_le (cover_le_one _ B)) c)

theorem exists_chart (h : 3 ≤ N.size) (m : t ∈ c.times N.mod) (l : (c.ball N t).HeightLE R) :
    ∃ i ∈ indices n N (2 * R), ∃ x, (Chart.of h i).Meets c t x ∧ (Chart.of h i).box.ω x ≠ 0 := by
  obtain ⟨i, a, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero (cover_eq_sum h _ _ ▸ (cover_eq_one l le_rfl).trans_ne one_ne_zero)
  exact ⟨i, a, (Chart.exists_meets m z).imp fun x k => ⟨k, k.ω_eq ▸ z⟩⟩

theorem exists_time_pos (h : 3 ≤ N.size) (m : c ∈ Omega N R) : ∃ i ∈ indices n N (2 * (2 * R)), 0 < (Chart.of h i).time c := by
  rcases c.z_nonneg.eq_or_lt' with s | s
  · obtain ⟨t, m, l⟩ := m
    obtain ⟨i, a, x, k, z⟩ := exists_chart h m (l.mono (by linarith [l.one_le] : R ≤ 2 * R))
    refine ⟨i, a, ?_⟩
    rw [Chart.IsSharp.time_eq ⟨k.patch, s⟩, Chart.point, ← k.eq_mk s]
    exact mul_pos (sub_pos.2 (Chart.IsSharp.enter_lt ⟨k.patch, s⟩)) ((Box.nonneg _ x).lt_of_ne' z)
  · exact Finset.exists_lt_of_sum_lt (by rw [Finset.sum_const_zero]; linarith [z_le_stay m, stay_le_sum h (2 * R) c])

end Tube

end Grand
