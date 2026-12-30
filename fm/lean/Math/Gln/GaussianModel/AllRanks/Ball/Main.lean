import Gln.GaussianModel.AllRanks.Ball.Defs
import Gln.GaussianModel.AllRanks.Ball.Ends
import Gln.GaussianModel.AllRanks.Ball.Measure

noncomputable section
namespace Grand.Ball
open Filter Topology Set MeasureTheory CompactlySupportedFunctions

variable {X : Type*} [Space X] {r s t : ℝ}

theorem Good.push {σ : Meas X} (g : Good σ) (k) : Good (push k σ) where
  linked φ := (P_push g.linked k φ).1
  nonneg p x := (P_push g.linked k _).2 ▸ g.nonneg (φ := sc k _) (fun _ => p _) _
  even := by rw [push_push, mul_comm, ← push_push, g.even]
  pos d := by simpa [Δ_dil _ d, conv_dil, dil_dil] using g.pos (dil_mem k d)

theorem rad_factor (l : s ≤ t) : ∃ ρ, ‖ρ‖ ≤ 1 ∧ rad X s ⊚ ρ = rad X t := by
  obtain e | ⟨J, a, p, b, q, rfl, rfl⟩ := rad_mul (X := X) l
  · exact ⟨_, (isRad_rad t).norm_le, e⟩
  · exact ⟨_, J.norm_gauss (b - a), by rw [J.rad_τ p, J.rad_τ q, J.gauss_mul p (sub_nonneg.2 ((J.τ_mono.le_iff_le p q).1 l)), add_sub_cancel]⟩

theorem rad_semi (s t) : ∃ r ≥ max s t, rad X s ⊚ rad X t = rad X r := by
  wlog l : s ≤ t generalizing s t
  · rw [max_comm, mul_swap]; exact this t s (le_of_not_ge l)
  rw [max_eq_right l]
  obtain e | ⟨J, a, p, b, q, rfl, rfl⟩ := rad_mul (X := X) l
  · exact ⟨t, le_rfl, e⟩
  · exact ⟨_, (J.τ_mono q (add_pos p q) (lt_add_of_pos_left b p)).le, by rw [J.rad_τ p, J.rad_τ q, J.rad_τ (add_pos p q), J.gauss_mul p q.le]⟩

variable (X) in
def shell (s t : ℝ) : Measure (V X) := meas (rad X s - rad X (max s t))

theorem shell_eq (l : s ≤ t) : shell X s t = meas (rad X s - rad X t) := by rw [shell, max_eq_right l]
theorem shell_zero (l : t ≤ s) : shell X s t = 0 := by rw [shell, max_eq_left l, sub_self, meas_zero]

variable (X) in
def move (k : ℚˣ) (r : ℝ) : ℝ := time (push k (rad X r))

theorem rad_move (k r) : rad X (move X k r) = push k (rad X r) := ((isRad_rad r).push k).rad_time
theorem move_one (r) : move X 1 r = r := by simp [move]
theorem move_mul (k l r) : move X (k * l) r = move X k (move X l r) := by rw [move, move, rad_move, push_push]

theorem move_mono (k) : StrictMono (move X k) := Monotone.strictMono_of_injective (fun s t l => Good.time_le (by simpa using (good_rad (X := X) l).push k))
  (Function.LeftInverse.injective (g := move X k⁻¹) fun r => by rw [← move_mul, inv_mul_cancel, move_one])

theorem level_act {e : Idem X} (l : level e = r) (k) : level (Idem.act k e) = move X k r := by
  obtain ⟨a, b⟩ := (level_mem.1 ⟨l.ge, l.le⟩).1
  rw [level_eq (by simpa) (by simpa), move, rad_level l]; rfl

theorem shell_dense {U : Set (V X)} (o : IsOpen U) (n : U.Nonempty) (s) : ∃ t, shell X s t U ≠ 0 := by
  obtain ⟨b, m⟩ := n
  obtain ⟨K, m, sub⟩ := exists_nhds_half_neg ((continuous_add_const b).tendsto' 0 b (zero_add b) (o.mem_nhds m))
  obtain ⟨φ, p, z, -, small⟩ := exists_small m
  obtain ⟨C, k⟩ := (isRad_rad (X := X) s).tame.len_le p z m (Space.L.tor (-b)) 0
  obtain ⟨t, l, big⟩ := ((eventually_ge_atTop s).and (eventually_gt_atTop (s + C))).exists
  obtain ⟨ρ, le, e⟩ := rad_factor (X := X) l
  have := k (dirac 0 - ρ) ((norm_sub_le_of_le (norm_dirac_le (0 : X)) le).trans (by norm_num))
  rw [mul_diff, mul_unit, e, len_sub, time_rad, time_rad] at this
  refine ⟨t, fun null => absurd (this (good_rad l) fun u i => ?_) (by linarith)⟩
  rw [pt_tor, ← map_add, (good_rad l).P_tor, ← shell_eq l]
  refine (integral_eq_zero_of_ae ((measure_eq_zero_iff_ae_notMem.1 null).mono fun v n => by_contra fun z => n ?_)).le
  have : u + -b + v - u + b ∈ U := sub _ (small _ z) u i
  convert this using 1; abel

theorem Jump.image_τ (J : Jump X) (p : 0 < t) : J.τ '' Ioi 0 = {s | Disjoint (uIcc (J.τ t) s) {r : ℝ | ∃ e : Idem X, level e = r}} := by
  have ball {e : Idem X} {a b : ℝ} (m : level e ∈ Icc (a : EReal) b) : ¬Disjoint (uIcc a b) {r : ℝ | ∃ e : Idem X, level e = r} :=
    let ⟨n, i⟩ := level_mem.1 m; not_disjoint_iff.2 ⟨_, Icc_subset_uIcc i, e, level_eq n.1 n.2⟩
  refine subset_antisymm ?_ fun s d => J.exists_τ (lt_of_not_ge fun l => ball ⟨l, (J.lo_lt p).le⟩ (uIcc_comm _ s ▸ d)) (lt_of_not_ge fun l => ball ⟨(J.lt_hi p).le, l⟩ d)
  rintro _ ⟨s, q, rfl⟩
  refine disjoint_left.2 fun r m ⟨e, k⟩ => ?_
  have : (r : EReal) ∈ Ioo (level J.lo) (level J.hi) :=
    (ordConnected_Ioo.preimage_mono EReal.coe_strictMono.monotone).uIcc_subset ⟨J.lo_lt p, J.lt_hi p⟩ ⟨J.lo_lt q, J.lt_hi q⟩ m
  rw [← k] at this
  exact J.cov.2 (level_mono.lt_iff_lt.1 this.1) (level_mono.lt_iff_lt.1 this.2)

theorem shell_group {e : Idem X} (k : level e = r) :
    ∃ H : AddSubgroup (V X), (∀ s, ∀ᵐ u ∂shell X s r, u ∈ H) ∧ ∀ u ∈ H, ∀ s t, r ≤ s → (shell X s t).map (u + ·) = shell X s t := by
  refine ⟨{ carrier := {u | e.1 + tor u = e}, zero_mem' := by simp, add_mem' := fun (a : _ = _) (b : _ = _) => by simp [← add_assoc, a, b],
            neg_mem' := fun (a : _ = _) => by simpa [e.2.neg, tor_neg] using congr(-$a) }, fun s => ?_, fun u (m : _ = _) s t l => ?_⟩
  · obtain l | l := le_total r s
    · simp [shell_zero l]
    · rw [shell_eq l]
      exact (good_rad l).ae_mem ((under_rad ((EReal.coe_le_coe l).trans k.ge)).sub (under_rad k.ge)) (by simp [(isRad_rad _).one])
  · have key {s} (l : r ≤ s) : dirac (tor u) ⊚ rad X s = rad X s := by rw [← mul_rad (k.trans_le (EReal.coe_le_coe l)), ← mul_mul, dirac_mul_dirac, add_comm, m]
    exact (good_rad (le_max_left s t)).map_add (by rw [mul_diff, key l, key (le_max_of_le_left l)])

theorem shell_free {u : V X} (k : ∀ s t, (shell X s t).map (u + ·) = shell X s t) : u = 0 := by
  have : tor u = 0 := eq_of_forall fun h => by
    have key (s t) : rad X s (T (tor u) h - h) = rad X (max s t) (T (tor u) h - h) := by
      have := DFunLike.congr_fun ((mul_swap ..).trans ((good_rad (le_max_left s t)).mul_eq (k s t))) h
      simp at this ⊢; linarith
    have const (s) : rad X s (T (tor u) h - h) = rad X 0 (T (tor u) h - h) := by rw [key s 0, key 0 s, max_comm]
    simpa [sub_eq_zero] using (tendsto_nhds_unique ((rad_bot _).congr const) tendsto_const_nhds).trans (tendsto_nhds_unique tendsto_const_nhds ((rad_top _).congr const))
  exact Space.L.eq_zero (this.trans zero_eq.symm)

variable (X) in
def radii : Radii (Space.n X) where
  green := shell X
  finite _ _ := inferInstanceAs (IsFiniteMeasureOnCompacts (meas _))
  green_add a b := by
    rw [shell_eq a, shell_eq b, shell_eq (a.trans b)]
    refine (eq_of_lintegral fun φ p => ?_).symm
    simp only [lintegral_add_measure, ← ofReal_integral_eq_lintegral_ofReal φ.integrable (.of_forall p)]
    rw [← ENNReal.ofReal_add (integral_nonneg p) (integral_nonneg p)]; simp [(good_rad a).integral_eq, (good_rad b).integral_eq, (good_rad (a.trans b)).integral_eq]
  green_eq_zero := shell_zero
  length := ⟨gauge _, (gauge_nonneg _).profile, gauge_pos _, fun s t l => by rw [shell_eq l, (good_rad l).integral_eq, ← len_def, len_sub, time_rad, time_rad]⟩
  le_length c := (meas_le_len c).imp fun C k s t u => (le_total t s).elim (by simp [shell_zero ·]) fun l => by simpa only [shell_eq l, len_sub, time_rad] using k.2 _ (good_rad l) u
  length_le m := (len_le_meas m).imp fun c k => ⟨k.1, fun s t => le_trans (by rw [len_sub, time_rad, time_rad]; gcongr; exacts [k.1.le, le_max_right ..]) (k.2 _ (good_rad (le_max_left s t)))⟩
  posDef {φ} s t a b := by
    have g := good_rad (X := X) (le_max_left s t)
    exact ((norm_nonneg _).trans (g.norm_cor ⟨⟨φ, a⟩, b⟩)).trans_eq ((g.integral_eq _).symm.trans (integral_congr_ae (.of_forall (cor_apply _ _))))
  balls := {r | ∃ e : Idem X, level e = r}
  group := fun ⟨_, k⟩ => shell_group k
  free := shell_free
  act := move X
  act_one := move_one
  act_neg r := (congrArg time (isRad_rad r).even).trans (time_rad r)
  act_mul := move_mul
  act_mono := move_mono
  act_add {k l m r} := fun ⟨e, v⟩ s => by
    simpa [level_mono.monotone.map_max, level_act v] using level_mono.monotone (Idem.act_add_le (e := e) s (le_max_left ..) (le_max_right ..))
  green_act k s t := by
    rw [shell, shell, ← (move_mono k).monotone.map_max, rad_move, rad_move, ← map_sub]
    exact (good_rad (le_max_left s t)).map_smul ((good_rad (le_max_left s t)).push k)
  gap {r} n := by
    obtain ⟨J, t, p, rfl⟩ := (rad_cases X r).resolve_left n
    refine ⟨J.E.toGraph, J.τ, J.τ_mono, J.image_τ p, fun k t p => by rw [move, J.rad_τ p, J.push_gauss p]; rfl, fun s p t q => ?_⟩
    obtain l | l := le_total t s
    · simp [shell_zero (J.τ_mono.monotoneOn q p l), between, Ioc_eq_empty_of_le l]
    rw [shell_eq (J.τ_mono.monotoneOn p q l), J.rad_τ p, J.rad_τ q]
    refine eq_of_lintegral fun φ nn => ?_
    obtain ⟨-, m, e⟩ := J.P_gauss nn p l
    rw [← J.E.potentialZeroEqLintegral nn.profile p l, ← e, (J.good_gauss p l).integral_eq, ← (m 0).1, add_zero]; rfl
  dense := shell_dense

theorem exists_green (X : Type*) [Space X] : Nonempty (Green X) :=
  ⟨radii X, rad X, fun r => (isRad_rad r).pos, fun r => (isRad_rad r).one, fun r => (isRad_rad r).even, rad_bot, rad_top, good_rad,
    fun φ u l => ((good_rad l).P_tor φ u).trans (by rw [← shell_eq l]; rfl), rad_semi, rad_dom⟩

end Grand.Ball
