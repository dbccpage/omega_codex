import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Defs
import Gln.GaussianModel.AllRanks.EntryTimes.Main

noncomputable section
namespace FormsAsCovers.Boundary
open Grand Grand.Entry Grand.Limit Grand.𝔸 Set Filter Topology
variable {n N M : ℕ} {P : Type} {c : Chain n} {w t τ s : ℝ}

theorem fibre_nonneg (c : Chain n) (N) : 0 ≤ fibre c N := add_nonneg c.z_nonneg (c.fibreWeight_nonneg N)

theorem z_le_fibre (c : Chain n) (N) : c.z ≤ fibre c N := le_add_of_nonneg_right (c.fibreWeight_nonneg N)

theorem chain_zp_le_fibre (c : Chain n) (N) : c.zp N ≤ fibre c N := le_add_of_nonneg_left c.z_nonneg

theorem fibre_le_of_dvd (c : Chain n) (d : N ∣ M) (h : M ≠ 0) : fibre c N ≤ fibre c M := by
  obtain ⟨k, rfl⟩ := d
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
  obtain s | p := z_cases c
  · have := c.anomaly_mul (k := N) (l := k) (mod_cast a) (mod_cast b)
    rw [← Nat.cast_mul, c.anomaly_nat h, c.anomaly_nat a, c.anomaly_nat b, s] at this
    unfold fibre; linarith [c.fibreWeight_nonneg k]
  · simp [fibre, atom_zp_eq_zero_of_z_pos p]

namespace Tiny
variable {c : P → Chain n} {u v : P → ℝ}

theorem exists_pos : Tiny c u → ∃ N ≠ 0, ∃ C > 0, ∀ p, |u p| ≤ C * fibre (c p) N
  | ⟨N, h, C, l⟩ => ⟨N, h, max C 1, by positivity, fun p => (l p).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (fibre_nonneg ..))⟩

theorem of_le : Tiny c u → (∀ p, |v p| ≤ u p) → Tiny c v
  | ⟨N, h, C, l⟩, k => ⟨N, h, C, fun p => (k p).trans ((le_abs_self _).trans (l p))⟩

protected theorem abs (h : Tiny c u) : Tiny c fun p => |u p| := by simpa only [Tiny, abs_abs] using h

theorem congr (h : Tiny c u) (e : ∀ p, u p = v p) : Tiny c v := funext e ▸ h

protected theorem fibre (h : N ≠ 0) : Tiny c fun p => fibre (c p) N := ⟨N, h, 1, fun p => by simp [abs_of_nonneg (fibre_nonneg ..)]⟩

protected theorem zero : Tiny c fun _ => 0 := ⟨1, one_ne_zero, 0, by simp⟩

protected theorem add (h : Tiny c u) (k : Tiny c v) : Tiny c fun p => u p + v p := by
  obtain ⟨N, a, C, _, h⟩ := h.exists_pos
  obtain ⟨M, b, D, _, k⟩ := k.exists_pos
  have z := mul_ne_zero a b
  exact ⟨_, z, C + D, fun p => by
    grw [abs_add_le, h, k, add_mul, fibre_le_of_dvd _ (dvd_mul_right N M) z, fibre_le_of_dvd _ (dvd_mul_left M N) z]⟩

theorem mul : Tiny c u → ∀ r : ℝ, Tiny c fun p => r * u p
  | ⟨N, h, C, l⟩, r => ⟨N, h, |r| * C, fun p => by grw [abs_mul, l, mul_assoc]⟩

protected theorem neg (h : Tiny c u) : Tiny c fun p => -u p := by simpa using h.mul (-1)

protected theorem sub (h : Tiny c u) (k : Tiny c v) : Tiny c fun p => u p - v p := by simpa [sub_eq_add_neg] using h.add k.neg

protected theorem sum {ι : Type*} (s : Finset ι) {u : ι → P → ℝ} (h : ∀ i, Tiny c (u i)) : Tiny c fun p => ∑ i ∈ s, u i p := by
  induction s using Finset.cons_induction with
  | empty => simpa using Tiny.zero
  | cons i s _ ih => simpa using (h i).add ih

end Tiny

namespace Half

def IsLargeOrder (c : Chain n) : Prop := ∃ k h, Gauged c k h

theorem exists_gauged [Divisors P] {c : P → Chain n} (h : HasUnits c) : ∃ k, ∃ C > 0, ∀ p, Gauged (c p) k (C * majorant p) := by
  obtain ⟨k, C, h⟩ := h.bound
  refine ⟨k, max C 1, by positivity, fun p => ?_⟩
  have := majorant_pos p
  refine ⟨by positivity, fun φ => ?_⟩
  have := φ.gauge_nonneg k
  grw [h, ← le_max_left]; exact le_of_eq (by ring)

theorem isGauged [Divisors P] {c : P → Chain n} (h : HasUnits c) (p : P) : IsLargeOrder (c p) :=
  have ⟨_, _, _, g⟩ := exists_gauged h; ⟨_, _, g p⟩

section Window
variable {N : Window} {A : Atoms c N} {φ : Test (Fin n) ℝ}

theorem exists_moderate (hw : 0 < w) (N : Window) : ∃ R : ℝ, 2 ≤ R ∧ N.size ≤ R ∧
    ∀ {c : Chain n} {A : Atoms c N} {t}, t < A.stop w → t ∈ c.times N.mod ∧ Moderate R (c.ball N t) := by
  obtain ⟨R, a, b, d, e⟩ := ((eventually_ge_atTop (2 : ℝ)).and <| (eventually_ge_atTop (N.size : ℝ)).and <|
    (eventually_ge_atTop w).and (eventually_ge_atTop (N.size / w))).exists
  refine ⟨R, a, b, fun {c A t} l => ?_⟩
  obtain ⟨i, s, m⟩ := (A.le_stop hw).1 le_rfl
  exact ⟨i l, m.moderate (i l) l (by grw [spread_mono c l.le, s, d]) b ((div_le_iff₀ hw).1 e)⟩

theorem continuous_age (a : A) : Continuous (A.age · a) := by unfold Atoms.age; split_ifs <;> fun_prop

theorem abs_le_seminorm (φ : Test (Fin n) ℝ) (k : ℕ) (x : N.Point n) : |φ (N.point x)| ≤ φ.seminorm k * ((1 + ‖x.1‖) ^ k)⁻¹ :=
  (le_mul_inv_iff₀' (by positivity)).2 (φ.le_seminorm k (N.point x))

theorem exists_growth (hw : 0 < w) (N : Window) (k : ℕ) : ∃ (m : ℕ) (C : ℝ), ∀ {c : Chain n} {A : Atoms c N} {h τ}, Gauged c k h →
    τ ≤ A.stop w → ∀ s : Finset A, ∑ a ∈ s, A.age τ a / (1 + ‖(A.addr a).1‖) ^ m ≤ C * h := by
  obtain ⟨R, a, b, H⟩ := exists_moderate (n := n) hw N
  obtain ⟨m, K⟩ := (eventually_sum_age_le n k).exists
  refine ⟨m, R ^ m, fun {c A h τ} g l s => ?_⟩
  exact le_of_tendsto (x := 𝓝[<] τ) (continuous_finsetSum s fun a _ => (continuous_age a).div_const _).continuousWithinAt
    (eventually_nhdsWithin_of_forall fun t o => have o := H (lt_of_lt_of_le o l); K A g a b o.1 o.2 s)

theorem summable_age (hw : 0 < w) (g : IsLargeOrder c) (l : τ ≤ A.stop w) (φ : Test (Fin n) ℝ) :
    Summable fun a => φ (N.point (A.addr a)) * A.age τ a := by
  obtain ⟨k, h, g⟩ := g
  obtain ⟨m, C, H⟩ := exists_growth (n := n) hw N k
  refine ((summable_of_sum_le (fun a => div_nonneg (A.age_nonneg τ a) (by positivity)) (H g l)).mul_left (φ.seminorm m)).of_norm_bounded fun a => ?_
  have := A.age_nonneg τ a
  grw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this, abs_le_seminorm φ m]
  exact le_of_eq (by ring)

def sum (A : Atoms c N) (τ : ℝ) (φ : Test (Fin n) ℝ) : ℝ := φ 0 * τ + ∑' a, φ (N.point (A.addr a)) * A.age τ a

theorem exists_before_sub_uniform (hw : 0 < w) (n : ℕ) (N : Window) : ∃ C ≥ 0, ∀ {c : Chain n} {A : Atoms c N} {t} {φ : Test (Fin n) ℝ}, N.Fits φ →
    IsLargeOrder c → t < A.stop w → |c.before N.mod t φ - sum A t φ| ≤ C * φ.seminorm (n + n + 2) * c.z := by
  obtain ⟨R, a, b, H⟩ := exists_moderate (n := n) hw N
  obtain ⟨C, _, K⟩ := exists_before_sub_le n
  refine ⟨C * R ^ (n + n + 3) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))), by positivity, fun {c A t φ} fits g l => ?_⟩
  rw [sum, ← sub_sub, mul_assoc _ _ c.z]
  exact K A (by linarith) b (H l).1 (H l).2 fits ((summable_age hw g l.le φ).abs.congr fun a => by simp [abs_of_nonneg (A.age_nonneg t a)])

theorem exists_before_sub (hw : 0 < w) (fits : N.Fits φ) : ∃ C ≥ 0, ∀ {c : Chain n} {A : Atoms c N} {t}, IsLargeOrder c → t < A.stop w →
    |c.before N.mod t φ - sum A t φ| ≤ C * c.z :=
  have ⟨_, h, H⟩ := exists_before_sub_uniform hw n N
  ⟨_, mul_nonneg h (φ.seminorm_nonneg _), H fits⟩

theorem exists_sum_sub (hw : 0 < w) (N : Window) (φ : Test (Fin n) ℝ) : ∃ C ≥ 0, ∀ {c : Chain n} {A : Atoms c N} {t τ}, IsLargeOrder c → t ≤ τ →
    τ ≤ A.stop w → |sum A τ φ - sum A t φ| ≤ C * (τ - t) := by
  classical
  obtain ⟨R, a, b, H⟩ := exists_moderate (n := n) hw N
  have := φ.seminorm_nonneg (n + n + 2)
  refine ⟨|φ 0| + φ.seminorm (n + n + 2) * 2 ^ (n + n + 2) * (R ^ n * (2 * (2 * R + 1) ^ (n + n))), by positivity, fun {c A t τ} g l k => ?_⟩
  have d := sub_nonneg.2 l
  have S := (summable_age hw g k φ).hasSum.sub (summable_age hw g (l.trans k) φ).hasSum
  grw [sum, sum, add_sub_add_comm, abs_add_le, ← mul_sub, abs_mul, abs_of_nonneg d, add_mul]
  refine add_le_add le_rfl (le_of_tendsto' (Tendsto.abs S) fun s => ?_)
  obtain ⟨r, o, all⟩ : ∃ r < τ, ∀ a ∈ s.filter (A.time · < τ), A.time a ≤ r := ((eventually_mem_nhdsWithin (a := τ) (s := Iio τ)).and
    (eventually_nhdsWithin_of_eventually_nhds ((eventually_all_finset _).2 fun a m => eventually_ge_nhds (Finset.mem_filter.1 m).2))).exists
  have M := H (o.trans_le k)
  grw [← A.sum_length_le b M.1 M.2 (s := s.filter (A.time · < τ)) fun a m _ _ => all a m, Finset.abs_sum_le_sum_abs, Finset.mul_sum,
    Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_le_sum fun a m => ?_
  split_ifs with h
  · have e : |A.age τ a - A.age t a| ≤ τ - t := by unfold Atoms.age; split_ifs <;> grind
    have len := A.length_le (y := 1) (τ := r) (a := a) zero_le_one (by simpa using A.quad_le_one fun _ => all a (by simp [m, h]))
    have := A.length_nonneg r a
    grw [← mul_sub, abs_mul, e, abs_le_seminorm φ (n + n + 2), mul_assoc _ (2 ^ _)]
    gcongr
    rw [← inv_pow, ← inv_pow, ← mul_pow]
    gcongr
    field_simp; linarith [norm_nonneg (A.addr a).1]
  · simp [Atoms.age, not_lt.1 h, l.trans (not_lt.1 h)]

end Window

def atomsOf (c : Chain n) (D : ℕ) [NeZero D] : Atoms c (.of D 1) := ((Classical.arbitrary (Atoms c (.int 1))).exists_stop_eq D).choose

theorem stop_atomsOf (c : Chain n) (D : ℕ) [NeZero D] : (atomsOf c D).stop w = stopTime c w :=
  ((Classical.arbitrary (Atoms c (.int 1))).exists_stop_eq D).choose_spec w

theorem le_stopTime (hw : 0 < w) (D : ℕ) [NeZero D] :
    τ ≤ stopTime c w ↔ Iio τ ⊆ c.times 1 ∧ spread c τ ≤ w ∧ (atomsOf c D).Misses τ w 0 := stop_atomsOf c D ▸ (atomsOf c D).le_stop hw

theorem mem_times (hw : 0 < w) (l : t < stopTime c w) : t ∈ c.times 1 := ((le_stopTime hw 1).1 le_rfl).1 l

theorem exists_atoms_reparam_le_stop (hw : 0 < w) (l : t < stopTime c w) (N : Window) : ∃ A : Atoms c N, c.modulusChangeTime 1 N.mod t ≤ A.stop w := by
  have m := mem_times hw l
  obtain ⟨-, sp, -⟩ := (le_stopTime hw 1).1 l.le
  have low : Iio (c.modulusChangeTime 1 N.mod t) ⊆ c.times N.mod := fun r h => c.isLowerSet_times _ (le_of_lt h) (c.timeChange_mem_times _ _ m)
  obtain s | p := z_cases c
  · refine ⟨Classical.arbitrary _, (Atoms.le_stop _ hw).2 ⟨low, (spread_of_sharp s _).trans_le hw.le, (Atoms.misses_of_sharp _ s).2 ?_⟩⟩
    exact fun r h _ v g f => (Atoms.misses_of_sharp _ s).1 ((le_stopTime hw 1).1 le_rfl).2.2 t l m v
      (c.group_timeChange 1 N.mod m ▸ c.group_mono _ h.le g) (lattice_le_of_dvd (one_dvd _) f)
  obtain ⟨j, b, e, h, H, H'⟩ := (atomsOf c 1).blurred p
  rw [c.timeChange_eq_of_z_pos _ _ p] at low ⊢
  refine ⟨.ofBlurred h N, (Atoms.le_stop _ hw).2 ⟨low, sp, (Atoms.misses_of_blurred (.ofBlurred h N) p (.refl _) (fun _ => rfl)
    fun _ => quad_eq_exp h N).2 fun a z => ?_⟩⟩
  simpa using (Atoms.misses_of_blurred _ p e H H').1 ((le_stopTime hw 1).1 l.le).2.2 (N.mod • a) (smul_ne_zero (NeZero.ne _) z)

theorem reparam_sub_le_sub (M : ℕ) [NeZero M] (l : t ≤ τ) (m : τ ∈ c.times 1) : c.modulusChangeTime 1 M τ - c.modulusChangeTime 1 M t ≤ τ - t := by
  rw [Chain.modulusChangeTime, Chain.modulusChangeTime, c.time_sub M (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)]
  conv_rhs => rw [← c.time_radius m, ← c.time_radius (c.isLowerSet_times 1 l m),
    c.time_sub 1 (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)]
  obtain s | p := z_cases c
  · have := (c.beginsSharp s).ae_mem (c.atomic_radius m) (c.radius 1 t)
    rw [(c.beginsSharp s).measure_zeroAtom M (c.atomic_radius m) this, (c.beginsSharp s).measure_zeroAtom 1 (c.atomic_radius m) this]
    exact MeasureTheory.measureReal_mono (fun x h => ⟨h.1, lattice_le_of_dvd (one_dvd _) h.2⟩) (Chain.isCompact_box _ _).measure_lt_top.ne
  · have e (M) [NeZero M] := c.time_sub M (c.atomic_radius m) ((c.strictMonoOn_radius 1).monotoneOn (c.isLowerSet_times 1 l m) m l)
    rw [← e, ← e]
    change c.modulusChangeTime 1 M τ - c.modulusChangeTime 1 M t ≤ c.modulusChangeTime 1 1 τ - c.modulusChangeTime 1 1 t
    simp only [c.timeChange_eq_of_z_pos _ _ p, le_rfl]

theorem exists_before_sub_before (hw : 0 < w) (φ : Test (Fin n) ℝ) : ∃ C ≥ 0, ∀ {c : Chain n} {t τ}, IsLargeOrder c → t ≤ τ → τ < stopTime c w →
    |c.before 1 τ φ - c.before 1 t φ| ≤ C * (τ - t + c.z) := by
  obtain ⟨N, fits, -⟩ := Chain.exists_fits φ 1
  obtain ⟨C, _, H⟩ := exists_before_sub hw fits
  obtain ⟨D, _, K⟩ := exists_sum_sub hw N φ
  refine ⟨2 * C + D, by positivity, fun {c t τ} g l k => ?_⟩
  obtain ⟨r, o, o'⟩ := exists_between k
  obtain ⟨A, h⟩ := exists_atoms_reparam_le_stop hw o' N
  have m := mem_times hw k
  have m' := mem_times hw (l.trans_lt k)
  replace h := (c.strictMonoOn_timeChange 1 N.mod m (mem_times hw o') o).trans_le h
  have le := (c.strictMonoOn_timeChange 1 N.mod).monotoneOn m' m l
  have a := H g h
  have b := H g (le.trans_lt h)
  have d := K g le h.le
  grw [reparam_sub_le_sub _ l m] at d
  rw [c.before_timeChange _ _ m] at a
  rw [c.before_timeChange _ _ m'] at b
  have := c.z_nonneg
  rw [abs_le] at *
  constructor <;> nlinarith

theorem image_radius (i : Iio τ ⊆ c.times 1) : c.radius 1 '' Iio τ = {s | c.Atomic s ∧ c.time 1 s < τ} :=
  Set.ext fun s => ⟨fun ⟨t, l, e⟩ => e ▸ ⟨c.atomic_radius (i l), by rwa [c.time_radius (i l)]⟩, fun h => ⟨_, h.2, h.1.radius_time 1⟩⟩

theorem bddAbove_radius (hw : 0 < w) (g : IsLargeOrder c) (l : τ ≤ stopTime c w) : BddAbove (c.radius 1 '' Iio τ) := by
  have i := ((le_stopTime hw 1).1 l).1
  obtain ⟨C, _, H⟩ := exists_before_sub_before hw (Test.mirror (Chain.origin n))
  obtain ⟨s, h⟩ := eventually_atTop.1 ((c.tendsto_upto_atTop_atTop (φ := Test.mirror (Chain.origin n)) (by simp)).eventually_gt_atTop
    (c.before 1 (τ - 1) (Test.mirror (Chain.origin n)) + C * (1 + c.z)))
  refine ⟨max s (c.radius 1 (τ - 1)), forall_mem_image.2 fun t (o : t < τ) => ?_⟩
  obtain k | k := le_total t (τ - 1)
  · exact le_max_of_le_right ((c.strictMonoOn_radius 1).monotoneOn (i o) (i (sub_one_lt τ)) k)
  refine le_max_of_le_left (le_of_not_ge fun ge => ?_)
  have := (abs_le.1 (H g k (o.trans_le l))).2
  rw [c.before_eq_upto 1 (i o)] at this
  nlinarith [h _ ge]

theorem lt_radiusAt (hw : 0 < w) (g : IsLargeOrder c) (l : τ ≤ stopTime c w) : s < radiusAt c τ ↔ c.Atomic s ∧ c.time 1 s < τ := by
  have i := ((le_stopTime hw 1).1 l).1
  rw [radiusAt, ← image_radius i, lt_csSup_iff (bddAbove_radius hw g l) (nonempty_Iio.image _), exists_mem_image]
  refine ⟨fun ⟨t, o, h⟩ => ?_, fun ⟨a, h⟩ => ?_⟩
  · have a := (c.atomic_radius (i o)).mono h.le
    exact ⟨a, ((c.timed 1).mono a (c.atomic_radius (i o)) h).trans (by rwa [c.time_radius (i o)])⟩
  · obtain ⟨t, h, o⟩ := exists_between h
    exact ⟨t, o, (a.radius_time 1).symm.trans_lt (c.strictMonoOn_radius 1 (a.time_mem 1) (i o) h)⟩

theorem tendsto_before (hw : 0 < w) (g : IsLargeOrder c) (l : τ ≤ stopTime c w) (φ) :
    Tendsto (c.before 1 · φ) (𝓝[<] τ) (𝓝 (c.upto (radiusAt c τ) φ)) := by
  have i := ((le_stopTime hw 1).1 l).1
  have := ((c.strictMonoOn_radius 1).monotoneOn.mono i).tendsto_nhdsLT (bddAbove_radius hw g l)
  rw [image_radius i] at this
  exact (((c.continuous_upto φ).tendsto _).comp this).congr' (eventually_nhdsWithin_of_forall fun t o => (c.before_eq_upto 1 (i o) φ).symm)

theorem exists_upto_sub (hw : 0 < w) {D : ℕ} [NeZero D] {φ : Test (Fin n) ℝ} (fits : (Window.of D 1).Fits φ) :
    ∃ C ≥ 0, ∀ {c : Chain n} {t τ}, IsLargeOrder c → t ≤ τ → τ ≤ stopTime c w →
    |c.upto (radiusAt c τ) φ - sum (atomsOf c D) t φ| ≤ C * (τ - t + c.z) := by
  obtain ⟨C, _, H⟩ := exists_before_sub hw fits
  obtain ⟨E, _, K⟩ := exists_sum_sub hw (.of D 1) φ
  refine ⟨C + E, by positivity, fun {c t τ} g l k => ?_⟩
  have k' := k.trans (stop_atomsOf c D).ge
  have : |c.upto (radiusAt c τ) φ - sum (atomsOf c D) τ φ| ≤ C * c.z + E * (τ - τ) :=
    le_of_tendsto_of_tendsto ((tendsto_before hw g k φ).sub_const _).abs
      (show Continuous fun r => C * c.z + E * (τ - r) by fun_prop).continuousWithinAt <| eventually_nhdsWithin_of_forall fun r (o : r < τ) =>
      (abs_sub_le _ _ _).trans (add_le_add (H g (o.trans_le k')) (abs_sub_comm .. |>.trans_le (K g o.le k')))
  grw [abs_sub_le _ (sum (atomsOf c D) τ φ), this, K g l k']
  nlinarith [c.z_nonneg]

end Half
end FormsAsCovers.Boundary
