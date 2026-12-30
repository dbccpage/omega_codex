import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.Defs
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.LatticeParameters

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Entry Grand.Chain Grand.𝔸 Set Real Filter Topology MeasureTheory
variable {n : ℕ} {c : Chain n} {N : Window} (A : Atoms c N) {t τ w w' ρ δ h r R B : ℝ} {C : ℕ}

variable (N) in
theorem tube_parameter_scale_add_anomaly (z : c.z = 0) : Tube.IsLatticeParameter c (box 0 (N.den : ℚ)⁻¹) fun s => c.time N.mod (c.fwd.scale N.size s) + c.anomaly N.size := by
  have o : (N.size : ℚ) ≠ 0 := mod_cast N.size_ne_zero
  have k := Tube.latticeParameter_box_zero z N.mod
  have atomic {s} : c.Atomic (c.fwd.scale N.size s) ↔ c.Atomic s := (c.carries_scale o).atomic
  have pre : ((N.size : ℚ) • ·) ⁻¹' (box 0 N.mod : Set (Fin n → 𝔸)) = box 0 (N.den : ℚ)⁻¹ := by
    ext x
    have : (N.size : ℚ)⁻¹ * N.mod = (N.den : ℚ)⁻¹ := by rw [← N.inv_mul_size]; field_simp
    simp [mem_box_zero, smul_mem_lattice_iff o, this, N.size_ne_zero]
  refine ⟨z, isCompact_box .., fun B l => ?_, ?_⟩
  · rw [add_sub_add_right_eq_sub, k.sub (atomic.2 B) (by simpa), ← c.fwd.map_smul o, map_measureReal_apply (by fun_prop) k.compact.measurableSet, pre]
  have := (k.tendsto.comp (c.fwd.scale N.size).tendsto_atBot).add
    (c.tendsto_upto_atBot (φ := shrink N.size (origin n) - origin n) (by simp [shrink_apply o]))
  rw [add_zero] at this
  refine this.congr fun a => ?_
  simp [c.upto_shrink o]
  ring

theorem abs_time_sub {s} (S : c.Atomic s) : |c.time N.mod s - c.time 1 s| ≤ c.zp N.size := by
  obtain z | p := z_cases c
  swap
  · rw [← c.timeChange_eq_of_z_pos 1 N.mod p (c.time 1 s), modulusChangeTime, S.radius_time 1]; simpa using c.fibreWeight_nonneg _
  have k := Tube.latticeParameter_box_zero z N.mod
  have a := k.le (Tube.latticeParameter_box_zero z 1) S fun _ _ m => ⟨m.1, lattice_le N.mod (by simp) m.2⟩
  have b := (Tube.latticeParameter_box_zero z 1).le (tube_parameter_scale_add_anomaly N z) S fun _ _ m => ⟨m.1, lattice_le N.den (by simp [NeZero.ne]) m.2⟩
  have := k.sub S ((c.beginsSharp z).scale_le S N.size_ne_zero) ▸ measureReal_nonneg
  have : c.anomaly N.size ≤ c.zp N.size := le_max_left ..
  rw [abs_of_nonpos] <;> linarith

theorem torsion_le (z : c.z = 0) {a : N.Cell n} (ne : a ≠ 0) (m : (0, a) ∈ c.atoms N τ) (l : τ ≤ t) (ht : t ∈ c.times N.mod) :
    t - τ ≤ c.zp N.size := by
  obtain ⟨s₀, S₀, rfl⟩ := c.exists_time (c.isLowerSet_times _ l ht)
  obtain ⟨s, S, rfl⟩ := c.exists_time ht
  have k := Tube.latticeParameter_box_zero z N.mod
  have le : s₀ ≤ s := by simpa only [S₀.radius_time N.mod, S.radius_time N.mod] using (c.strictMonoOn_radius _).monotoneOn (S₀.time_mem _) ht l
  have g := tube_parameter_scale_add_anomaly N z
  have sub (a) : above N ((0 : Euc (Fin n)), a) ⊆ box 0 (N.den : ℚ)⁻¹ := fun x m => mem_box_zero.2 ⟨m.1, m.2.mem⟩
  have size {a} (m : ((0 : Euc (Fin n)), a) ∈ c.atoms N (c.time N.mod s₀)) :
      (c.fwd.green s₀ s).real (above N (0, a)) = c.time N.mod s - c.time N.mod s₀ := by
    rw [atoms, S₀.group_time N.mod] at m
    rw [k.sub S le, measureReal_def, measure_above (H := c.fwd.stab s₀) (fun u m => m s₀ s le_rfl) m, measureReal_def]
  have two := measureReal_mono (μ := c.fwd.green s₀ s) (union_subset (sub a) (sub 0)) g.compact.measure_ne_top
  rw [measureReal_union (disjoint_left.2 fun _ a b => ne (a.2.unique b.2)) (isCompact_above _).measurableSet (isCompact_above _).measure_ne_top
    (isCompact_above _).measure_ne_top, size m, size (a := 0) (zero_mem _), ← g.sub S le] at two
  have first := k.le g S₀ fun x _ m => sub 0 ⟨(mem_box_zero.1 m).1, N.inCell_zero.2 (mem_box_zero.1 m).2⟩
  have last := k.sub S ((c.beginsSharp z).scale_le S N.size_ne_zero) ▸ measureReal_nonneg
  have : c.anomaly N.size ≤ c.zp N.size := le_max_left ..
  linarith

theorem spread_stop (hw : 0 < w) : spread c (A.stop w) ≤ w := ((A.le_stop hw).1 le_rfl).2.1

theorem le_cap_stop (hδ : 0 < δ) (l : δ ≤ w') (l' : w' ≤ w) (hρ : w ≤ ρ) : A.stop w - c.z * log (ρ / δ) ≤ cap c δ (A.stop w') := by
  obtain ⟨a, b, m⟩ := (A.le_stop (w := w) (by linarith)).1 le_rfl
  obtain ⟨x, y⟩ := (le_cap (c := c) hδ).1 (sub_le_cap hδ (by linarith) (b.trans hρ))
  exact (le_cap hδ).2 ⟨(A.le_stop (hδ.trans_le l)).2 ⟨(Iio_subset_Iio x).trans a, y.trans l, m.mono x l'⟩, y⟩

theorem le_stop (hw : 0 < w') (l : w' ≤ w) (hρ : w ≤ ρ) : A.stop w - c.z * log (ρ / w') ≤ A.stop w' :=
  (le_cap_stop A hw le_rfl l hρ).trans (cap_le ..)

theorem age_le (ht : t ∈ c.times N.mod) (hR : 0 < R) {a : A} (l : ‖(A.addr a).1‖ ≤ R / N.size) :
    A.age t a ≤ max (t - A.stop R) 0 + N.size * fibre c N.size := by
  have z := c.z_nonneg
  have z' := c.fibreWeight_nonneg N.size
  have one : (1 : ℝ) ≤ N.size := mod_cast N.size_ne_zero.bot_lt
  by_cases e : A.age t a = 0
  · rw [e, fibre]; positivity
  obtain ⟨ne, le, e⟩ := A.of_age_ne e
  rw [e, fibre]
  by_cases tor : N.size • a = 0
  · obtain ⟨s, r⟩ := (A.isOfFinAddOrder_iff.1 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨_, N.size_ne_zero.bot_lt, tor⟩)).resolve_left ne
    have := torsion_le s (a := (A.addr a).2) (fun e => ne (A.injective s (by rw [map_zero]; exact Prod.ext r e)))
      (r ▸ (A.addr_mem_atoms s).2 fun _ => le_rfl) le ht
    nlinarith [le_max_right (t - A.stop R) 0]
  have := (((A.le_stop hR).1 le_rfl).2.2 _ tor ⟨by rw [map_nsmul]; exact size_smul _, ?_⟩).trans (A.time_smul_le tor)
  · nlinarith [le_max_left (t - A.stop R) 0, log_le_self (N.size.cast_nonneg)]
  · grw [map_nsmul, Prod.fst_zero, sub_zero, Prod.smul_fst, norm_nsmul_le, l, mul_div_cancel₀ _ (by positivity)]

variable (n) in
def count (r : ℝ) : ℝ := 2 ^ (n + n + 2) * (r ^ n * (2 * (2 * r + 1) ^ (n + n)))

theorem abs_before_le (E : Estimates c C h) {φ : Test (Fin n) ℝ} (two : 2 ≤ r) (size : N.size ≤ r) (ht : t ∈ c.times N.mod)
    (m : Moderate r (c.ball N t)) (fits : N.Fits φ) (hR : 0 < R) (young : ∀ a, ‖(A.addr a).1‖ ≤ R → A.age t a ≤ B) (k : ℕ) :
    |c.before N.mod t φ - φ 0 * t| ≤ r ^ C * φ.seminorm C * c.z + φ.seminorm (n + n + 2) * count n r * B + φ.seminorm (C + k) / R ^ k * (r ^ C * h) := by
  have main := E.before_sub_le A (ε := 0) (F := fun x => φ (N.point x)) two size ht m fits (by simp)
  have hB : 0 ≤ B := (A.age_nonneg ..).trans (young 0 (by simpa using hR.le))
  have p₁ := φ.seminorm_nonneg (n + n + 2)
  have p₂ := φ.seminorm_nonneg (C + k)
  have decay (a : A) (k) : |φ (N.point (A.addr a))| ≤ φ.seminorm k / (1 + ‖(A.addr a).1‖) ^ k :=
    (le_div_iff₀' (by positivity)).2 (by simpa [Window.point] using φ.le_seminorm k (N.point (A.addr a)))
  have sums (s : Finset A) : ∑ a ∈ s, ‖φ (N.point (A.addr a)) * A.age t a‖ ≤
      φ.seminorm (n + n + 2) * count n r * B + φ.seminorm (C + k) / R ^ k * (r ^ C * h) := by
    classical
    rw [← Finset.sum_filter_of_ne (p := fun a => A.age t a ≠ 0) fun _ _ h => right_ne_zero_of_mul (norm_ne_zero_iff.1 h)]
    calc _ ≤ ∑ a ∈ s with A.age t a ≠ 0, (φ.seminorm (n + n + 2) * 2 ^ (n + n + 2) * B * ((1 + A.length t a) ^ (n + n + 2))⁻¹ +
          φ.seminorm (C + k) / R ^ k * (A.age t a / (1 + ‖(A.addr a).1‖) ^ C)) := Finset.sum_le_sum fun a m => ?_
      _ ≤ _ := by
        grw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, E.sum_age_le A two size ht m,
          A.sum_length_le size ht m fun a m _ _ => (A.of_age_ne (Finset.mem_filter.1 m).2).2.1, count]
        exact le_of_eq (by ring)
    have age := A.age_nonneg t a
    have len := A.length_nonneg t a
    rw [norm_mul, norm_of_nonneg age, norm_eq_abs]
    obtain l | l := le_total ‖(A.addr a).1‖ R
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      have := A.length_le (τ := t) (a := a) zero_le_one (by simpa using A.quad_le_one fun _ => (A.of_age_ne (Finset.mem_filter.1 m).2).2.1)
      have : 1 + A.length t a ≤ 2 * (1 + ‖(A.addr a).1‖) := by linarith [norm_nonneg (A.addr a).1]
      grw [young a l, decay a (n + n + 2), this, mul_pow]
      exact le_of_eq (by field_simp)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    grw [decay a (C + k), l.trans (le_add_of_nonneg_left zero_le_one), pow_add]
    exact le_of_eq (by field_simp)
  have := (norm_tsum_le_tsum_norm (summable_of_sum_le (fun _ => norm_nonneg _) sums)).trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) sums)
  simp only [zero_mul, add_zero] at main
  linarith [abs_sub_abs_le_abs_sub (c.before N.mod t φ - φ 0 * t) (∑' a, φ (N.point (A.addr a)) * A.age t a), norm_eq_abs _ ▸ this]

end FormsAsCovers.Boundary.Good
