import Gln.GaussianModel.AllRanks.Chain.ClosedSubgroupLines

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set
open Matrix hiding vec

variable {n : ℕ} {φ ψ : Test (Fin n) ℝ} {s s' a b a' b' : ℝ}

namespace Radii

variable (S : Radii n)

theorem integrates (s s') : Integrates (S.green s s') := fun φ => S.integrable φ s s'

instance finiteOnCompacts (s s') : IsFiniteMeasureOnCompacts (S.green s s') := (S.integrates s s').finite

theorem green_mono (h : a' ≤ a) (k : b ≤ b') : S.green a b ≤ S.green a' b' := by
  obtain l | l := le_total b a
  · rw [S.eq_zero l]; exact bot_le
  rw [← S.add h (l.trans k), ← S.add l k]; exact Measure.le_add_left (Measure.le_add_right le_rfl)

theorem tendsto_lintegral_early (f : (Fin n → 𝔸) → ENNReal) (s) : Tendsto (fun a => ∫⁻ x, f x ∂S.green a s) atBot (𝓝 (∫⁻ x, f x ∂S.early s)) := by
  have (k : ℕ) : ∑ i ∈ Finset.range k, ∫⁻ x, f x ∂S.green (s - (i + 1)) (s - i) = ∫⁻ x, f x ∂S.green (s - k) s := by
    induction k with
    | zero => simp [S.eq_zero le_rfl]
    | succ k ih => rw [Finset.sum_range_succ, ih, add_comm, ← lintegral_add_measure, S.add (by linarith) (by simp), Nat.cast_succ]
  have m : Antitone fun a => ∫⁻ x, f x ∂S.green a s := fun _ _ l => lintegral_mono' (S.green_mono l le_rfl) le_rfl
  convert tendsto_atBot_iSup m
  rw [early, lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat]; simp only [this]
  exact le_antisymm (iSup_le fun k => le_iSup_of_le _ le_rfl) (iSup_le fun a => le_iSup_of_le ⌈s - a⌉₊ (m (by linarith [Nat.le_ceil (s - a)])))

theorem early_add (h : s ≤ s') : S.early s + S.green s s' = S.early s' := Measure.ext_of_lintegral _ fun f _ => by
  rw [lintegral_add_measure]
  exact tendsto_nhds_unique_of_eventuallyEq ((S.tendsto_lintegral_early f s).add_const _) (S.tendsto_lintegral_early f s')
    ((eventually_le_atBot s).mono fun a l => by simp only [← lintegral_add_measure, S.add l h])

theorem early_mono : Monotone S.early := fun _ _ h => S.early_add h ▸ Measure.le_add_right le_rfl

theorem green_le_early (h : b ≤ s) : S.green a b ≤ S.early s :=
  (S.green_mono (min_le_left a s) h).trans (S.early_add (min_le_right a s) ▸ Measure.le_add_left le_rfl)

theorem tendsto_integral_early {f : (Fin n → 𝔸) → ℝ} (i : Integrable f (S.early 0)) : Tendsto (fun s => ∫ x, f x ∂S.early s) atBot (𝓝 0) := by
  have := ENNReal.Tendsto.sub tendsto_const_nhds (S.tendsto_lintegral_early (‖f ·‖ₑ) 0) (.inl i.2.ne)
  rw [tsub_self] at this
  refine tendsto_zero_iff_enorm_tendsto_zero.2 (tendsto_nhds_bot_mono this ((eventually_le_atBot 0).mono fun s l => ?_))
  refine (enorm_integral_le_lintegral_enorm f).trans (ENNReal.le_sub_of_add_le_right (i.mono_measure (S.green_le_early le_rfl)).2.ne ?_)
  rw [← lintegral_add_measure, S.early_add l]

end Radii

namespace Side

variable (S : Side n)

theorem exists_lintegral_le {N : ℕ} (h : N ≠ 0) :
    ∃ k, ∃ C ≥ 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → φ 0 = 0 → ∫⁻ x, ‖φ x‖ₑ ∂S.early 0 ≤ .ofReal (C * φ.seminorm k) := by
  obtain ⟨k, C, b⟩ := S.tempered N h
  refine ⟨k, |C|, abs_nonneg C, fun φ l z => le_of_tendsto' (S.tendsto_lintegral_early _ 0) fun a => ?_⟩
  rw [← ofReal_integral_norm_eq_lintegral_enorm (S.integrable ..)]
  exact ENNReal.ofReal_le_ofReal ((b φ l z a).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (φ.seminorm_nonneg k)))

theorem integrable_early (z : φ 0 = 0) (s) : Integrable φ (S.early s) := by
  obtain ⟨k, C, -, b⟩ := S.exists_lintegral_le φ.level_pos.ne'
  refine .mono_measure ?_ (S.early_mono (le_max_left s 0))
  rw [← S.early_add (le_max_right s 0)]
  exact .add_measure ⟨φ.continuous.aestronglyMeasurable, (b φ dvd_rfl z).trans_lt ENNReal.ofReal_lt_top⟩ (S.integrable ..)

def below (s : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun φ := ∫ x, (φ - φ 0 • origin n) x ∂S.early s
  map_add' φ ψ := by
    rw [← integral_add (S.integrable_early (by simp) s) (S.integrable_early (by simp) s)]; congr with x; simp; ring
  map_smul' a φ := by rw [← integral_smul]; congr with x; simp; ring

theorem below_of_zero (z : φ 0 = 0) (s) : S.below s φ = ∫ x, φ x ∂S.early s := by simp [below, z]

@[simp] theorem below_origin (s) : S.below s (origin n) = 0 := by simp [below]

theorem below_sub (h : s ≤ s') (φ) : S.below s' φ - S.below s φ = (∫ x, φ x ∂S.green s s') - φ 0 * ∫ x, origin n x ∂S.green s s' := by
  simp only [below, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← S.early_add h, integral_add_measure (S.integrable_early (by simp) s) (S.integrable ..), add_sub_cancel_left, ← integral_const_mul]
  exact integral_sub (S.integrable ..) ((S.integrable ..).const_mul _)

theorem exists_abs_below_le {N : ℕ} (h : N ≠ 0) : ∃ k, ∃ C ≥ 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → |S.below 0 φ| ≤ C * φ.seminorm k := by
  obtain ⟨k, C, c, b⟩ := S.exists_lintegral_le h
  have o := (origin n).seminorm_nonneg k
  refine ⟨k, C * (1 + (origin n).seminorm k), by positivity, fun φ l => ?_⟩
  have A := (enorm_integral_le_lintegral_enorm _).trans (b (φ + (-φ 0) • origin n) (Test.level_add_dvd l ((Test.level_smul_dvd _ _).trans (by simp))) (by simp))
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (mul_nonneg c (Test.seminorm_nonneg ..))] at A
  have B : ‖-φ 0‖ ≤ φ.seminorm k := by simpa using φ.le_seminorm k 0
  grw [Test.seminorm_add_le, Test.seminorm_smul, B, neg_smul, ← sub_eq_add_neg] at A
  exact A.trans_eq (by ring)

end Side

variable (c : Chain n)

def mirror : Chain n := ⟨c.bwd, c.fwd, c.dim_ne_zero, c.dual', c.dual⟩

@[simp] theorem mirror_mirror : c.mirror.mirror = c := rfl

theorem isTransform (s s') : IsTransform (c.fwd.green s s') (c.mirror.fwd.green (-s') (-s)) :=
  ⟨c.fwd.integrates _ _, c.bwd.integrates _ _, fun φ => c.dual φ s s', fun φ => (c.dual' φ _ _).trans (by rw [neg_neg, neg_neg])⟩

def upto (s : ℝ) : Test (Fin n) ℝ →ₗ[ℝ] ℝ :=
  c.fwd.below s - c.bwd.below (-s) (Test.mirror (origin n)) • (⟨⟨fun φ => φ 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩ : Test (Fin n) ℝ →ₗ[ℝ] ℝ)

def G : Test (Fin n) ℝ →ₗ[ℝ] ℝ := c.upto 0 + c.mirror.upto 0 ∘ₗ Test.mirror

theorem upto_apply (s φ) : c.upto s φ = c.fwd.below s φ - c.bwd.below (-s) (Test.mirror (origin n)) * φ 0 := rfl

theorem upto_of_zero (z : φ 0 = 0) (s) : c.upto s φ = ∫ x, φ x ∂c.fwd.early s := by simp [upto_apply, z, c.fwd.below_of_zero z]

theorem upto_sub (h : s ≤ s') (φ) : c.upto s' φ - c.upto s φ = ∫ x, φ x ∂c.fwd.green s s' := by
  have := c.bwd.below_sub (neg_le_neg h) (Test.mirror (origin n))
  rw [c.dual', Test.mirror_apply_zero, integral_origin c.dim_ne_zero, neg_neg, neg_neg] at this
  rw [upto_apply, upto_apply]; linear_combination c.fwd.below_sub h φ + φ 0 * this

theorem upto_add_mirror (s φ) : c.upto s φ + c.mirror.upto (-s) (Test.mirror φ) = c.G φ := by
  have key {s s'} (h : s ≤ s') := (c.mirror.upto_sub (neg_le_neg h) _).trans (((c.isTransform s s').eq' φ).trans (c.upto_sub h φ).symm)
  rw [show c.G φ = c.upto 0 φ + c.mirror.upto (-0) (Test.mirror φ) by rw [neg_zero]; rfl]
  obtain l | l := le_total s 0 <;> linarith [key l]

theorem continuous_upto (φ) : Continuous fun s => c.upto s φ := continuous_iff_continuousAt.2 fun s =>
  ((c.fwd.continuous φ (s - 1)).add_const (c.upto (s - 1) φ)).continuousAt.congr <|
    (eventually_ge_nhds (sub_one_lt s)).mono fun a l => by simp [← c.upto_sub l]

theorem tendsto_upto_atBot (z : φ 0 = 0) : Tendsto (fun s => c.upto s φ) atBot (𝓝 0) := by
  simpa only [c.upto_of_zero z] using c.fwd.tendsto_integral_early (c.fwd.integrable_early z 0)

theorem tendsto_upto_atTop (z : ∫ x, φ x = 0) : Tendsto (fun s => c.upto s φ) atTop (𝓝 (c.G φ)) := by
  simpa [← eq_sub_of_add_eq (c.upto_add_mirror _ φ)] using
    ((c.mirror.tendsto_upto_atBot (φ := Test.mirror φ) (by simpa)).comp tendsto_neg_atTop_atBot).const_sub (c.G φ)

theorem tendsto_upto_atBot_atBot (z : 0 < φ 0) : Tendsto (fun s => c.upto s φ) atBot atBot := by
  obtain ⟨K, k, β, b⟩ := exists_bump_nhds (u := (0 : Fin n → 𝔸)) univ_mem
  have : Tendsto (fun s => c.upto s β) atBot atBot := by
    refine Monotone.tendsto_atBot_atBot (fun _ _ l => sub_nonneg.1 ((integral_nonneg b.1).trans (c.upto_sub l β).ge)) fun t => ?_
    obtain ⟨s, l⟩ := lt_iSup_iff.1 ((ENNReal.ofReal_lt_top (r := c.upto 0 β - t)).trans_eq (c.fwd.infinite k).symm)
    have o : s ≤ 0 := le_of_not_ge fun g => by simp [c.fwd.eq_zero g] at l
    exact ⟨s, by linarith [c.upto_sub o β, (ENNReal.ofReal_lt_ofReal_iff'.1 (l.trans_le (b.measure_le (c.fwd.integrable ..)))).1]⟩
  simpa using (c.tendsto_upto_atBot (φ := φ - φ 0 • β) (by simp [b.3 (mem_of_mem_nhds k)])).add_atBot (this.const_mul_atBot z)

theorem tendsto_upto_atTop_atTop (z : 0 < ∫ x, φ x) : Tendsto (fun s => c.upto s φ) atTop atTop := by
  have := tendsto_neg_atBot_atTop.comp ((c.mirror.tendsto_upto_atBot_atBot (φ := Test.mirror φ) (by simpa)).comp tendsto_neg_atTop_atBot)
  exact (tendsto_atTop_add_const_left _ (c.G φ) this).congr fun s => by simp [← c.upto_add_mirror s φ]

theorem upto_congr (h : Test.mirror φ = Test.mirror ψ) (s) : c.upto s φ = c.upto s ψ := by
  rw [← sub_eq_zero, ← map_sub] at h ⊢
  have e (s) : c.upto s (φ - ψ) = c.G (φ - ψ) := by rw [← c.upto_add_mirror s, h, map_zero, add_zero]
  have := c.tendsto_upto_atBot (φ := φ - ψ) (by rw [← Test.integral_mirror, h]; simp)
  simpa only [e, tendsto_const_nhds_iff] using this

def val : Exponent n →+ ℝ := (c.G ∘ₗ Exponent.incl).toAddMonoidHom

@[simp] theorem val_apply (φ : Exponent n) : c.val φ = c.G φ.val := rfl

@[simp] theorem G_origin : c.G (origin n) = 0 := by simp [G, upto_apply, mirror, integral_origin c.dim_ne_zero]

theorem mirror_G (φ) : c.mirror.G φ = c.G (Test.mirror φ) := by simp [G, c.mirror.upto_congr (mirror_three φ), add_comm]

@[simp] theorem G_mirror_origin : c.G (Test.mirror (origin n)) = 0 := by rw [← mirror_G, G_origin]

theorem G_congr (h : Test.mirror φ = Test.mirror ψ) : c.G φ = c.G ψ := by simp [G, c.upto_congr h, h]

theorem G_neg (h : ∀ x, ψ x = φ (-x)) : c.G ψ = c.G φ := c.G_congr (mirror_of_neg h)

theorem tendsto_G (φ : Exponent n) : Tendsto (fun s : ℝ × ℝ => ∫ x, φ.val x ∂c.fwd.green s.1 s.2) (atBot ×ˢ atTop) (𝓝 (c.G φ.val)) := by
  rw [← sub_zero (c.G _)]
  refine (((c.tendsto_upto_atTop φ.3).comp tendsto_snd).sub ((c.tendsto_upto_atBot φ.2).comp tendsto_fst)).congr' ?_
  exact ((eventually_le_atBot 0).prod_mk (eventually_ge_atTop 0)).mono fun s l => c.upto_sub (l.1.trans l.2) _

theorem exists_abs_G_le {N : ℕ} (h : N ≠ 0) : ∃ k C, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → |c.G φ| ≤ C * φ.seminorm k := by
  have key (c : Chain n) : ∃ k, ∃ C ≥ 0, ∀ φ : Test (Fin n) ℝ, φ.level ∣ N → |c.upto 0 φ| ≤ C * φ.gauge k := by
    obtain ⟨k, C, p, b⟩ := c.fwd.exists_abs_below_le h
    refine ⟨k, C + |c.bwd.below (-0) (Test.mirror (origin n))|, by positivity, fun φ l => ?_⟩
    have A : |φ 0| ≤ φ.seminorm k := by simpa using φ.le_seminorm k 0
    have B : φ.seminorm k ≤ φ.gauge k := le_mul_of_one_le_left (φ.seminorm_nonneg k) (one_le_pow₀ (mod_cast φ.level_pos))
    grw [upto_apply, abs_sub, abs_mul, b φ l, A, ← B, add_mul]
  obtain ⟨k, C, p, a⟩ := key c
  obtain ⟨k', C', p', b⟩ := key c.mirror
  obtain ⟨l, D, q, d⟩ := Test.sobolev_le (Fin n) k'
  refine ⟨max k l, (C + C' * D) * N ^ max k l, fun φ v => (abs_add_le _ _).trans ?_⟩
  have B : (Test.mirror φ).gauge k' ≤ D * φ.gauge l := (le_max_right _ _).trans (d φ)
  grw [a φ v, LinearMap.comp_apply, b _ ((Test.level_mirror_dvd φ).trans v), B, φ.gauge_mono (le_max_left k l), φ.gauge_mono (le_max_right k l),
    Test.gauge_le (k := max k l) v h le_rfl]
  apply le_of_eq; ring

end Grand.Chain
