import Gln.GaussianModel.AllRanks.Chain.Measures

noncomputable section

namespace Grand.Chain.Blocks

open MeasureTheory Filter Topology 𝔸 Set
open scoped ENNReal

variable {ι : Type} [Fintype ι] {μ : Measure (ι → 𝔸)} {U : Set (ι → 𝔸)} {N : ℕ}

def decay (k : ℕ) (u : Euc ι) : ℝ := ((1 + ‖u‖) ^ k)⁻¹

theorem decay_pos (k) (u : Euc ι) : 0 < decay k u := by unfold decay; positivity

@[fun_prop] theorem continuous_decay (k) : Continuous (decay (ι := ι) k) := .inv₀ (by fun_prop) fun _ => by positivity

theorem integrable_decay : Integrable (decay (ι := ι) (Fintype.card ι + 1)) := by
  refine (integrable_one_add_norm (E := Euc ι) (r := (Fintype.card ι + 1 : ℕ)) (by simp)).congr (.of_forall fun u => ?_)
  exact (Real.rpow_neg (by positivity) _).trans (by rw [Real.rpow_natCast, decay])

theorem abs_le_decay (φ : Test ι ℝ) (k x) : |φ x| ≤ φ.seminorm k * decay k (real x) :=
  (le_div_iff₀' (by positivity)).2 (φ.le_seminorm k x)

variable (ι) in
theorem exists_lintegral_decay_le {r : ℝ} (p : 0 < r) (k : ℕ) : ∃ A ≠ ∞, ∀ (μ : Measure (ι → 𝔸)) [SFinite μ] (C),
    (∀ a, μ {x | ‖real x - a‖ ≤ r} ≤ C * .ofReal ((1 + ‖a‖) ^ k)) → ∫⁻ x, .ofReal (decay (Fintype.card ι + 1 + k) (real x)) ∂μ ≤ A * C := by
  set d := Fintype.card ι + 1
  let v := volume (Metric.closedBall (0 : Euc ι) r)
  have v0 : v ≠ 0 := (Metric.measure_closedBall_pos _ _ p).ne'
  let I := ∫⁻ a : Euc ι, ENNReal.ofReal ((1 + r) ^ (d + k) * decay d a)
  refine ⟨v⁻¹ * I, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 v0) (integrable_decay.const_mul _).lintegral_lt_top.ne, fun μ _ C h => ?_⟩
  rw [mul_assoc, ← ENNReal.mul_le_iff_le_inv v0 measure_closedBall_lt_top.ne, ← lintegral_const_mul' _ _ measure_closedBall_lt_top.ne]
  let F : (ι → 𝔸) × Euc ι → ℝ≥0∞ := {z | ‖real z.1 - z.2‖ ≤ r}.indicator fun z => .ofReal ((1 + r) ^ (d + k) * decay (d + k) z.2)
  have m : Measurable F := .indicator (by fun_prop) (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  calc _ ≤ ∫⁻ x, ∫⁻ a, F (x, a) ∂volume ∂μ := lintegral_mono fun x => ?_
    _ = ∫⁻ a, ∫⁻ x, F (x, a) ∂μ := lintegral_lintegral_swap m.aemeasurable
    _ ≤ ∫⁻ a : Euc ι, .ofReal ((1 + r) ^ (d + k) * decay d a) * C := lintegral_mono fun a => ?_
    _ = _ := lintegral_mul_const _ (by fun_prop)
  · rw [mul_comm, ← Measure.addHaar_closedBall_center _ (real x), ← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_mono (indicator_le fun a l => ?_)
    rw [mem_closedBall_iff_norm'] at l
    rw [show F (x, a) = _ from indicator_of_mem (by exact l) _]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [decay, ← inv_pow, ← mul_pow]
    gcongr
    rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_le_insert (real x) a, norm_nonneg (real x)]
  · refine (lintegral_indicator_const_le {x | ‖real x - a‖ ≤ r} (.ofReal ((1 + r) ^ (d + k) * decay (d + k) a))).trans ?_
    grw [h a, mul_comm C, ← mul_assoc, ← ENNReal.ofReal_mul' (by positivity)]
    gcongr 2
    simp only [decay, pow_add _ d]; field_simp; rfl

variable (ι) in
theorem exists_lintegral_le : ∃ A ≥ 0, ∀ (μ : Measure (ι → 𝔸)) [SFinite μ] (N : ℕ) (C : ℝ), N ≠ 0 →
    (∀ u, μ ((u + ·) ⁻¹' box 1 (N : ℚ)⁻¹) ≤ .ofReal C) → ∀ φ : Test ι ℝ, φ.level ∣ N →
      ∫⁻ x, ‖φ x‖ₑ ∂μ ≤ .ofReal (φ.seminorm (Fintype.card ι + 1) * (A * C)) := by
  obtain ⟨A, a, h⟩ := exists_lintegral_decay_le ι one_pos 0
  refine ⟨A.toReal, by simp, fun μ _ N C z b φ l => ?_⟩
  have := h (μ.restrict {x | finite x ∈ lattice ι (N : ℚ)⁻¹}) (.ofReal C) fun a => by
    rw [Measure.restrict_apply (isClosed_le (by fun_prop) (by fun_prop)).measurableSet]
    refine (measure_mono fun x m => ?_).trans ((b (-vec a 0)).trans (by simp))
    simpa [box, neg_add_eq_sub] using m
  rw [ENNReal.ofReal_mul (φ.seminorm_nonneg _), ENNReal.ofReal_mul (by simp), ENNReal.ofReal_toReal a]
  grw [← this, ← lintegral_const_mul' _ _ (by simp), ← setLIntegral_eq_of_support_subset (s := {x | finite x ∈ lattice ι (N : ℚ)⁻¹})]
  · refine lintegral_mono fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (φ.seminorm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_le_decay ..)
  · exact fun x m => (Test.hasLevel_iff.2 ⟨z, l⟩).support (by simpa using m)

def Bounded (μ : Measure (ι → 𝔸)) : Prop := ∀ ⦃K⦄, IsCompact K → ∃ C, ∀ u, μ ((u + ·) ⁻¹' K) ≤ .ofReal C

namespace Bounded

theorem of_nhds {C} (o : U ∈ 𝓝 0) (h : ∀ u, μ ((u + ·) ⁻¹' U) ≤ .ofReal C) : Bounded μ := fun K c => by
  refine c.induction_on (p := fun K => ∃ C, ∀ u, μ ((u + ·) ⁻¹' K) ≤ .ofReal C) ⟨0, by simp⟩
    (fun _ _ s ⟨C, b⟩ => ⟨C, fun u => (measure_mono (preimage_mono s)).trans (b u)⟩) (fun _ _ ⟨A, a⟩ ⟨B, b⟩ => ⟨|A| + |B|, fun u => ?_⟩) fun x _ => ?_
  · grw [preimage_union, measure_union_le, a u, b u, ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← le_abs_self, ← le_abs_self]
  · refine ⟨(-x + ·) ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((continuous_const.add continuous_id).tendsto' x 0 (neg_add_cancel x) o), C, fun u => ?_⟩
    simpa only [preimage_preimage, add_assoc] using h (-x + u)

theorem finite (b : Bounded μ) : IsFiniteMeasureOnCompacts μ :=
  ⟨fun _ c => have ⟨_, h⟩ := b c; by simpa using (h 0).trans_lt ENNReal.ofReal_lt_top⟩

theorem lintegral_le (b : Bounded μ) (z : N ≠ 0) :
    ∃ C > 0, ∀ φ : Test ι ℝ, φ.level ∣ N → ∫⁻ x, ‖φ x‖ₑ ∂μ ≤ .ofReal (C * φ.seminorm (Fintype.card ι + 1)) := by
  have := b.finite
  obtain ⟨A, -, h⟩ := exists_lintegral_le ι
  obtain ⟨C, c⟩ := b (isCompact_box 1 (N : ℚ)⁻¹)
  refine ⟨max (A * C) 1, by positivity, fun φ l => (h μ N C z c φ l).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_left ..) (φ.seminorm_nonneg _)

theorem integrates (b : Bounded μ) : Integrates μ := fun φ =>
  have ⟨_, _, h⟩ := b.lintegral_le φ.level_pos.ne'
  ⟨φ.continuous.aestronglyMeasurable, (h φ dvd_rfl).trans_lt ENNReal.ofReal_lt_top⟩

theorem abs_integral_le (b : Bounded μ) (z : N ≠ 0) : ∃ k, ∃ C > 0, ∀ φ : Test ι ℝ, φ.level ∣ N → |∫ x, φ x ∂μ| ≤ C * φ.seminorm k := by
  obtain ⟨C, p, h⟩ := b.lintegral_le z
  refine ⟨_, C, p, fun φ l => (ENNReal.ofReal_le_ofReal_iff (mul_nonneg p.le (φ.seminorm_nonneg _))).1 (le_trans ?_ (h φ l))⟩
  rw [← Real.enorm_eq_ofReal_abs]; exact enorm_integral_le_lintegral_enorm _

end Bounded

theorem exists_compact_near (φ : Test ι ℝ) (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ ψ : Test ι ℝ, HasCompactSupport ψ ∧ (φ - ψ).level ∣ φ.level ∧ (φ - ψ).seminorm k ≤ ε := by
  classical
  let f : ContDiffBump (0 : Euc ι) := ⟨1, 2, one_pos, one_lt_two⟩
  let F := f.hasCompactSupport.toSchwartzMap f.contDiff
  set B := ‖(1 : ℝ)‖ + Schwartz.size k (-F)
  set M := φ.seminorm (k + 1)
  obtain ⟨R, r, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (2 ^ k * B * M / ε))).exists
  have r0 : 0 < R := by positivity
  let L : Euc ι →L[ℝ] Euc ι := R⁻¹ • .id ℝ _
  have nL (u) : ‖L u‖ = ‖u‖ / R := by simp [L, norm_smul, abs_of_pos r0, div_eq_inv_mul]
  let g := (f.hasCompactSupport.comp_smul (inv_ne_zero r0.ne')).toSchwartzMap (f.contDiff.comp L.contDiff)
  let ψ := (Test.cell g 0 (φ.level : ℚ)⁻¹).mul φ
  have e (x) : ψ x = f (L (real x)) * φ x := by
    by_cases z : φ x = 0
    · simp [ψ, z]
    · rw [Test.mul_apply, Test.cell_apply _ _ (by simpa using φ.level_pos.ne'), sub_zero, ite_eq_left (φ.hasLevel.support z)]; rfl
  have e' (x) : (φ - ψ) x = (1 + -f (L (real x))) * φ x := by rw [Test.sub_apply, e]; ring
  refine ⟨ψ, .of_support_subset_isCompact (isCompact_box (2 * R) (φ.level : ℚ)⁻¹) fun x m => ?_, (Test.hasLevel_iff.1 ⟨φ.level_pos.ne', ?_, ?_⟩).2,
    Test.seminorm_le_iff.2 fun y => Schwartz.decays_iff.1 ?_⟩
  · rw [Function.mem_support, e, mul_ne_zero_iff] at m
    exact ⟨le_of_not_ge fun l => m.1 (f.zero_of_le_dist (by rwa [dist_zero_right, nL, le_div_iff₀ r0])), φ.hasLevel.support m.2⟩
  · exact fun z => φ.hasLevel.support (right_ne_zero_of_mul (e' _ ▸ z))
  · exact fun a b => by rw [e', e', a, φ.hasLevel.periodic a b]
  have b := (((Schwartz.Bound.const k (1 : ℝ)).add (Schwartz.decays (-F) k).bound).comp L le_rfl
    (L.opNorm_le_bound zero_le_one fun u => by rw [nL, one_mul]; exact div_le_self (norm_nonneg _) r)).smul
    (Schwartz.Bound.of_le (Schwartz.decays_iff.2 (Test.seminorm_le_iff.1 (le_refl M) y)) k.le_succ)
  rw [show ⇑((φ - ψ).slice y) = _ from funext fun u => e' (vec u y)]
  refine b.decays_on p.le fun u m => ?_
  have l : R ≤ ‖u‖ := closure_minimal (t := {u | R ≤ ‖u‖}) (fun u m => le_of_not_ge fun l => Function.mem_support.1 m (by
    have : F (L u) = 1 := f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ((nL u).trans_le ((div_le_one r0).2 l)))
    simp [this])) (isClosed_le continuous_const continuous_norm) m
  calc _ = 2 ^ k * B * M / (1 + ‖u‖) := by simp only [one_pow, pow_succ, B]; field_simp
    _ ≤ _ := by rw [div_le_comm₀ (by positivity) p]; linarith

end Grand.Chain.Blocks
