import Gln.GaussianModel.AllRanks.TestFunctions.AdeleComparison

noncomputable section

namespace Grand.Test

open MeasureTheory Filter Topology 𝔸
open scoped SchwartzMap FourierTransform Matrix

variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] {N : ℕ}

def ratHeight (t : ι → ℚ) : ℝ := ∏ i, (t i).den * (1 + |(t i : ℝ)|)

theorem one_le_ratHeight (t : ι → ℚ) : 1 ≤ ratHeight t := Finset.one_le_prod₀ fun i _ => one_le_mul_of_one_le_of_one_le (mod_cast (t i).pos) (by simp)
theorem ratHeight_pos (t : ι → ℚ) : 0 < ratHeight t := one_pos.trans_le (one_le_ratHeight t)

omit [Fintype ι] in
theorem ratToFinite_mem_lattice_inv_iff_den_dvd {t : ι → ℚ} (n : N ≠ 0) : ratToFinite t ∈ lattice ι (N : ℚ)⁻¹ ↔ ∀ i, (t i).den ∣ N := by
  refine ratToFinite_mem_lattice.trans (forall_congr' fun i => ⟨fun ⟨m, e⟩ => ?_, fun ⟨c, e⟩ => ⟨c * (t i).num, ?_⟩⟩)
  · have := Rat.den_dvd m N
    rwa [Rat.divInt_eq_div, div_eq_inv_mul, Int.cast_natCast, e, Int.natCast_dvd_natCast] at this
  · rw [inv_mul_eq_iff_eq_mul₀ (by simpa), e]; push_cast; rw [← Rat.mul_den_eq_num]; ring

theorem ratHeight_le {t : ι → ℚ} (n : N ≠ 0) (m : ratToFinite t ∈ lattice ι (N : ℚ)⁻¹) : ratHeight t ≤ (N * (1 + ‖real (rat t)‖)) ^ Fintype.card ι := by
  rw [← Finset.card_univ, ← Finset.prod_const, ratHeight]
  gcongr with i
  exacts [Nat.le_of_dvd n.bot_lt ((ratToFinite_mem_lattice_inv_iff_den_dvd n).1 m i), PiLp.norm_apply_le (real (rat t)) i]

theorem summable_pi {α : Type} {f : α → ℝ} (p : ∀ a, 0 ≤ f a) (s : Summable f) : Summable fun t : ι → α => ∏ i, f (t i) := by
  classical
  have q (t : ι → α) : 0 ≤ ∏ i, f (t i) := Finset.prod_nonneg fun _ _ => p _
  refine summable_of_sum_le (c := ∏ _ : ι, ∑' a, f a) q fun S => (Finset.sum_le_sum_of_subset_of_nonneg
    (t := Fintype.piFinset fun i => S.image (· i)) (fun t m => Fintype.mem_piFinset.2 fun _ => Finset.mem_image_of_mem _ m) fun t _ _ => q t).trans ?_
  rw [← Finset.prod_univ_sum _ fun _ => f]
  exact Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => p _) fun _ _ => s.sum_le_tsum _ fun _ _ => p _

variable (ι) in
theorem summable_ratHeight : Summable fun t : ι → ℚ => (ratHeight t ^ 4)⁻¹ := by
  simp only [ratHeight, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
  refine summable_pi (f := fun q : ℚ => ((q.den * (1 + |(q : ℝ)|)) ^ 4)⁻¹) (fun _ => by positivity) ?_
  have a := Real.summable_nat_pow_inv.2 one_lt_two
  have b : Summable fun m : ℤ => ((|(m : ℝ)| + 1) ^ 2)⁻¹ := by apply Summable.of_nat_of_neg <;> simpa using (summable_nat_add_iff 1).2 a
  refine ((a.mul_of_nonneg b (fun _ => by positivity) fun _ => by positivity).comp_injective (i := fun q : ℚ => (q.den, q.num))
    fun _ _ h => Rat.ext (congrArg Prod.snd h) (congrArg Prod.fst h)).of_nonneg_of_le (fun _ => by positivity) fun q => ?_
  have o : (1 : ℝ) ≤ q.den := mod_cast q.pos
  have e : |(q.num : ℝ)| = q.den * |(q : ℝ)| := by rw [Rat.cast_def q, abs_div, Nat.abs_cast]; field_simp
  rw [pow_add _ 2 2, mul_inv]
  dsimp only [Function.comp]
  gcongr <;> linarith [abs_nonneg (q.num : ℝ)]

section
variable [NormedSpace ℝ E]

theorem ratHeight_mul_le (φ : Test ι E) (a t) : ratHeight t ^ a * ‖φ (rat t)‖ ≤ φ.gauge (Fintype.card ι * a) := by
  obtain z | n := eq_or_ne (φ (rat t)) 0
  · simp [z, φ.gauge_nonneg]
  · have := ratHeight_pos t
    grw [ratHeight_le φ.level_ne_zero (φ.hasLevel.support n), ← pow_mul, mul_pow, mul_assoc, le_seminorm]; rfl

theorem norm_rat_le (φ : Test ι E) (t) : ‖φ (rat t)‖ ≤ (ratHeight t ^ 4)⁻¹ * φ.gauge (Fintype.card ι * 4) :=
  (le_inv_mul_iff₀ (pow_pos (ratHeight_pos t) 4)).2 (φ.ratHeight_mul_le 4 t)

end

theorem summable_rat {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Test ι E) : Summable fun t => ‖φ (rat t)‖ :=
  ((summable_ratHeight ι).mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) φ.norm_rat_le

variable (ι E) in
theorem tsum_rat_le [NormedSpace ℝ E] : ∃ C > 0, ∀ φ : Test ι E, ∑' t, ‖φ (rat t)‖ ≤ C * φ.gauge (Fintype.card ι * 4) :=
  ⟨max (∑' t : ι → ℚ, (ratHeight t ^ 4)⁻¹) 1, by simp, fun φ => (hasSum_le φ.norm_rat_le φ.summable_rat.hasSum ((summable_ratHeight ι).hasSum.mul_right _)).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (φ.gauge_nonneg _))⟩

theorem summable_affine [NormedSpace ℝ E] [DecidableEq ι] (φ : Test ι E) (g : GL ι 𝔸) (v) : Summable fun t => ‖φ (g.1 *ᵥ rat t + v)‖ := by
  simpa using (g⁻¹ • translate (-v) φ).summable_rat

theorem tsum_cell [NormedSpace ℝ E] (f : 𝓢(Euc ι, E)) : ∑' t, cell f 0 1 (rat t) = ∑' m : ι → ℤ, f (WithLp.toLp 2 fun i => m i) := by
  classical
  simp only [cell_apply _ _ one_ne_zero, sub_zero, finite_rat]
  refine ((Int.cast_injective (α := ℚ)).comp_left.tsum_eq fun t h => ?_).symm.trans (tsum_congr fun m => by simp [ratToFinite_mem_lattice, real_rat])
  choose m e using ratToFinite_mem_lattice.1 (ite_ne_right_iff.1 h).1
  exact ⟨m, funext (by simpa using e)⟩

variable [NormedSpace ℂ E]

theorem poisson [CompleteSpace E] (φ : Test ι E) : ∑' t, transform φ (rat t) = ∑' t, φ (rat t) := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).2 fun L => ?_
  have e (φ : Test ι ℂ) (t : ι → ℚ) : φ.old (Automorphic.Tate.rat t) = φ (rat t) := by
    simp only [old, Automorphic.Tate.rat_apply, ← toAdele_algebraMap, toAdele.symm_apply_apply]; rfl
  have := (map (L.restrictScalars ℝ) φ).bruhat_adelicTest.sum_rat.symm
  rw [transform_adelicTest, transform_map, tsum_congr (e _), tsum_congr (e _)] at this
  rw [L.map_tsum (transform φ).summable_rat.of_norm, L.map_tsum φ.summable_rat.of_norm]
  exact this

theorem poisson_shift [CompleteSpace E] (φ : Test ι E) (v) : ∑' t, (psi (v ⬝ᵥ rat t) : ℂ) • transform φ (rat t) = ∑' t, φ (rat t + v) := by
  simpa [transform_translate] using (translate (-v) φ).poisson

theorem poisson_affine [CompleteSpace E] [DecidableEq ι] (φ : Test ι E) (g : GL ι 𝔸) (v) :
    ∑' t, φ (g.1 *ᵥ rat t + v) = (absDet g)⁻¹ • ∑' t, (psi (v ⬝ᵥ (dualGL g).1 *ᵥ rat t) : ℂ) • transform φ ((dualGL g).1 *ᵥ rat t) := by
  simpa only [transform_act, tsum_const_smul'', transform_translate, act_apply, inv_inv, translate_apply, sub_neg_eq_add, neg_neg, map_inv absDet] using!
    (g⁻¹ • translate (-v) φ).poisson.symm

theorem _root_.Grand.Schwartz.poisson [CompleteSpace E] (f : 𝓢(Euc ι, E)) :
    ∑' m : ι → ℤ, 𝓕 f (WithLp.toLp 2 fun i => m i) = ∑' m : ι → ℤ, f (WithLp.toLp 2 fun i => m i) := by
  simpa [transform_cell, tsum_cell] using (cell f 0 1).poisson

end Grand.Test
