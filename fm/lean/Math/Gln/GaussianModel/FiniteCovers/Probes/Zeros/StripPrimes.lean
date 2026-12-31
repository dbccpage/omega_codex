import Gln.GaussianModel.FiniteCovers.Probes.Zeros.Sums

noncomputable section
namespace FiniteCoverTheory.Probes.Zeros
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes
open Integers (placesOver PrimePlace)

theorem finite_near (x r : ℝ) : {p : Nat.Primes | |log p - x| < r}.Finite :=
  ((finite_le_nat ⌊exp (x + r)⌋₊).preimage Nat.Primes.coe_nat_injective.injOn).subset fun p m =>
    Nat.le_floor (le_exp_of_log_le (by linarith [lt_of_abs_lt m.out]))

def near (x r : ℝ) : Finset Nat.Primes := (finite_near x r).toFinset

theorem mem_near {x r : ℝ} {p} : p ∈ near x r ↔ |log p - x| < r := Finite.mem_toFinset _

theorem exists_pow_ge (B : ℝ) : ∃ k : ℕ, ∀ Q ≥ 2, B ≤ Q ^ k :=
  (pow_unbounded_of_one_lt B one_lt_two).imp fun k l _ q => l.le.trans (pow_le_pow_left₀ two_pos.le q k)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} (rate : HasRate P.D P.θ)
include rate

theorem rate_pow : ∃ C : ℕ, ∀ (g : Z → ℝ) (T : Finset Nat.Primes) ⦃Q x A : ℝ⦄, 2 ≤ Q → Q ^ C ≤ exp x → 0 ≤ A → (∀ z, g z ≠ 0 → |Z.pos z - x| ≤ 1) →
    (∀ p v, g (P.θ (p, v)) ≠ 0 → p ∈ T) → (∀ y z, |g y - g z| ≤ A * dist y z) → Upper P.D T (fun p v => g (P.θ (p, v))) ((∫ z, g z) + A * Q⁻¹ ^ 7) := by
  obtain ⟨c, c0, H⟩ := rate
  obtain ⟨B, H⟩ := H 1
  obtain ⟨k, hk⟩ := exists_pow_ge B
  refine ⟨⌈(k + 7) / c⌉₊, fun g T Q x A Q2 high A0 s t lip => ⟨_, fun p _ => ⟨?_, .of_forall fun _ => le_rfl⟩, ?_⟩⟩
  · have c : Continuous g := (LipschitzWith.of_dist_le' lip).continuous
    obtain ⟨B, b⟩ := c.bounded_above_of_compact_support (.intro (Z.isCompact_preimage_pos (isCompact_closedBall x 1)) fun z m => by_contra fun e => m (s z e))
    exact .of_bound (c.measurable.comp (P.measurable_θ.comp measurable_prodMk_left)).aestronglyMeasurable B (.of_forall fun _ => b _)
  have := H (fun z => g (z * Z.real x)) A (fun z e => by simpa [Z.pos_mul] using s _ e) (fun y z => by simpa using lip (y * Z.real x) (z * Z.real x)) (Z.real x)
  simp only [inv_mul_cancel_right, integral_mul_right_eq_self g, Z.pos_real] at this
  rw [tsum_eq_sum (s := T) fun p m => by simp [show ∀ v, g (P.θ (p, v)) = 0 from fun v => by_contra fun e => m (t p v e)], neg_mul, exp_neg] at this
  have Q0 : 0 < Q := by linarith
  have e : Q ^ (k + 7) ≤ exp (c * x) := by
    rw [← log_le_iff_le_exp (by positivity), log_pow] at high ⊢
    have := log_nonneg (show 1 ≤ Q by linarith)
    grw [← high, ← Nat.le_ceil]; push_cast; field_simp; rfl
  refine sub_le_iff_le_add'.1 ((le_of_abs_le this).trans ?_)
  grw [hk Q Q2, ← e]; rw [pow_add]; field_simp; rfl

theorem sum_near_le : ∃ C : ℕ, ∀ ⦃Q x ℓ : ℝ⦄, 2 ≤ Q → Q ^ C ≤ exp x → ℓ ∈ Icc Q⁻¹ (1 / 2) → ∑ p ∈ near x ℓ, log p / p ≤ 9 * ℓ := by
  refine (rate_pow rate).imp fun C H Q x ℓ Q2 high l => ?_
  have Q0 : 0 < Q := by linarith
  have l0 := (inv_pos.2 Q0).trans_le l.1
  have h := (H (fun z => max (2 * ℓ - |Z.pos z - x|) 0) (near x (2 * ℓ)) Q2 high zero_le_one (fun z e => by simp at e; linarith [l.2]) (by simp [mem_near]) fun y z => by
    refine (abs_max_sub_max_le_abs ..).trans ?_
    rw [sub_sub_sub_cancel_left, dist_comm]
    exact (abs_abs_sub_abs_le ..).trans (by simpa using Z.abs_pos_sub_le z y)).sum_le (by simp)
  simp only [Plane.pos_θ, integral_const, probReal_univ, one_smul] at h
  have a : ∫ z, max (2 * ℓ - |Z.pos z - x|) 0 ≤ mass (constIndicatorProfile (2 * ℓ) (Z.pos ⁻¹' Ioo (x - 2 * ℓ) (x + 2 * ℓ))) := by
    refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (Local.isOpenProfile_constIndicatorProfile_Icc (by positivity) (isOpen_Ioo.preimage Z.continuous_pos)
      (preimage_mono Ioo_subset_Icc_self)).profile.integrable (.of_forall fun z => ?_)
    by_cases m : |Z.pos z - x| < 2 * ℓ <;> simp [constIndicatorProfile, ← Real.ball_eq_Ioo, Real.dist_eq, m, l0.le]
    exact not_lt.1 m
  rw [Cells.mass_strip (by linarith)] at a
  have b : (∑ p ∈ near x ℓ, log p / p) * ℓ ≤ ∑ p ∈ near x (2 * ℓ), log p / p * max (2 * ℓ - |log p - x|) 0 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun p m => mul_le_mul_of_nonneg_left (le_max_of_le_left (by linarith [mem_near.1 m])) (weight_pos p).le).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => mem_near.2 (by linarith [mem_near.1 m])) fun p _ _ => mul_nonneg (weight_pos p).le (le_max_right ..))
  have c : Q⁻¹ ^ 7 ≤ ℓ ^ 2 := by grw [l.1]; exact pow_le_pow_of_le_one l0.le (by linarith [l.2]) (by norm_num)
  exact le_of_mul_le_mul_right (by linarith) l0

theorem upper_window : ∃ C : ℕ, ∀ ⦃β F : Z → ℝ⦄ ⦃Q ξ η x A : ℝ⦄ ⦃T : Finset Nat.Primes⦄, 2 ≤ Q → Q ^ C ≤ exp (ξ - x) → P.IsTestProfile β ξ η →
    (∀ u, variation β u ≤ Q * dist u 1) → Integrable F → (∀ y, |F y| ≤ A) → (∀ y, F y ≠ 0 → Z.pos y ∈ Icc x (x + 1)) →
    (∀ p v y, F y ≠ 0 → β (y * P.θ (p, v)) ≠ 0 → p ∈ T) → Upper P.D T (fun p v => ∫ y, F y * β (y * P.θ (p, v))) ((∫ y, F y) * mass β + A * Q * Q⁻¹ ^ 7) := by
  refine (rate_pow rate).imp fun C H β F Q ξ η x A T Q2 high b var i bd s t => ?_
  have j := b.profile.profile.integrable
  have A0 := (abs_nonneg _).trans (bd 1)
  have k (u) : Integrable fun y => F y * β (y * u) := (j.comp_mul_right u).bdd_mul i.1 (.of_forall bd)
  have ne {u} (e : ∫ y, F y * β (y * u) ≠ 0) : ∃ y, F y ≠ 0 ∧ β (y * u) ≠ 0 := by simp only [← mul_ne_zero_iff]; contrapose! e; simp [e]
  refine (H (fun u => ∫ y, F y * β (y * u)) T (A := A * Q) Q2 high (by positivity) (fun u e => ?_) (fun p v e => let ⟨y, a, b⟩ := ne e; t p v y a b)
    fun u u' => ?_).of_le ?_ fun _ _ _ => le_rfl
  · obtain ⟨y, a, c⟩ := ne e
    exact abs_le.2 ⟨by linarith [(s y a).2, (b.pos_mem c).1, Z.pos_mul y u], by linarith [(s y a).1, (b.pos_mem c).2, Z.pos_mul y u, b.η_le]⟩
  · rw [← integral_sub (k u) (k u')]
    refine (norm_integral_le_of_norm_le (G := ℝ) (((j.comp_mul_right u).sub (j.comp_mul_right u')).abs.const_mul A) (.of_forall fun y => ?_)).trans ?_
    · rw [← mul_sub, norm_mul]; exact mul_le_mul_of_nonneg_right (bd y) (abs_nonneg _)
    have := var (u'⁻¹ * u)
    rw [variation, ← integral_mul_right_eq_self _ u', ← dist_mul_left u'] at this
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using this) A0
  rw [← integral_integral_swap (μ := volume) (ν := volume) (f := fun y u => F y * β (y * u)) ((measurePreserving_prod_mul _ _).integrable_comp_of_integrable (i.mul_prod j))]
  simp only [integral_const_mul, integral_mul_left_eq_self β, integral_mul_const, mass, le_refl]

theorem upper_meanOver : ∃ C : ℕ, ∀ ⦃β F : Z → ℝ⦄ ⦃Q ξ η A : ℝ⦄ ⦃T : Finset Nat.Primes⦄, 2 ≤ Q → Q ^ C ≤ exp ξ → P.IsTestProfile β ξ η → Q⁻¹ ≤ mass β →
    (∀ u, variation β u ≤ Q * dist u 1) → Integrable F → 0 ≤ A → (∀ y, F y ≠ 0 → |F y| ≤ Q * A ∧ |Z.pos y| ≤ log Q + 1) →
    (∀ p v z, β z ≠ 0 → F (z * (P.θ (p, v))⁻¹) ≠ 0 → p ∈ T) → Upper P.D T (fun p v => meanOver β fun z => F (z * (P.θ (p, v))⁻¹)) ((∫ y, F y) + A * η) := by
  obtain ⟨C, H⟩ := upper_window rate
  obtain ⟨C', H'⟩ := exists_pow_ge (exp 2)
  refine ⟨C + (C' + 1), fun β F Q ξ η A T Q2 high b μQ var i A0 bd t => ?_⟩
  have Q0 : 0 < Q := by linarith
  have μ := b.pos
  let s := Finset.Icc ⌊-(log Q + 1)⌋ ⌊log Q + 1⌋
  let f (k : ℤ) := (Z.pos ⁻¹' (Int.floor ⁻¹' {k})).indicator F
  have fi (k) : Integrable (f k) := i.indicator (Z.measurable_pos (Int.measurable_floor (.singleton k)))
  have ne {k y} (e : f k y ≠ 0) : ⌊Z.pos y⌋ = k ∧ F y ≠ 0 := indicator_apply_ne_zero.1 e
  have fb (k y) : |f k y| ≤ Q * A := by
    by_cases e : f k y = 0
    exacts [by rw [e, abs_zero]; positivity, (norm_indicator_le_norm_self F y).trans (bd y (ne e).2).1]
  have sum (y) : ∑ k ∈ s, f k y = F y := by
    by_cases e : F y = 0
    · exact e ▸ Finset.sum_eq_zero fun k _ => by_contra fun n => (ne n).2 e
    have := abs_le.1 (bd y e).2
    exact (Finset.sum_eq_single_of_mem _ (Finset.mem_Icc.2 ⟨Int.floor_mono this.1, Int.floor_mono this.2⟩) fun k _ n =>
      by_contra fun e => n (ne e).1.symm).trans (indicator_of_mem (by exact rfl) F)
  have lo := Int.sub_one_lt_floor (-(log Q + 1))
  have hi := Int.floor_le (log Q + 1)
  have U (k) (m : k ∈ s) := H (x := k) (T := T) Q2 (by
      rw [exp_sub, le_div_iff₀ (exp_pos _)]
      grw [← high, show (k : ℝ) ≤ 2 + log Q by linarith [Int.le_floor.1 (Finset.mem_Icc.1 m).2], exp_add, exp_log Q0, H' Q Q2, pow_add, pow_succ])
    b var (fi k) (fb k) (fun y e => Ico_subset_Icc_self (Int.floor_eq_iff.1 (ne e).1)) fun p v y e n => t p v _ n (by simpa using (ne e).2)
  refine ((Upper.sum U).mul (inv_pos.2 μ).le).of_le ?_ fun p _ v => le_of_eq ?_
  · have card : s.card ≤ Q ^ 3 := by
      have l := log_nonneg (show 1 ≤ Q by linarith)
      have : (s.card : ℝ) = ⌊log Q + 1⌋ + 1 - ⌊-(log Q + 1)⌋ := mod_cast Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))
      nlinarith [log_le_sub_one_of_pos Q0, mul_le_mul Q2 Q2 two_pos.le Q0.le]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← integral_finsetSum _ fun k _ => fi k, Finset.sum_const, nsmul_eq_mul, inv_mul_le_iff₀ μ, mul_add, mul_comm]
    simp only [sum, add_le_add_iff_left]
    calc _ ≤ Q ^ 3 * (Q * A * Q * Q⁻¹ ^ 7) := by gcongr
      _ = Q⁻¹ * (A * Q⁻¹) := by field_simp
      _ ≤ _ := by gcongr; exact μQ.trans b.mass_le
  rw [← integral_finsetSum _ fun k _ => (b.profile.profile.integrable.comp_mul_right _).bdd_mul (fi k).1 (.of_forall (fb k)), meanOver, div_eq_inv_mul,
    ← integral_mul_right_eq_self _ (P.θ (p, v))]
  simp only [← Finset.sum_mul, sum, mul_inv_cancel_right, mul_comm (β _)]

end FiniteCoverTheory.Probes.Zeros
