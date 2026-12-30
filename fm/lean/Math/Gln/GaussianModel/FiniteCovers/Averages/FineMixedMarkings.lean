import Gln.GaussianModel.FiniteCovers.Averages.OrdinaryMarkings
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

noncomputable section
namespace FiniteCoverTheory.Averages
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.SlidingFunctions MeasureTheory Filter Topology Real Set
open scoped BigOperators

section
variable {Ω X : Type} [Fintype Ω] [MeasurableSpace X] {μ : Measure X} {F : X → ℝ} {G : Ω → X → ℝ} {a : Ω → ℝ} {δ ε s : ℝ}

theorem bddReal_expect (h : ∀ c, BddReal (G c)) : BddReal (𝔼 c, G c ·) := by
  simp only [Finset.expect_eq_sum_div_card]; exact (bddReal_sum h).div_const _

theorem integral_expect [IsFiniteMeasure μ] (h : ∀ c, BddReal (G c)) : ∫ x, 𝔼 c, G c x ∂μ = 𝔼 c, ∫ x, G c x ∂μ := by
  simp only [Finset.expect_eq_sum_div_card, integral_div, integral_finsetSum _ fun c _ => (h c).integrable]

theorem expect_integral_le [IsFiniteMeasure μ] (h : ∀ c, BddReal (G c)) (l : ∀ᵐ x ∂μ, 𝔼 c, G c x ≤ δ) : 𝔼 c, ∫ x, G c x ∂μ ≤ μ.real univ * δ := by
  simpa [integral_expect h] using integral_mono_ae (bddReal_expect h).integrable (integrable_const δ) l

variable [IsProbabilityMeasure μ]

theorem abs_mean_sub_le (h : BddReal F) (a : ℝ) : |∫ x, F x ∂μ - a| ≤ ∫ x, |F x - a| ∂μ := by
  simpa [integral_sub h.integrable] using abs_integral_le_integral_abs (μ := μ) (f := (F · - a))

theorem mean_le_of [Nonempty Ω] (h : ∀ c, BddReal (G c)) (l : ∀ c, ∫ x, G c x ∂μ ≤ ε) (p : 0 ≤ s) (n : ∀ x, 0 ≤ F x)
    (k : ∀ᵐ x ∂μ, 𝔼 c, (F x - s * G c x) ≤ δ) : ∫ x, F x ∂μ ≤ δ + s * ε := by
  have i := ((bddReal_expect h).integrable (μ := μ)).const_mul s
  refine (integral_mono_of_nonneg (.of_forall n) ((integrable_const δ).fun_add i) (k.mono fun x k => ?_)).trans ?_
  · simpa [Finset.expect_sub_distrib, Finset.mul_expect] using k
  · grw [integral_add (integrable_const δ) i, integral_const_mul, integral_expect h, Finset.expect_le Finset.univ_nonempty fun c _ => l c]; simp

theorem mean_law [Nonempty Ω] (h : ∀ c, BddReal (G c)) (l : ∀ c, ∫ x, |G c x - a c| ∂μ ≤ ε) (p : 0 ≤ s) (k : ∀ᵐ x ∂μ, 𝔼 c, |F x - s * G c x| ≤ δ) :
    ∫ x, |F x - 𝔼 c, s * a c| ∂μ ≤ δ + s * ε := by
  refine mean_le_of (fun c => ((h c).sub (.const _)).abs) l p (by simp) (k.mono fun x k => le_trans ?_ k)
  rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_le_iff_le_add, ← Finset.expect_add_distrib]
  refine le_trans (by simp [Finset.expect_sub_distrib]) ((Finset.abs_expect_le _ fun c => F x - s * a c).trans (Finset.expect_le_expect fun c _ => ?_))
  simpa [← mul_sub, abs_of_nonneg p] using abs_sub_le (F x) (s * G c x) (s * a c)

end

variable {L : Lin} [World L] {Z Z' : Flow} {ι : Type} {W : Loads Z ι} {m : ι → Z → L.SubspaceFlag} {M : Z → L.SubspaceFlag} {J ξ : ℝ}

theorem _root_.FiniteCoverTheory.Loads.Fine.within {q : Onto Z Z'} {j : ℕ} (h : W.Fine q j m) (l : (2 : ℝ) ≤ j) : W.Within j (log j) m :=
  ⟨h.measurable, by linarith, by simpa using h.card, ⟨(Nat.cast_inv_le_one j).trans h.price.1, h.price.2⟩,
    fun i ζ => by have := Averages.sq_norm_le (h.moment i ζ); simp at this; nlinarith, ⟨log_natCast_nonneg j, log_le_self (by simp)⟩, fun _ a _ => h.support a⟩

theorem _root_.FiniteCoverTheory.Loads.exists_within (W : Loads Z ι) {B} (h : ConstantMarks B m) : ∃ J : ℕ, W.Within J J m := by
  choose ξ s using fun i => (W.confined i).support
  refine Eventually.exists (f := atTop) ?_
  filter_upwards [eventually_cast_ge 1, eventually_cast_ge W.index.card, eventually_cast_ge W.price⁻¹, eventually_cast_ge W.price,
    eventually_cast_ge √(max B 0 + 1), W.index.eventually_all.2 fun i _ => eventually_cast_ge (ξ i)] with J a b c d e f
  exact ⟨h.1, a, b, ⟨inv_le_of_inv_le₀ W.price_pos c, d⟩, fun i ζ => (le_sqrt_of_sq_le (Averages.sq_norm_le (h.moment i ζ))).trans e, by simp,
    fun i k ζ n => (s i ζ n).trans (f i k)⟩

theorem _root_.FiniteCoverTheory.Loads.Picks.marked (h : W.Picks m M) (k : W.Within J ξ m) : Marked M := ⟨⟨h.1, _, h.norm_le k⟩, _, h.support k⟩

theorem tiny_exp {f : ℕ → ℝ} (h : ∀ k : ℕ, ∀ᶠ j : ℕ in atTop, f j ≤ -(k * log j)) : Tiny fun j => exp (f j) := fun k => by
  filter_upwards [h k, eventually_cast_ge 1] with j l p
  grw [abs_exp, l, exp_neg, exp_nat_mul, exp_log (by linarith)]

theorem tiny_exp_sqrt : Tiny fun j => exp (-√j) := .exp_neg (by simpa [sqrt_eq_rpow] using eventually_far one_pos (a := 1 / 2) (by simp))

private theorem sizes (C : ℝ) (k : ℕ) : ∀ᶠ j : ℕ in atTop,
    17 * j ^ 4 * (j ^ (k + 7)) ^ 4 * exp (-2 * √j) + 12 * j ^ 2 * (j ^ (k + 7)) ^ 2 * exp (-j) ≤ exp (-√j) ∧
      (∀ x, log j ^ 2 / 2 ≤ x → C * exp (-(x - log j) / 4) ≤ (((j : ℝ) ^ (k + 7)) ^ 2)⁻¹) ∧ 31 * (j : ℝ) ^ 4 / j ^ (k + 7) ≤ ((j : ℝ) ^ k)⁻¹ := by
  have a : Tiny fun j => exp (-(log j ^ 2 / 2 - log j) / 4) := tiny_exp fun k => (eventually_log_ge (8 * k + 2)).mono fun j l => by nlinarith [log_natCast_nonneg j]
  filter_upwards [eventually_cast_ge 31, (a.mul_left (g := fun j => (j ^ (k + 7)) ^ 2 * |C|) (by moderate)).eventually_le one_pos,
    (tiny_exp_sqrt.mul_left (g := fun j => 17 * j ^ 4 * (j ^ (k + 7)) ^ 4 + 12 * j ^ 2 * (j ^ (k + 7)) ^ 2) (by moderate)).eventually_le one_pos] with j big a b
  refine ⟨?_, fun x far => ?_, ?_⟩
  · have : exp (-j) ≤ exp (-2 * √j) := exp_le_exp.2 (by nlinarith only [sq_sqrt j.cast_nonneg, le_sqrt_of_sq_le (show 2 ^ 2 ≤ (j : ℝ) by linarith only [big])])
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left this (by positivity))).trans ?_
    rw [← add_mul, show -2 * √j = -√j + -√j by ring, exp_add, ← mul_assoc]; exact mul_le_of_le_one_left (exp_nonneg _) b
  · rw [← one_div, le_div_iff₀' (by positivity), ← mul_assoc]; refine le_trans ?_ a; gcongr; exact le_abs_self C
  · calc _ ≤ (j : ℝ) ^ 3 * j ^ 4 / j ^ (k + 7) := by gcongr; exact big.trans (le_self_pow₀ (by linarith only [big]) (by simp))
      _ = _ := by field_simp; ring

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Frobenius D Z)

theorem abs_sq_sub_le (h : W.Picks m M) (k : W.Within J ξ m) (t z) :
    |‖T.mixed W m t z‖ ^ 2 - W.price ^ 2 * ‖T.avg M t z‖ ^ 2| ≤ 24 * J ^ 3 * d2 (T.mixed W m t z) (W.price • T.avg M t z) := by
  have one := k.one; have p := W.price_pos; have r := k.reach.1
  have l : 8 * ξ + 4 ≤ 12 * J := by linarith [k.reach.2]
  rw [← mul_pow, ← Flag.norm_smul _ p.le, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (Flag.norm_nonneg _) (Flag.norm_nonneg _))]
  refine mul_le_mul ?_ (by simpa using abs_dist_sub_le (Sq.mk (T.mixed W m t z)) ⟨W.price • T.avg M t z⟩ ⟨0⟩) (by simp) (by positivity)
  grw [Flag.norm_smul _ p.le, T.norm_avg_le (h.marked k), T.total_le (fun ζ => (abs_of_nonneg (Flag.norm_nonneg _)).trans_le (h.norm_le k ζ)) r (by simpa using h.support k),
    T.norm_mixed_le W k.bddFlags, T.weigh_le W z (fun i => (k.bddFlags i).norm) fun i _ ζ _ => k.norm i ζ, T.burden_le W z r W.leStrengthBoundPrice k.support, l, k.price.2]
  linarith

variable (q : Onto Z Z')

theorem _root_.GaussianFoundations.SlidingFunctions.Frobenius.exists_choices : ∃ ε, Tiny ε ∧ ∀ᶠ j : ℕ in atTop, 0 < ε j ∧ ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Ω → Z → L.SubspaceFlag), (∀ c, W.Picks m (M c)) ∧ (∀ c, FineOn q j (M c)) ∧
      ∀ t z, log j ^ 2 / 2 ≤ Z.pos z → 𝔼 c, d2 (T.mixed W m t z) (W.price • T.avg (M c) t z) ≤ ε j := by
  obtain ⟨C, h⟩ := exists_ordinary T
  refine exists_tiny (P := fun j ε => ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m → ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (M : Ω → Z → L.SubspaceFlag),
    (∀ c, W.Picks m (M c)) ∧ (∀ c, FineOn q j (M c)) ∧ ∀ t z, log j ^ 2 / 2 ≤ Z.pos z → 𝔼 c, d2 (T.mixed W m t z) (W.price • T.avg (M c) t z) ≤ ε) fun k => ?_
  filter_upwards [eventually_cast_ge 2, sizes C k] with j big ⟨a, b, c⟩ ι W m f
  obtain ⟨e, i, l, s⟩ := f.steady
  have w := f.within big
  obtain ⟨Ω, _, _, M, P, S, near⟩ := h q (J := j) (n := j ^ (k + 7)) (ρ := exp (-j)) (δ := exp (-2 * √j)) w
    (pow_pos (Nat.cast_pos.1 (two_pos.trans_le big)) _) (exp_nonneg _) (exp_nonneg _) i l s
  rw [Nat.cast_pow] at S near
  exact ⟨Ω, inferInstance, inferInstance, M, P, fun c => ⟨(P c).isMarking f.1 w.support, (S c).imp fun e h => ⟨h.1, h.2.1.trans a, h.2.2⟩⟩,
    fun t z far => (near t z (b _ far)).trans c⟩

theorem _root_.GaussianFoundations.SlidingFunctions.Frobenius.exists_fineOn (A : ℕ) : ∀ᶠ j : ℕ in atTop, ∀ (ι : Type) (W : Loads Z ι) (m : ι → Z → L.SubspaceFlag), W.Fine q j m →
    ∀ (I : Type) [Fintype I] (t ξ : I → ℝ), (∀ i, log j ^ 2 / 2 ≤ ξ i) → ∃ M, W.Picks m M ∧ FineOn q j M ∧
      ∀ i, ∫ z in unitBand Z (ξ i), d2 (T.mixed W m (t i) z) (W.price • T.avg M (t i) z) ≤ Fintype.card I * ((j : ℝ) ^ A)⁻¹ := by
  obtain ⟨ε, tiny, h⟩ := T.exists_choices q
  filter_upwards [h, tiny A] with j h small ι W m f I _ t ξ far
  obtain ⟨Ω, _, _, M, P, F, near⟩ := h.2 ι W m f
  have a := Finset.sum_le_card_nsmul .univ _ _ fun i _ => (expect_integral_le (μ := volume.restrict (unitBand Z (ξ i)))
    (fun c => (T.bddFlags_mixed W f.bddFlags measurable_const measurable_id').d2 ((T.bddFlags_avg (F c).marked measurable_const measurable_id').smul (.const _)))
    ((ae_restrict_mem (band_measurableSet ..)).mono fun z b => (near (t i) z ((far i).trans b.1)).trans (le_of_abs_le small))).trans_eq (by rw [probReal_univ, one_mul])
  rw [← Finset.expect_sum_comm, nsmul_eq_mul] at a
  obtain ⟨c, -, l⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty a
  exact ⟨M c, P c, F c, fun i => l.trans' (Finset.single_le_sum (f := fun i => ∫ z in unitBand Z (ξ i), d2 (T.mixed W m (t i) z) (W.price • T.avg (M c) (t i) z))
    (fun _ _ => integral_nonneg fun _ => d2_nonneg ..) (Finset.mem_univ i))⟩

end FiniteCoverTheory.Averages
