import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.LocalBigMonodromy.LaplaceTransform.RungeTheorem

set_option autoImplicit false

noncomputable section

open PowerSeries Filter Topology
open scoped Nat PowerSeries.WithPiTopology

namespace MainClauses.AnabelianReciprocity.ProP.Two.Laplace

variable {K : Type} [NormedField K] {ε ε' B B' : ℝ} {f g : K⟦X⟧} {ι : Type*}

@[simp]
theorem moment_zero (n : ℕ) : moment n (0 : K⟦X⟧) = 0 := by simp [moment]

@[simp]
theorem moment_zero_eq_constantCoeff (f : K⟦X⟧) : moment 0 f = constantCoeff f := by simp [moment]

theorem moment_add (n : ℕ) (f g : K⟦X⟧) : moment n (f + g) = moment n f + moment n g := by
  simp [moment, mul_add]

theorem moment_neg (n : ℕ) (f : K⟦X⟧) : moment n (-f) = -moment n f := by simp [moment]

theorem moment_sub (n : ℕ) (f g : K⟦X⟧) : moment n (f - g) = moment n f - moment n g := by
  simp [moment, mul_sub]

theorem moment_smul (n : ℕ) (c : K) (f : K⟦X⟧) : moment n (c • f) = c * moment n f := by
  simp [moment, mul_left_comm]

theorem moment_C_mul (n : ℕ) (c : K) (f : K⟦X⟧) : moment n (C c * f) = c * moment n f := by
  rw [← smul_eq_C_mul, moment_smul]

theorem moment_sum (n : ℕ) (S : Finset ι) (f : ι → K⟦X⟧) :
    moment n (∑ i ∈ S, f i) = ∑ i ∈ S, moment n (f i) := by
  simp [moment, Finset.mul_sum]

theorem moment_mul (n : ℕ) (f g : K⟦X⟧) : moment n (f * g) =
    ∑ i ∈ Finset.range (n + 1), moment i f * moment (n - i) g * n.choose i := by
  rw [moment, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Nat.choose_mul_factorial_mul_factorial (Finset.mem_range_succ_iff.1 hi)]
  simp only [moment, Nat.cast_mul]
  ring

theorem continuous_moment (n : ℕ) : Continuous (moment (K := K) n) :=
  continuous_const.mul (WithPiTopology.continuous_coeff K n)

def functional (f : K⟦X⟧) : Polynomial K →ₗ[K] K :=
  Polynomial.lsum fun n => moment n f • LinearMap.id

theorem functional_apply (f : K⟦X⟧) (Q : Polynomial K) :
    functional f Q = ∑ n ∈ Q.support, moment n f * Q.coeff n := rfl

@[simp]
theorem functional_monomial (f : K⟦X⟧) (n : ℕ) (c : K) :
    functional f (Polynomial.monomial n c) = moment n f * c := by
  simp [functional]

theorem functional_sum (S : Finset ι) (f : ι → K⟦X⟧) (Q : Polynomial K) :
    functional (∑ i ∈ S, f i) Q = ∑ i ∈ S, functional (f i) Q := by
  simp only [functional_apply, moment_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem continuous_functional (Q : Polynomial K) : Continuous fun f : K⟦X⟧ => functional f Q := by
  simp only [functional_apply]
  exact continuous_finsetSum _ fun n _ => (continuous_moment n).mul continuous_const

def MomentBound (ε B : ℝ) (f : K⟦X⟧) : Prop := ∀ n, ‖moment n f‖ ≤ B * ε ^ n

theorem MomentBound.norm_constantCoeff_le (h : MomentBound ε B f) : ‖constantCoeff f‖ ≤ B := by
  simpa using h 0

theorem MomentBound.nonneg (h : MomentBound ε B f) : 0 ≤ B :=
  (norm_nonneg _).trans h.norm_constantCoeff_le

theorem MomentBound.zero (h : MomentBound ε B f) : MomentBound ε B (0 : K⟦X⟧) := fun n => by
  simpa using (norm_nonneg _).trans (h n)

theorem MomentBound.mono (h : MomentBound ε B f) (h0 : 0 ≤ ε) (hε : ε ≤ ε') (hB : B ≤ B') :
    MomentBound ε' B' f := fun n =>
  (h n).trans (mul_le_mul hB (pow_le_pow_left₀ h0 hε n) (by positivity) (h.nonneg.trans hB))

theorem MomentBound.neg (h : MomentBound ε B f) : MomentBound ε B (-f) := fun n => by
  simpa [moment_neg] using h n

theorem MomentBound.smul (h : MomentBound ε B f) (c : K) : MomentBound ε (‖c‖ * B) (c • f) :=
  fun n => by
    rw [moment_smul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h n) (norm_nonneg _)

theorem momentBound_zero (hε : 0 ≤ ε) (hB : 0 ≤ B) : MomentBound ε B (0 : K⟦X⟧) := fun n => by
  rw [moment_zero, norm_zero]
  positivity

theorem momentBound_C (hε : 0 ≤ ε) (c : K) : MomentBound ε ‖c‖ (C c) := by
  rintro (_ | n)
  · simp
  · simp only [moment, coeff_succ_C, mul_zero, norm_zero]
    positivity

theorem momentBound_X (hε : 0 < ε) : MomentBound ε ε⁻¹ (X : K⟦X⟧) := fun n => by
  rw [moment, coeff_X]
  split_ifs with h
  · simp [h, hε.ne']
  · rw [mul_zero, norm_zero]
    positivity

theorem isClosed_momentBound (ε B : ℝ) : IsClosed {f : K⟦X⟧ | MomentBound ε B f} := by
  simp only [MomentBound, Set.ofPred_forall]
  exact isClosed_iInter fun n => isClosed_le (continuous_moment n).norm continuous_const

section Ultrametric

variable [IsUltrametricDist K]

theorem MomentBound.add (hf : MomentBound ε B f) (hg : MomentBound ε B g) :
    MomentBound ε B (f + g) := fun n => by
  rw [moment_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf n) (hg n))

theorem MomentBound.mul (hf : MomentBound ε B f) (hg : MomentBound ε B' g) :
    MomentBound ε (B * B') (f * g) := fun n => by
  rw [moment_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonempty (by simp) fun i hi => ?_
  refine (norm_mul_le_of_le (norm_mul_le_of_le (hf i) (hg (n - i)))
    (IsUltrametricDist.norm_natCast_le_one K _)).trans_eq ?_
  rw [← pow_mul_pow_sub ε (Finset.mem_range_succ_iff.1 hi)]
  ring

end Ultrametric

variable [CharZero K]

theorem coeff_eq_moment (n : ℕ) (f : K⟦X⟧) : coeff n f = (n ! : K)⁻¹ * moment n f := by
  rw [moment, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

theorem ext_moment (h : ∀ n, moment n f = moment n g) : f = g := by
  ext n
  rw [coeff_eq_moment, h, ← coeff_eq_moment]

theorem exists_moment_eq (m : ℕ → K) : ∃ f : K⟦X⟧, ∀ n, moment n f = m n :=
  ⟨mk fun n => (n ! : K)⁻¹ * m n, fun n => by
    rw [moment, coeff_mk, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]⟩

theorem tendsto_iff_moment {u : ι → K⟦X⟧} {l : Filter ι} :
    Tendsto u l (𝓝 f) ↔ ∀ n, Tendsto (fun k => moment n (u k)) l (𝓝 (moment n f)) := by
  refine ⟨fun h n => ((continuous_moment n).tendsto f).comp h, fun h => ?_⟩
  simp only [WithPiTopology.tendsto_iff_coeff_tendsto, coeff_eq_moment]
  exact fun n => (h n).const_mul _

theorem coeff_expSeries_eq_pow_div_factorial₄ (n : ℕ) (a : K) : coeff n (expSeries a) = a ^ n / n ! := by
  simp [expSeries, div_eq_mul_inv]

@[simp]
theorem moment_expSeries (n : ℕ) (a : K) : moment n (expSeries a) = a ^ n := by
  rw [moment, coeff_expSeries_eq_pow_div_factorial₄, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n.factorial_ne_zero)]

@[simp]
theorem constantCoeff_expSeries_eq_one (a : K) : constantCoeff (expSeries a) = 1 := by
  rw [← moment_zero_eq_constantCoeff, moment_expSeries, pow_zero]

@[simp]
theorem expSeries_zero_eq_one₂ : expSeries (0 : K) = 1 := by simp [expSeries]

theorem expSeries_add_eq_mul (a b : K) : expSeries (a + b) = expSeries a * expSeries b :=
  (exp_mul_exp_eq_exp_add a b).symm

theorem isUnit_expSeries (a : K) : IsUnit (expSeries a) :=
  isUnit_iff_constantCoeff.2 (by simp)

theorem expSeries_ne_zero_series (a : K) : expSeries a ≠ 0 := (isUnit_expSeries a).ne_zero

theorem injective_expSeries : Function.Injective (expSeries (K := K)) := fun a b h => by
  simpa using congrArg (moment 1) h

theorem continuous_expSeries : Continuous (expSeries (K := K)) :=
  continuous_iff_continuousAt.2 fun a => tendsto_iff_moment.2 fun n => by
    simpa using (continuous_pow n).tendsto a

theorem rescale_expSeries_eq_expSeries_mul (u a : K) : rescale u (expSeries a) = expSeries (u * a) := by
  rw [expSeries, rescale_rescale, mul_comm, expSeries]

theorem map_expSeries_eq_expSeries_apply (σ : K →+* K) (a : K) :
    PowerSeries.map σ (expSeries a) = expSeries (σ a) := by
  ext n
  simp [coeff_expSeries_eq_pow_div_factorial₄]

theorem momentBound_expSeries {a : K} (h : ‖a‖ ≤ ε) : MomentBound ε 1 (expSeries a) := fun n => by
  simpa using pow_le_pow_left₀ (norm_nonneg a) h n

theorem momentBound_expSeries_sub_one {a : K} (hε : 0 < ε) (h : ‖a‖ ≤ ε) :
    MomentBound ε (‖a‖ / ε) (expSeries a - 1) := by
  rintro (_ | n)
  · simpa using div_nonneg (norm_nonneg a) hε.le
  · rw [← expSeries_zero_eq_one₂, moment_sub, moment_expSeries, moment_expSeries, zero_pow n.succ_ne_zero,
      sub_zero, norm_pow, pow_succ', pow_succ', ← mul_assoc, div_mul_cancel₀ _ hε.ne']
    gcongr

theorem functional_expSeries_mul (a : K) (f : K⟦X⟧) (Q : Polynomial K) :
    functional (expSeries a * f) Q = functional f (Polynomial.taylor a Q) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR => simp only [map_add, hQ, hR]
  | monomial n c =>
    rw [functional_monomial, mul_comm _ f, moment_mul, Polynomial.taylor_monomial, add_pow,
      Finset.sum_mul, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [moment_expSeries, mul_assoc, mul_assoc, ← functional_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    simp only [map_mul, map_pow, map_natCast]
    ring

variable [IsUltrametricDist K]

theorem MomentBound.norm_functional_le (h : MomentBound ε B f) (hε : 0 < ε) (a : K)
    (Q : Polynomial K) : ‖functional (expSeries a * f) Q‖ ≤ B * discGaussNorm₃ ε a Q := by
  rw [functional_expSeries_mul, functional_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg h.nonneg (discGaussNorm_nonneg₄ hε _ _)) fun n _ => ?_
  refine (norm_mul_le_of_le (h n) le_rfl).trans ?_
  rw [mul_assoc, mul_comm (ε ^ n)]
  exact mul_le_mul_of_nonneg_left (le_discGaussNorm₂ hε a Q n) h.nonneg

theorem exists_functional_near (hε : 0 < ε) (a : ι → K) (S : Finset ι) {θ : ι → K}
    (hθ : ∀ i ∈ S, ∀ j ∈ S, ‖a i - a j‖ ≤ ε → θ i = θ j) (B : ℝ) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Q : Polynomial K, ∀ g : ι → K⟦X⟧, (∀ i ∈ S, MomentBound ε B (g i)) →
      ‖functional (∑ i ∈ S, expSeries (a i) * g i) Q -
        moment n (∑ i ∈ S, θ i • (expSeries (a i) * g i))‖ ≤ δ := by
  obtain ⟨η, hη, hηδ⟩ := exists_pos_mul_lt hδ B
  obtain ⟨Q, hQ⟩ := runge_approximation_discs hε a S (fun i => Polynomial.monomial n (θ i))
    (fun i hi j hj h => by rw [hθ i hi j hj h]) hη
  refine ⟨Q, fun g hg => ?_⟩
  rw [functional_sum, moment_sum, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ.le fun i hi => ?_
  rw [moment_smul, mul_comm (θ i), ← functional_monomial, ← map_sub]
  exact ((hg i hi).norm_functional_le hε _ _).trans
    ((mul_le_mul_of_nonneg_left (hQ i hi) (hg i hi).nonneg).trans hηδ.le)

theorem sum_smul_eq_of_sum_eq (hε : 0 < ε) {a θ : ι → K} {S : Finset ι} {g g' : ι → K⟦X⟧}
    (hθ : ∀ i ∈ S, ∀ j ∈ S, ‖a i - a j‖ ≤ ε → θ i = θ j) (hg : ∀ i ∈ S, MomentBound ε B (g i))
    (hg' : ∀ i ∈ S, MomentBound ε B (g' i))
    (h : ∑ i ∈ S, expSeries (a i) * g i = ∑ i ∈ S, expSeries (a i) * g' i) :
    ∑ i ∈ S, θ i • (expSeries (a i) * g i) = ∑ i ∈ S, θ i • (expSeries (a i) * g' i) := by
  refine ext_moment fun n => eq_of_forall_dist_le fun δ hδ => ?_
  obtain ⟨Q, hQ⟩ := exists_functional_near hε a S hθ B n hδ
  rw [dist_eq_norm]
  refine norm_sub_le_trans ?_ (hQ g' hg')
  rw [norm_sub_rev, ← h]
  exact hQ g hg

end MainClauses.AnabelianReciprocity.ProP.Two.Laplace
