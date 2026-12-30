import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.PadicRootEstimates.InterpolationNorm
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Finset

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

theorem norm_sub_pow_eq_norm_sub_one {e z : K} (he : ‖e - 1‖ < 1) (h : ‖e - 1‖ < ‖z - 1‖) (i : ℕ) :
    ‖z - e ^ i‖ = ‖z - 1‖ := by
  have := ultrametric_norm_add_eq_of_lt (x := z - 1) (y := -(e ^ i - 1)) (by rw [norm_neg]; exact (norm_pow_sub_one_le_of_lt_one₂ he i).trans_lt h)
  rw [← this]; congr 1; ring

theorem norm_sub_one_lt_one_of_partialFraction_eq_zero {n j : ℕ} {A t e z : K} (b : ℕ → ℤ) (hn : n ≠ 0) (he : ‖e - 1‖ < 1)
    (hA : ‖A + 1‖ = 1) (ht : ‖t‖ = 1)
    (hN : ‖z - 1‖ ≤ 1 → ‖(A + 1) * z ^ n - t - (A + 1) * (z - 1) ^ n‖ < 1)
    (hb : ∑ i ∈ range j, b i = 0) (hz : z ≠ 0) (hs : z ^ n ≠ t)
    (h : ((A + 1) * z ^ n - t) / (z * (z ^ n - t)) + ∑ i ∈ range j, (b i : K) / (z - e ^ i) = 0) :
    ‖z - 1‖ < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have hx0 : 0 < ‖z - 1‖ := one_pos.trans_le hx
  have hz1 : z - 1 ≠ 0 := norm_pos_iff.1 hx0
  have hfar := norm_sub_pow_eq_norm_sub_one he (he.trans_le hx)
  have hb' : ∑ i ∈ range j, (b i : K) = 0 := by exact_mod_cast congrArg (Int.cast : ℤ → K) hb
  have h1 : ∑ i ∈ range j, (b i : K) / (z - e ^ i) =
      ∑ i ∈ range j, (b i : K) * (e ^ i - 1) / ((z - e ^ i) * (z - 1)) := by
    have : ∑ i ∈ range j, (b i : K) / (z - 1) = 0 := by rw [← sum_div, hb', zero_div]
    rw [← sub_zero (∑ i ∈ range j, (b i : K) / (z - e ^ i)), ← this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : z - e ^ i ≠ 0 := norm_pos_iff.1 (by rw [hfar]; exact hx0)
    field_simp
    ring
  have h2 : ‖∑ i ∈ range j, (b i : K) / (z - e ^ i)‖ ≤ ‖e - 1‖ / (‖z - 1‖ * ‖z - 1‖) := by
    rw [h1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_div, norm_mul, norm_mul, hfar]
    gcongr
    exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one K _)).trans
      (norm_pow_sub_one_le_of_lt_one₂ he i)
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_div, norm_mul] at h2
  have hs0 : 0 < ‖z ^ n - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hs)
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
  rcases lt_or_ge 1 ‖z‖ with hz2 | hz2
  · have h3 : 1 < ‖z ^ n‖ := by rw [norm_pow]; exact one_lt_pow₀ hz2 hn
    have h4 : ‖z ^ n - t‖ = ‖z ^ n‖ := by
      rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_lt (by rwa [norm_neg, ht])]
    have h5 : ‖(A + 1) * z ^ n - t‖ = ‖z ^ n‖ := by
      rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_lt (by rwa [norm_neg, ht, norm_mul, hA, one_mul]), norm_mul, hA, one_mul]
    have h6 : ‖z - 1‖ = ‖z‖ := by
      rw [sub_eq_add_neg, ultrametric_norm_add_eq_of_lt (by simpa using hz2)]
    rw [h4, h5, h6] at h2
    have h7 : 0 < ‖z‖ * ‖z ^ n‖ := by positivity
    nlinarith
  · have h3 : ‖z - 1‖ ≤ 1 := by
      rw [sub_eq_add_neg]; exact ultrametric_norm_add_le_of_le₇ hz2 (by simp)
    have h4 : ‖z - 1‖ = 1 := le_antisymm h3 hx
    have h5 : ‖(A + 1) * (z - 1) ^ n‖ = 1 := by rw [norm_mul, norm_pow, hA, h4]; simp
    have h6 := ultrametric_norm_add_eq_of_lt ((hN h3).trans_eq h5.symm)
    rw [add_sub_cancel, h5] at h6
    have h7 : ‖z ^ n - t‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      exact ultrametric_norm_add_le_of_le₇ (by rw [norm_pow]; exact pow_le_one₀ hz0.le hz2) (by simp [ht])
    have h8 : ‖z‖ * ‖z ^ n - t‖ ≤ 1 := mul_le_one₀ hz2 hs0.le h7
    rw [h4, h6] at h2
    nlinarith [norm_nonneg (e - 1)]

theorem norm_sub_one_pow_eq_of_partialFraction_eq_zero {n j : ℕ} {A t e z : K} (b : ℕ → ℤ) (he : ‖e - 1‖ < 1) (hx : ‖z - 1‖ < 1)
    (hA : ‖A + 1‖ = 1) (ht : ‖1 - t‖ = 1) (hpos : 0 < ‖e - 1‖ ^ j)
    (hN : ‖(A + 1) * z ^ n - t - (A + 1) * (z - 1) ^ n‖ ≤ ‖e - 1‖ ^ j)
    (hze : ∀ i ∈ range (j + 1), z ≠ e ^ i)
    (hQ : ‖∑ i ∈ range (j + 1), (b i : K) * ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l)‖ = ‖e - 1‖ ^ j)
    (h : ((A + 1) * z ^ n - t) / (z * (z ^ n - t)) + ∑ i ∈ range (j + 1), (b i : K) / (z - e ^ i) = 0) :
    ‖z - 1‖ ^ (n + (j + 1)) = ‖e - 1‖ ^ j := by
  have hs : ‖z ^ n - t‖ = 1 := by
    have := ultrametric_norm_add_eq_of_lt (x := 1 - t) (y := z ^ n - 1) (by rw [ht]; exact (norm_pow_sub_one_le_of_lt_one₂ hx n).trans_lt hx)
    rw [← ht, ← this]; congr 1; ring
  have h1 : ∑ i ∈ range (j + 1), (b i : K) * ∏ l ∈ (range (j + 1)).erase i, (z - e ^ l) =
      (∑ i ∈ range (j + 1), (b i : K) / (z - e ^ i)) * ∏ l ∈ range (j + 1), (z - e ^ l) := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase _ _ hi]
    have : z - e ^ i ≠ 0 := sub_ne_zero.2 (hze i hi)
    field_simp
  rw [h1, eq_neg_of_add_eq_zero_right h, norm_mul, norm_neg, norm_div, norm_mul, hs, norm_eq_one_of_norm_sub_one_lt hx,
    one_mul, div_one] at hQ
  have hR : ∀ r : ℝ, ‖z - 1‖ ≤ r → ‖e - 1‖ ≤ r → ‖∏ l ∈ range (j + 1), (z - e ^ l)‖ ≤ r ^ (j + 1) := by
    intro r h1 h2
    rw [norm_prod]
    refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (g := fun _ => r) fun l _ => ?_).trans (by simp)
    have : z - e ^ l = (z - 1) + -(e ^ l - 1) := by ring
    rw [this]
    exact ultrametric_norm_add_le_of_le₇ h1 (by rw [norm_neg]; exact (norm_pow_sub_one_le_of_lt_one₂ he l).trans h2)
  have hR1 : ‖∏ l ∈ range (j + 1), (z - e ^ l)‖ < 1 :=
    (hR _ (le_max_left _ _) (le_max_right _ _)).trans_lt
      (pow_lt_one₀ (le_max_of_le_left (norm_nonneg _)) (max_lt hx he) (by omega))
  have h2 : ‖e - 1‖ ^ j < ‖(A + 1) * z ^ n - t‖ := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith [norm_nonneg ((A + 1) * z ^ n - t), norm_nonneg (∏ l ∈ range (j + 1), (z - e ^ l))]
  have h3 : ‖(A + 1) * z ^ n - t‖ = ‖z - 1‖ ^ n := by
    have := ultrametric_norm_add_eq_of_lt (x := (A + 1) * z ^ n - t) (y := -((A + 1) * z ^ n - t - (A + 1) * (z - 1) ^ n))
      (by rw [norm_neg]; exact hN.trans_lt h2)
    rw [← this, ← norm_pow, ← one_mul ‖(z - 1) ^ n‖, ← hA, ← norm_mul]
    congr 1; ring
  rw [h3] at hQ
  rcases le_or_gt ‖z - 1‖ ‖e - 1‖ with hc | hc
  · exfalso
    have h4 := hR _ hc le_rfl
    have h5 : ‖z - 1‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hx.le
    have h6 := mul_le_of_le_one_left (norm_nonneg (∏ l ∈ range (j + 1), (z - e ^ l))) h5
    rw [pow_succ] at h4
    nlinarith
  · rw [norm_prod, prod_congr rfl fun l _ => norm_sub_pow_eq_norm_sub_one he hc l] at hQ
    rw [pow_add, ← hQ]
    simp

theorem zerosOnCircleAboutOne_holds : ZerosOnCircleAboutOne := by
  intro p hp k a t e z b hp2 ha he hpe ht hb hb0 hz hs hze h
  have hcast : ∀ m : ℕ, ‖(m : PadicAlgCl p)‖ = ‖(m : ℚ_[p])‖ := fun m => by
    rw [← PadicAlgCl.norm_extends p (m : ℚ_[p])]
    simp
  have hu : ∀ m : ℕ, ¬ p ∣ m → ‖(m : PadicAlgCl p)‖ = 1 := fun m hm => by
    rw [hcast, Padic.norm_natCast_eq_one_iff]
    exact hp.out.coprime_iff_not_dvd.2 hm
  rw [← Padic.norm_p, ← hcast] at hpe
  have h2 := hp.out.two_le
  obtain ⟨j, hj⟩ : ∃ j, j = p - 2 := ⟨_, rfl⟩
  have hj1 : p - 1 = j + 1 := by omega
  have hj2 : p ^ k + p - 1 = p ^ k + (j + 1) := by omega
  rw [hj2]
  rw [← hj] at hpe ht hb ⊢
  rw [hj1] at hb0 hze h
  have hrho : ‖e - 1‖ ^ j < 1 := pow_lt_one₀ (norm_nonneg _) he (by omega)
  have hA0 : ‖(a : PadicAlgCl p)‖ = 1 := hu a fun h => ha (h.mul_right _)
  have hA : ‖(a : PadicAlgCl p) + 1‖ = 1 := by
    simpa using hu (a + 1) fun h => ha (h.mul_left _)
  have ht0 : ‖t‖ = 1 := by
    have := ultrametric_norm_add_eq_of_lt ((ht.trans_lt hrho).trans_eq hA.symm)
    rwa [add_sub_cancel, hA] at this
  have ht1 : ‖1 - t‖ = 1 := by
    have := ultrametric_norm_add_eq_of_lt ((ht.trans_lt hrho).trans_eq hA0.symm)
    rw [norm_sub_rev, ← hA0, ← this]; congr 1; ring
  have hn : p ^ k ≠ 0 := pow_ne_zero _ (by omega)
  have hN : ‖z - 1‖ ≤ 1 → ‖(a + 1) * z ^ p ^ k - t - (a + 1) * (z - 1) ^ p ^ k‖ ≤ ‖e - 1‖ ^ j := by
    intro hw
    have h1 := (frobenius_norm_one_add_pow_prime_pow_sub_le hp.out k hw).trans hpe.le
    rw [add_sub_cancel] at h1
    have h3 : (a + 1) * z ^ p ^ k - t - (a + 1) * (z - 1) ^ p ^ k =
        (a + 1) * (z ^ p ^ k - 1 - (z - 1) ^ p ^ k) + -(t - (a + 1)) := by ring
    rw [h3]
    exact ultrametric_norm_add_le_of_le₇ (by rwa [norm_mul, hA, one_mul]) (by rwa [norm_neg])
  have hF : 1 / z + a * z ^ (p ^ k - 1) / (z ^ p ^ k - t) =
      ((a + 1) * z ^ p ^ k - t) / (z * (z ^ p ^ k - t)) := by
    have h1 : z ^ p ^ k - t ≠ 0 := sub_ne_zero.2 hs
    have h3 : z * z ^ (p ^ k - 1) = z ^ p ^ k := mul_pow_sub_one hn z
    rw [div_add_div _ _ hz h1]
    congr 1
    linear_combination a * h3
  rw [hF] at h
  have hx := norm_sub_one_lt_one_of_partialFraction_eq_zero b hn he hA ht0 (fun hw => (hN hw).trans_lt hrho) hb0 hz hs h
  refine norm_sub_one_pow_eq_of_partialFraction_eq_zero b he hx hA ht1 ((norm_nonneg _).trans_lt hpe) (hN hx.le) hze
    (norm_interpolation_sum_key j b he hx (fun i hi hij => hu i (Nat.not_dvd_of_pos_of_lt hi (by omega))) hpe hb) h

end ProPGrothendieck.AbsoluteGenusZero
