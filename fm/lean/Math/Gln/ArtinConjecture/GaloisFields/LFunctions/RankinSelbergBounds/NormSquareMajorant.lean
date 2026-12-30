import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
set_option autoImplicit false
open Complex Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.NormSquareSeriesBound
open ArtinGalois.AW ArtinGalois.AW.Places

variable {B : Places}

theorem norm_sh_sq (a : B.P → ℂ) (x : ℝ) (p : B.P) (hp : 0 < nm p) :
    ‖sh a (x : ℂ) p‖ ^ 2 = ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * x)) := by
  unfold sh
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp, mul_pow]
  congr 1
  rw [show (-(x : ℂ)).re = -x by simp, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  congr 1
  push_cast; ring

theorem normSq_shift_le_tsum_majorant (a : B.P → ℂ) (b : ℕ → ℝ) (x : ℝ)
    (hpos : ∀ p : B.P, 0 < nm p) (hfin : ∀ m, {p : B.P | nm p = m}.Finite)
    (hb : ∀ m, ∑ᶠ (p) (_ : nm p = m), ‖a p‖ ^ 2 ≤ b m)
    (hsum : Summable fun m : ℕ => b m * (m : ℝ) ^ (-(2 * x))) :
    nsq (sh a (x : ℂ)) ≤ ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * x)) := by
  have hb0 : ∀ m, 0 ≤ b m := fun m =>
    le_trans (finsum_nonneg fun p => finsum_nonneg fun _ => by positivity) (hb m)
  have hS0 : 0 ≤ ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * x)) :=
    tsum_nonneg fun m => mul_nonneg (hb0 m) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  unfold nsq
  rw [show (fun p => ‖sh a (x : ℂ) p‖ ^ 2) = fun p => ‖a p‖ ^ 2 * (nm p : ℝ) ^ (-(2 * x)) from
    funext fun p => norm_sh_sq a x p (hpos p)]
  refine tsum_le_of_sum_le' hS0 fun s => ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => nm p) (t := s.image fun p => nm p)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  refine le_trans (Finset.sum_le_sum fun m _ => ?_)
    (hsum.sum_le_tsum _ fun m _ => mul_nonneg (hb0 m) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  rw [Finset.sum_congr rfl (g := fun p => ‖a p‖ ^ 2 * (m : ℝ) ^ (-(2 * x)))
    (fun p hp => by simp only [(Finset.mem_filter.1 hp).2]), ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine le_trans ?_ (hb m)
  rw [show (∑ᶠ (p) (_ : nm p = m), ‖a p‖ ^ 2) = ∑ᶠ p ∈ {p : B.P | nm p = m}, ‖a p‖ ^ 2 from rfl,
    finsum_mem_eq_finite_toFinset_sum _ (hfin m)]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun p hp => by simp [(Finset.mem_filter.1 hp).2]) (fun _ _ _ => by positivity)

theorem tsum_anti (b : ℕ → ℝ) (hb0 : ∀ m, 0 ≤ b m) (hz : b 0 = 0) {x y : ℝ} (hyx : y ≤ x)
    (hx : Summable fun m : ℕ => b m * (m : ℝ) ^ (-(2 * x)))
    (hy : Summable fun m : ℕ => b m * (m : ℝ) ^ (-(2 * y))) :
    ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * x)) ≤ ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * y)) := by
  refine hx.tsum_le_tsum (fun m => ?_) hy
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)) (hb0 m)

theorem tsum_le_of_G (b : ℕ → ℝ) (r : ℕ) (G : ℂ → ℂ) (K C y : ℝ) (hy : 0 < y)
    (hsum : Summable fun m : ℕ => b m * (m : ℝ) ^ (-(2 * y)))
    (hG : G ((2 * y : ℝ) : ℂ) = ((2 * y : ℝ) : ℂ) ^ r * exp (∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-((2 * y : ℝ) : ℂ))))
    (hK : ‖G ((2 * y : ℝ) : ℂ)‖ ≤ K * (1 + ‖((2 * y : ℝ) : ℂ)‖) ^ C) :
    ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * y)) ≤ Real.log K + C * Real.log (1 + 2 * y) - r * Real.log (2 * y) := by
  have h2y : (0 : ℝ) < 2 * y := by linarith
  have hcast : (∑' m : ℕ, (b m : ℂ) * (m : ℂ) ^ (-((2 * y : ℝ) : ℂ))) = ((∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_mul (b m), Complex.ofReal_cpow (Nat.cast_nonneg m), Complex.ofReal_neg, Complex.ofReal_natCast]
  set S := ∑' m : ℕ, b m * (m : ℝ) ^ (-(2 * y))
  rw [hG, hcast, norm_mul, norm_pow, Complex.norm_exp, Complex.ofReal_re, Complex.norm_real,
    Real.norm_of_nonneg h2y.le] at hK
  have hp : 0 < (2 * y) ^ r := pow_pos h2y r
  have hK0 : 0 < K * (1 + 2 * y) ^ C := lt_of_lt_of_le (mul_pos hp (Real.exp_pos S)) hK
  have h1y : 0 < (1 + 2 * y) ^ C := Real.rpow_pos_of_pos (by linarith) C
  have hKp : 0 < K := pos_of_mul_pos_left hK0 h1y.le
  have := Real.log_le_log (mul_pos hp (Real.exp_pos S)) hK
  rw [Real.log_mul hp.ne' (Real.exp_pos S).ne', Real.log_exp, Real.log_mul hKp.ne' h1y.ne',
    Real.log_rpow (by linarith), Real.log_pow] at this
  linarith

theorem loglog (A Bc δ : ℝ) (hδ : 0 < δ) : ∃ T₀ : ℝ, 3 ≤ T₀ ∧ ∀ T' ≥ T₀,
    A + Bc * Real.log (Real.log T') ≤ δ * Real.log T' := by
  have h1 : Tendsto (fun u : ℝ => (A + Bc * Real.log u) / u) atTop (𝓝 0) := by
    have ha : Tendsto (fun u : ℝ => A / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hl : Tendsto (fun u : ℝ => Real.log u / u) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have := ha.add (hl.const_mul Bc)
    simp only [mul_zero, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp
  have h2 : ∀ᶠ u : ℝ in atTop, A + Bc * Real.log u ≤ δ * u := by
    filter_upwards [h1.eventually (gt_mem_nhds hδ), eventually_gt_atTop 0] with u hu hu0
    rw [div_lt_iff₀ hu0] at hu
    linarith
  have h3 : ∀ᶠ T' : ℝ in atTop, A + Bc * Real.log (Real.log T') ≤ δ * Real.log T' ∧ 3 ≤ T' :=
    (Real.tendsto_log_atTop.eventually h2).and (eventually_ge_atTop 3)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h3
  refine ⟨max T₀ 3, le_max_right _ _, fun T' hT' => (hT₀ T' (le_of_max_le_left hT')).1⟩

end ArtinGaloisProofs.NormSquareSeriesBound
