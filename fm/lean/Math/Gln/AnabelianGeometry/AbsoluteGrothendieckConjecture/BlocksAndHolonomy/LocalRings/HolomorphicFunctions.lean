import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.LocalRings.Divisibility
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.ExponentialSmallDisc
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.TwistNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory MvPowerSeries
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {h : ℕ}
  {β : Fin 2 → (Fin h → ℤ_[p]) → CC} {r : Fin 2 → ℝ}

theorem res_ex_eq (y : Fin 2 → CC) : res (ex (m := 1) y) = ex (m := 1) ![0, y 1] := by
  ext I
  rw [coeff_res_eq_ite, coeff_expSeries, coeff_expSeries, Fin.prod_univ_two, Fin.prod_univ_two]
  split_ifs with hI
  · simp [hI]
  · simp [hI]

theorem holomorphicLocalRing_ex_split [CharZero CC] (y : Fin 2 → CC) :
    ex (m := 1) y = ex (m := 1) ![y 0, 0] * ex (m := 1) ![0, y 1] := by
  rw [← expSeries_add]; congr 1; funext i; fin_cases i <;> simp

theorem res_ex0 (c : CC) : res (ex (m := 1) ![c, 0]) = 1 := by
  rw [res_ex_eq, ← expSeries_zero₂]; congr 1; funext i; fin_cases i <;> simp

def hasLocalQuotientByX (H : Subring (PS 1 CC)) (f : PS 1 CC) : Prop :=
  ∃ D ∈ H, res D ≠ 0 ∧ ∃ u ∈ H, f * D = X 0 * u

theorem res_mul_ne {f g : PS 1 CC} (hf : res f ≠ 0) (hg : res g ≠ 0) : res (f * g) ≠ 0 := by
  rw [res_powerSeries_mul]; exact mul_ne_zero hf hg

theorem res_one_ne : res (1 : PS 1 CC) ≠ 0 := by rw [res_powerSeries_one]; exact one_ne_zero

theorem hasLocalQuotientByX_add {H : Subring (PS 1 CC)} {f g : PS 1 CC} (hf : hasLocalQuotientByX H f) (hg : hasLocalQuotientByX H g) : hasLocalQuotientByX H (f + g) := by
  obtain ⟨D, hD, hD0, u, hu, e⟩ := hf
  obtain ⟨D', hD', hD0', u', hu', e'⟩ := hg
  exact ⟨D * D', H.mul_mem hD hD', res_mul_ne hD0 hD0', u * D' + u' * D,
    H.add_mem (H.mul_mem hu hD') (H.mul_mem hu' hD), by linear_combination D' * e + D * e'⟩

theorem hasLocalQuotientByX_mul {H : Subring (PS 1 CC)} {f g : PS 1 CC} (hf : hasLocalQuotientByX H f) (hg : g ∈ H) : hasLocalQuotientByX H (f * g) := by
  obtain ⟨D, hD, hD0, u, hu, e⟩ := hf
  exact ⟨D, hD, hD0, u * g, H.mul_mem hu hg, by linear_combination g * e⟩

theorem hasLocalQuotientByX_X_mul {H : Subring (PS 1 CC)} {u : PS 1 CC} (hu : u ∈ H) : hasLocalQuotientByX H (X 0 * u) :=
  ⟨1, H.one_mem, res_one_ne, u, hu, mul_one _⟩

theorem hasLocalQuotientByX_sum {H : Subring (PS 1 CC)} {ι : Type} (T : Finset ι) (f : ι → PS 1 CC)
    (hf : ∀ a ∈ T, hasLocalQuotientByX H (f a)) : hasLocalQuotientByX H (∑ a ∈ T, f a) :=
  Finset.sum_induction f (hasLocalQuotientByX H) (fun _ _ => hasLocalQuotientByX_add) (by simpa using hasLocalQuotientByX_X_mul H.zero_mem) hf

theorem holomorphicLocalRing_ex_mem (hβ0 : ∀ i, β i 0 = 0) (a : Fin h → ℤ_[p]) :
    ex (m := 1) ![β 0 a, 0] ∈ HolomorphicFunctions (m := 1) β r ∧ ex (m := 1) ![0, β 1 a] ∈ HolomorphicFunctions (m := 1) β r := by
  have h1 := HLe_ex (m := 1) (β := β) ![a, 0] (gaussLe_one₂ r)
  have h2 := HLe_ex (m := 1) (β := β) ![0, a] (gaussLe_one₂ r)
  rw [mul_one] at h1 h2
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · convert h1 using 2; funext i; fin_cases i <;> simp [hβ0]
  · convert h2 using 2; funext i; fin_cases i <;> simp [hβ0]

theorem exists_mul_norm_pow_lt_expConvergenceRadius (hL : extendsPadicNorm CC p) {t : ℝ} (ht : 0 ≤ t) (c : CC) :
    ∃ n : ℕ, t * ‖((p ^ n : ℕ) : CC) * c‖ < expConvergenceRadius p := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom : 0 < expConvergenceRadius p := Real.rpow_pos_of_pos (by linarith) _
  have hn : ‖(p : CC)‖ < 1 := by
    rw [hL p, padicNorm.padicNorm_p_of_prime]; push_cast; exact inv_lt_one_of_one_lt₀ hp
  have hB : 0 < t * ‖c‖ + 1 := by positivity
  obtain ⟨n, hn'⟩ := exists_pow_lt_of_lt_one (div_pos hom hB) hn
  refine ⟨n, ?_⟩
  rw [lt_div_iff₀ hB] at hn'
  rw [Nat.cast_pow, norm_mul, norm_pow]
  have : 0 ≤ ‖(p : CC)‖ ^ n := by positivity
  nlinarith

variable [IsUltrametricDist CC] [CharZero CC] {H : Subring (PS 1 CC)}

theorem holomorphicLocalRing_S_ex (hH : ∀ f, f ∈ H ↔ f ∈ HolomorphicFunctions (m := 1) β r) (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i)
    (hβ0 : ∀ i, β i 0 = 0) (a : Fin h → ℤ_[p]) : hasLocalQuotientByX H (ex (m := 1) ![β 0 a, 0] - 1) := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨n, hn⟩ := exists_mul_norm_pow_lt_expConvergenceRadius hL (hr' 0) (β 0 a)
  have hE : ex (m := 1) ![β 0 a, 0] ∈ H := (hH _).2 (holomorphicLocalRing_ex_mem hβ0 a).1
  have hom : 0 < expConvergenceRadius p := (mul_nonneg (hr' 0) (norm_nonneg _)).trans_lt hn
  have hv : (p ^ n) • (![β 0 a, 0] : Fin 2 → CC) = ![((p ^ n : ℕ) : CC) * β 0 a, 0] := by
    funext i; fin_cases i <;> simp
  have hle : HasGaussNormLe (m := 1) r (ex (m := 1) ![((p ^ n : ℕ) : CC) * β 0 a, 0]) 1 :=
    gaussLe_expSeries_one (m := 1) hL hr' fun i => by
      fin_cases i
      · simpa using hn
      · simpa using hom
  obtain ⟨q, hq, hq'⟩ := exists_eq_X_mul_add_res_le (hr 0) hle
  rw [res_ex0, ← hv, expSeries_nsmul] at hq
  refine ⟨∑ i ∈ Finset.range (p ^ n), ex (m := 1) ![β 0 a, 0] ^ i, H.sum_mem fun i _ => H.pow_mem hE i, ?_, q,
    (hH _).2 ⟨_, HLe_of_Le (m := 1) hβ0 hq'⟩, ?_⟩
  · rw [← restrictionHom_apply, map_sum]
    simp only [map_pow, restrictionHom_apply, res_ex0, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    intro h0
    have h1 := congrArg (constantCoeff : PS 1 CC →+* CC) h0
    rw [map_natCast, map_zero] at h1
    exact pow_ne_zero n (Fact.out : p.Prime).ne_zero (Nat.cast_eq_zero.1 h1)
  · rw [mul_comm, geom_sum_mul, hq]; ring

theorem holomorphicLocalRing_res_hol (hH : ∀ f, f ∈ H ↔ f ∈ HolomorphicFunctions (m := 1) β r) (hL : extendsPadicNorm CC p) (hr : ∀ i, 0 < r i)
    (hβ0 : ∀ i, β i 0 = 0) {f : PS 1 CC} (hf : f ∈ H) : res f ∈ H ∧ hasLocalQuotientByX H (f - res f) := by
  have hr' : ∀ i, 0 ≤ r i := fun i => (hr i).le
  obtain ⟨K, T, g, rfl, hg⟩ := (hH _).1 hf
  have hres : ∀ a ∈ T, res (g a) ∈ H := fun a ha =>
    (hH _).2 ⟨_, HLe_of_Le (m := 1) hβ0 (le_res_of_le (Le_nonneg (m := 1) hr' (hg a ha)) (hg a ha))⟩
  rw [← restrictionHom_apply, map_sum, ← Finset.sum_sub_distrib]
  refine ⟨H.sum_mem fun a ha => ?_, hasLocalQuotientByX_sum _ _ fun a ha => ?_⟩
  · rw [restrictionHom_apply, res_powerSeries_mul, res_ex_eq]
    exact H.mul_mem ((hH _).2 (holomorphicLocalRing_ex_mem hβ0 (a 1)).2) (hres a ha)
  · obtain ⟨q, hq, hq'⟩ := exists_eq_X_mul_add_res_le (hr 0) (hg a ha)
    have hqH : q ∈ H := (hH _).2 ⟨_, HLe_of_Le (m := 1) hβ0 hq'⟩
    have h0 := (hH _).2 (holomorphicLocalRing_ex_mem (r := r) hβ0 (a 0)).1
    have h1 := (hH _).2 (holomorphicLocalRing_ex_mem (r := r) hβ0 (a 1)).2
    have := hasLocalQuotientByX_add (hasLocalQuotientByX_X_mul (H.mul_mem (H.mul_mem h0 h1) hqH))
      (hasLocalQuotientByX_mul (holomorphicLocalRing_S_ex hH hL hr hβ0 (a 0)) (H.mul_mem h1 (hres a ha)))
    rw [restrictionHom_apply, res_powerSeries_mul, res_ex_eq, holomorphicLocalRing_ex_split]
    convert this using 1
    linear_combination (ex (m := 1) ![β 0 (a 0), 0] * ex (m := 1) ![0, β 1 (a 1)]) * hq

theorem euler_mem_holomorphic (hH : ∀ f, f ∈ H ↔ f ∈ HolomorphicFunctions (m := 1) β r) (hr : ∀ i, 0 ≤ r i) (hβ0 : ∀ i, β i 0 = 0)
    (w : Fin 2 → ℤ) {f : PS 1 CC} (hf : f ∈ H) : WeightedEulerOperator (m := 1) w f ∈ H := by
  obtain ⟨K, T, g, rfl, hg⟩ := (hH _).1 hf
  rw [seriesEuler_sum]
  refine H.sum_mem fun a ha => ?_
  have hE : ex (m := 1) (fun i => β i (a i)) ∈ H := by
    have := HLe_ex (m := 1) (β := β) a (gaussLe_one₂ r)
    rw [mul_one] at this; exact (hH _).2 ⟨_, this⟩
  rw [seriesEuler_mul, seriesEuler_exp_eq_mul]
  refine H.add_mem (H.mul_mem (H.mul_mem ?_ ?_) ((hH _).2 ⟨_, HLe_of_Le (m := 1) hβ0 (hg a ha)⟩))
    (H.mul_mem hE ((hH _).2 ⟨_, HLe_of_Le (m := 1) hβ0 (le_seriesEuler_of_le (m := 1) w hr (hg a ha))⟩))
  all_goals first
    | exact hE
    | exact H.sum_mem fun i _ => H.mul_mem ((hH _).2 ⟨_, HLe_C (m := 1) hβ0 _⟩) ((hH _).2 ⟨_, HLe_X (m := 1) hβ0 hr i⟩)

theorem tw_hol (hH : ∀ f, f ∈ H ↔ f ∈ HolomorphicFunctions (m := 1) β r) (γ : CC →+* CC) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (u : Fin 2 → CC) (hu : ∀ i, ‖u i‖ = 1) (q : (Fin h → ℤ_[p]) → Fin h → ℤ_[p])
    (hq : ∀ i a, β i (q a) = u i * γ (β i a)) {f : PS 1 CC} (hf : f ∈ H) : tw (m := 1) γ u f ∈ H := by
  obtain ⟨K, T, g, rfl, hg⟩ := (hH _).1 hf
  rw [← seriesTwistRingHom_apply, map_sum]
  refine H.sum_mem fun a ha => ?_
  rw [seriesTwistRingHom_apply, seriesTwist_mul, seriesTwist_expSeries]
  simp only [← hq]
  exact (hH _).2 ⟨_, HLe_ex (m := 1) (β := β) (fun i => q (a i)) (gaussLe_seriesTwist (m := 1) γ hγ u hu (hg a ha))⟩

end
end AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
