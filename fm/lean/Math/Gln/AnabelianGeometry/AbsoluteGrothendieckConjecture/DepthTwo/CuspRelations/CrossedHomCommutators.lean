import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.HomCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SenOperatorDepthTwo MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}
variable (hg : IsFreeProPBasis p V d g)
include hg

theorem theta_mul_theta_inv (v : V) : binomialAbelianization hg v * binomialAbelianization hg v⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem theta_commutator (a b : V) : binomialAbelianization hg (a * b * a⁻¹ * b⁻¹) = 1 := by
  have ha := theta_mul_theta_inv hg a
  have hb := theta_mul_theta_inv hg b
  simp only [map_mul]
  linear_combination (binomialAbelianization hg b * binomialAbelianization hg b⁻¹) * ha + hb

theorem foxDerivative_inv (v : V) (i : Fin d) :
    padicFoxDerivative hg v⁻¹ i = -(binomialAbelianization hg v⁻¹ * padicFoxDerivative hg v i) := by
  have h := padicFoxDerivative_crossed hg v⁻¹ v i
  rw [inv_mul_cancel, padicFoxDerivative_one] at h
  simp only [Pi.zero_apply] at h
  linear_combination -h

theorem foxDerivative_commutator₃ (a b : V) (i : Fin d) :
    padicFoxDerivative hg (a * b * a⁻¹ * b⁻¹) i =
      (1 - binomialAbelianization hg b) * padicFoxDerivative hg a i + (binomialAbelianization hg a - 1) * padicFoxDerivative hg b i := by
  have ha := theta_mul_theta_inv hg a
  have hb := theta_mul_theta_inv hg b
  rw [padicFoxDerivative_crossed, padicFoxDerivative_crossed, padicFoxDerivative_crossed, foxDerivative_inv, foxDerivative_inv]
  simp only [map_mul]
  linear_combination (-(binomialAbelianization hg b) * padicFoxDerivative hg a i -
    padicFoxDerivative hg b i * binomialAbelianization hg b * binomialAbelianization hg b⁻¹) * ha - padicFoxDerivative hg b i * hb

theorem D_list (L : List V) (hL : ∀ c ∈ L, binomialAbelianization hg c = 1) (i : Fin d) :
    padicFoxDerivative hg L.prod i = (L.map fun c => padicFoxDerivative hg c i).sum := by
  induction L with
  | nil => simp [padicFoxDerivative_one]
  | cons c L ih =>
    rw [List.prod_cons, padicFoxDerivative_crossed, hL c (by simp), one_mul,
      ih fun c' h => hL c' (by simp [h]), List.map_cons, List.sum_cons]

theorem θ_list (L : List V) (hL : ∀ c ∈ L, binomialAbelianization hg c = 1) : binomialAbelianization hg L.prod = 1 := by
  rw [map_list_prod]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  exact hL c hc

theorem foxDerivative_pow_of_theta_eq_one (x : V) (hx : binomialAbelianization hg x = 1) (n : ℕ) (i : Fin d) :
    padicFoxDerivative hg (x ^ n) i = (n : padicIntMvPowerSeries p d) * padicFoxDerivative hg x i := by
  induction n with
  | zero => simp [padicFoxDerivative_one]
  | succ n ih =>
    rw [pow_succ, padicFoxDerivative_crossed, ih, map_pow, hx, one_pow, one_mul]
    push_cast
    ring

theorem foxDerivative_padic_pow_eq_smul (e : Multiplicative ℤ_[p] →* V) (he : Continuous e)
    (hx : binomialAbelianization hg (e (Multiplicative.ofAdd 1)) = 1) (t : ℤ_[p]) (i : Fin d) :
    padicFoxDerivative hg (e (Multiplicative.ofAdd t)) i = t • padicFoxDerivative hg (e (Multiplicative.ofAdd 1)) i := by
  set x := e (Multiplicative.ofAdd 1) with hxdef
  have hnat : ∀ n : ℕ, padicFoxDerivative hg (e (Multiplicative.ofAdd (n : ℤ_[p]))) i =
      (n : ℤ_[p]) • padicFoxDerivative hg x i := by
    intro n
    have hpow : Multiplicative.ofAdd (n : ℤ_[p]) = (Multiplicative.ofAdd (1 : ℤ_[p])) ^ n := by
      rw [← ofAdd_nsmul, nsmul_one]
    rw [hpow, map_pow, foxDerivative_pow_of_theta_eq_one hg x hx, Nat.cast_smul_eq_nsmul ℤ_[p], nsmul_eq_mul]
  refine eq_of_forall_sub_mem_maximalIdeal_pow p fun k => ?_
  have hlc : IsLocallyConstant fun s : ℤ_[p] =>
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg (e (Multiplicative.ofAdd s)) i) :=
    (padicFoxDerivative_lc hg k i).comp_continuous (he.comp continuous_ofAdd)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hlc.isOpen_fiber
    (Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg (e (Multiplicative.ofAdd t)) i))) t rfl
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt p hε
  have hspec := PadicInt.appr_spec (N + k) t
  set n := t.appr (N + k) with hn
  have hdvd : (p : ℤ_[p]) ^ k ∣ t - n :=
    (pow_dvd_pow _ (Nat.le_add_left k N)).trans (Ideal.mem_span_singleton.1 hspec)
  have hnN : ‖t - n‖ ≤ (p : ℝ) ^ (-(N : ℤ)) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    exact (pow_dvd_pow _ (Nat.le_add_right N k)).trans (Ideal.mem_span_singleton.1 hspec)
  have hmem : (n : ℤ_[p]) ∈ Metric.ball t ε := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt hnN hN
  have h1' : Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg (e (Multiplicative.ofAdd (n : ℤ_[p]))) i) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (padicFoxDerivative hg (e (Multiplicative.ofAdd t)) i) := hball hmem
  have h1 := Ideal.Quotient.eq.1 h1'
  have h2 : ((n : ℤ_[p]) - t) • padicFoxDerivative hg x i ∈ padicSeriesMaximalIdeal p d ^ k := by
    rw [mem_maximalIdeal_pow_iff_dvd_coeff₂]
    intro M
    rw [coeff_smul]
    have h3 : (p : ℤ_[p]) ^ k ∣ (n : ℤ_[p]) - t := by
      rw [← neg_sub]
      exact (dvd_neg).2 hdvd
    exact ((pow_dvd_pow _ (Nat.sub_le k _)).trans h3).mul_right _
  have key : padicFoxDerivative hg (e (Multiplicative.ofAdd t)) i - t • padicFoxDerivative hg x i =
      ((n : ℤ_[p]) - t) • padicFoxDerivative hg x i -
        (padicFoxDerivative hg (e (Multiplicative.ofAdd (n : ℤ_[p]))) i -
          padicFoxDerivative hg (e (Multiplicative.ofAdd t)) i) := by
    rw [hnat, sub_smul]
    abel
  rw [key]
  exact Ideal.sub_mem _ h2 h1

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
