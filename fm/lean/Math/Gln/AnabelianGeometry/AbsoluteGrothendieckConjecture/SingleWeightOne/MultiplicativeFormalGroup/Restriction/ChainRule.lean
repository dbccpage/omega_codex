import Mathlib

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open MvPowerSeries Finsupp

noncomputable section

variable {R : Type*} [CommRing R] {σ τ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq τ]

theorem coeff_prod_eq_zero (a : σ → MvPowerSeries τ R) (ha : ∀ s, constantCoeff (a s) = 0)
    (d : σ →₀ ℕ) (e : τ →₀ ℕ) (he : e.degree < d.degree) :
    coeff e (d.prod fun s k => a s ^ k) = 0 := by
  apply coeff_of_lt_order
  have h1 : ∀ s, ((d s : ℕ) : ℕ∞) ≤ (a s ^ d s).order := fun s =>
    le_order_pow_of_constantCoeff_eq_zero _ (ha s)
  calc (e.degree : ℕ∞) < (d.degree : ℕ∞) := by exact_mod_cast he
    _ = ∑ s ∈ d.support, ((d s : ℕ) : ℕ∞) := by
        rw [Finsupp.degree_apply, Nat.cast_sum]
    _ ≤ ∑ s ∈ d.support, (a s ^ d s).order := Finset.sum_le_sum fun s _ => h1 s
    _ ≤ (∏ s ∈ d.support, a s ^ d s).order := le_order_prod _ _
    _ = (d.prod fun s k => a s ^ k).order := rfl

theorem coeff_subst_congr_of_degree_le {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha0 : ∀ s, constantCoeff (a s) = 0) {f g : MvPowerSeries σ R} {m : ℕ}
    (hfg : ∀ d : σ →₀ ℕ, d.degree ≤ m → coeff d f = coeff d g)
    (e : τ →₀ ℕ) (he : e.degree ≤ m) : coeff e (subst a f) = coeff e (subst a g) := by
  rw [coeff_subst ha, coeff_subst ha]
  congr 1
  funext d
  by_cases hd : d.degree ≤ m
  · rw [hfg d hd]
  · rw [coeff_prod_eq_zero a ha0 d e (by omega), smul_zero, smul_zero]

theorem subst_zero_of_hasSubst {a : σ → MvPowerSeries τ R} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries σ R) = 0 := by
  rw [← coe_substAlgHom ha, map_zero]

theorem chain_coe {a : σ → MvPowerSeries τ R} (ha : HasSubst a) (i : τ)
    (P : MvPolynomial σ R) :
    pderiv (R := R) i (subst a (P : MvPowerSeries σ R)) =
      ∑ j, subst a (pderiv (R := R) j (P : MvPowerSeries σ R)) * pderiv (R := R) i (a j) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C, subst_C, pderiv_C]
    simp only [pderiv_C, subst_zero_of_hasSubst ha, zero_mul, Finset.sum_const_zero]
  | add P Q hP hQ =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, hP, hQ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, subst_add ha, add_mul]
  | mul_X P j hP =>
    rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul ha, subst_X ha, Derivation.leibniz, hP,
      smul_eq_mul, smul_eq_mul]
    have hk : ∀ k, pderiv (R := R) k ((P : MvPowerSeries σ R) * X j) =
        (P : MvPowerSeries σ R) * pderiv (R := R) k (X j) + X j * pderiv (R := R) k (P : MvPowerSeries σ R) := by
      intro k
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 : ∑ k, subst a ((P : MvPowerSeries σ R) * pderiv (R := R) k (X j)) * pderiv (R := R) i (a k) =
        subst a (P : MvPowerSeries σ R) * pderiv (R := R) i (a j) := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [pderiv_X_self, mul_one]
      · intro k _ hkj
        rw [pderiv_X_of_ne (Ne.symm hkj), mul_zero, subst_zero_of_hasSubst ha, zero_mul]
    have h2 : ∑ k, subst a (X j * pderiv (R := R) k (P : MvPowerSeries σ R)) * pderiv (R := R) i (a k) =
        a j * ∑ k, subst a (pderiv (R := R) k (P : MvPowerSeries σ R)) * pderiv (R := R) i (a k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [subst_mul ha, subst_X ha]
      ring
    simp_rw [hk, subst_add ha, add_mul, Finset.sum_add_distrib, h1, h2]

theorem restriction_chain {a : σ → MvPowerSeries τ R} (ha : HasSubst a)
    (ha0 : ∀ s, constantCoeff (a s) = 0) (i : τ) (f : MvPowerSeries σ R) :
    pderiv (R := R) i (subst a f) = ∑ j, subst a (pderiv (R := R) j f) * pderiv (R := R) i (a j) := by
  ext e
  set m := e.degree + 1 with hm
  set G : MvPolynomial σ R := truncTotal (m + 1) f with hG
  have hfG : ∀ d : σ →₀ ℕ, d.degree ≤ m → coeff d f = coeff d (G : MvPowerSeries σ R) := by
    intro d hd
    rw [MvPolynomial.coeff_coe, hG, coeff_truncTotal _ (by omega)]
  have hder : ∀ j, ∀ d : σ →₀ ℕ, d.degree ≤ e.degree →
      coeff d (pderiv (R := R) j f) = coeff d (pderiv (R := R) j (G : MvPowerSeries σ R)) := by
    intro j d hd
    rw [coeff_pderiv, coeff_pderiv, hfG]
    rw [map_add, Finsupp.degree_single]
    omega
  have hL : coeff e (pderiv (R := R) i (subst a f)) =
      coeff e (pderiv (R := R) i (subst a (G : MvPowerSeries σ R))) := by
    rw [coeff_pderiv, coeff_pderiv, coeff_subst_congr_of_degree_le ha ha0 hfG]
    rw [map_add, Finsupp.degree_single]
  rw [hL, chain_coe ha, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : x.1.degree ≤ e.degree := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [← hx, map_add]
    omega
  rw [coeff_subst_congr_of_degree_le ha ha0 (hder j) x.1 hx1]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
