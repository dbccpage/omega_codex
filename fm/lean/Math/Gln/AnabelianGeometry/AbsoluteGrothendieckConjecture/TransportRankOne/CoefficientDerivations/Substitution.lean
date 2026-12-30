import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.Exponential

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section

variable {CC : Type} [Field CC] {h : ℕ}

theorem mvCoeff_mem_of_mem_subfieldCoeffSeries {K : Subfield CC} {f : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) (e : Unit →₀ ℕ) :
    MvPowerSeries.coeff e f ∈ K := by
  have he : e = Finsupp.single () (e ()) := by
    ext u
    simp
  rw [he]
  exact hf (e ())

theorem hasSubst_of_constantCoeff_eq_zero {a : Fin h → PowerSeries CC} (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) :
    MvPowerSeries.HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero ha0

theorem finsuppProd_pow_mem_subfieldCoeffSeries {K : Subfield CC} {a : Fin h → PowerSeries CC} (haK : ∀ i, a i ∈ subfieldCoeffSeries K)
    (d : Fin h →₀ ℕ) : (d.prod fun s e => a s ^ e) ∈ subfieldCoeffSeries K :=
  prod_mem fun s _ => pow_mem (haK s) _

theorem subst_mem_subfieldCoeffSeries {K : Subfield CC} {a : Fin h → PowerSeries CC}
    (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) (haK : ∀ i, a i ∈ subfieldCoeffSeries K)
    {F : MvPowerSeries (Fin h) CC} (hF : ∀ d, MvPowerSeries.coeff d F ∈ K) :
    MvPowerSeries.subst a F ∈ subfieldCoeffSeries K := by
  intro n
  show MvPowerSeries.coeff (Finsupp.single () n) (MvPowerSeries.subst a F) ∈ K
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_eq_zero ha0), finsum_eq_sum _ (MvPowerSeries.coeff_subst_finite (hasSubst_of_constantCoeff_eq_zero ha0) F _)]
  exact sum_mem fun d _ => by
    rw [smul_eq_mul]
    exact mul_mem (hF d) (mvCoeff_mem_of_mem_subfieldCoeffSeries (finsuppProd_pow_mem_subfieldCoeffSeries haK d) _)

theorem subst_ord {a : Fin h → PowerSeries CC} (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    {G : MvPowerSeries (Fin h) CC} (m : ℕ) (hG : ∀ d : Fin h →₀ ℕ, d.degree ≤ m → MvPowerSeries.coeff d G = 0) :
    PowerSeries.coeff m (MvPowerSeries.subst a G) = 0 := by
  have hb : ∀ i, ∃ b, a i = PowerSeries.X * b := fun i => PowerSeries.X_dvd_iff.2 (ha0 i)
  choose b hb using hb
  show MvPowerSeries.coeff (Finsupp.single () m) (MvPowerSeries.subst a G) = 0
  rw [MvPowerSeries.coeff_subst (hasSubst_of_constantCoeff_eq_zero ha0)]
  refine (finsum_congr fun d => ?_).trans finsum_zero
  by_cases hd : d.degree ≤ m
  · rw [hG d hd, zero_smul]
  · have hp : (d.prod fun s e => a s ^ e) = PowerSeries.X ^ d.degree * ∏ s, b s ^ d s := by
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun s _ => by rw [hb s, mul_pow]
    rw [hp]
    change _ • PowerSeries.coeff m _ = 0
    rw [PowerSeries.coeff_X_pow_mul', if_neg hd, smul_zero]

theorem subst_trunc {a : Fin h → PowerSeries CC} (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0)
    (F : MvPowerSeries (Fin h) CC) {m N : ℕ} (hm : m ≤ N) :
    PowerSeries.coeff m (MvPowerSeries.subst a F) =
      PowerSeries.coeff m (MvPowerSeries.subst a ((MvPowerSeries.truncTotal (N + 1) F : MvPolynomial (Fin h) CC) :
        MvPowerSeries (Fin h) CC)) := by
  have hsplit : F = (F - ((MvPowerSeries.truncTotal (N + 1) F : MvPolynomial (Fin h) CC) :
      MvPowerSeries (Fin h) CC)) + ((MvPowerSeries.truncTotal (N + 1) F : MvPolynomial (Fin h) CC) :
      MvPowerSeries (Fin h) CC) := by ring
  conv_lhs => rw [hsplit]
  rw [MvPowerSeries.subst_add (hasSubst_of_constantCoeff_eq_zero ha0), map_add, subst_ord ha0 m, zero_add]
  intro d hd
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite, if_pos (by omega), sub_self]

theorem coeff_mul_eq_of_coeff_eq_below {S S' w : PowerSeries CC} (hw : PowerSeries.constantCoeff w = 0) (m : ℕ)
    (hS : ∀ k < m, PowerSeries.coeff k S = PowerSeries.coeff k S') :
    PowerSeries.coeff m (S * w) = PowerSeries.coeff m (S' * w) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases hx2 : x.2 = 0
  · rw [hx2, PowerSeries.coeff_zero_eq_constantCoeff_apply, hw, mul_zero, mul_zero]
  · rw [hS x.1 (by omega)]

end
end AbsoluteGrothendieck.TransportRankOne.Der
