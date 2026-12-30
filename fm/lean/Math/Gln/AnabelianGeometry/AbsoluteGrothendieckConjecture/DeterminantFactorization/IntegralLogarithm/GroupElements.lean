import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.LinearTerms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RankOneSenTheory.AbelRelation.Shapiro.TorsionPoints
namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem grp_cc {h : ℕ} (z : Fin h → ℤ_[p]) : constantCoeff (grp p z) = 1 := by
  rw [grp, map_prod]
  simp [constantCoeff_padicBinomialPow_eq_one]

theorem grp_add_eq_mul {h : ℕ} (z z' : Fin h → ℤ_[p]) : grp p (z + z') = grp p z * grp p z' := by
  rw [grp, grp, grp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => onePlusXPow_add j (z j) (z' j)

theorem grp_zero_eq_one {h : ℕ} : grp p (0 : Fin h → ℤ_[p]) = 1 := by
  rw [grp]
  exact Finset.prod_eq_one fun j _ => onePlusXPow_zero j

theorem lin_grp {h : ℕ} (z : Fin h → ℤ_[p]) : lin p (grp p z) = z := by
  rw [grp, (constantCoeff_prod_and_lin_prod _ _ fun k _ => constantCoeff_padicBinomialPow_eq_one k (z k)).2]
  simp only [lin_onePlusXPow_eq_single]
  exact Finset.univ_sum_single z

theorem onePlusXPow_one {h : ℕ} (i : Fin h) : onePlusXPadicPow p i 1 = 1 + X i := by
  have := AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅.binomialPower_natCast_eq_pow (p := p) i 1
  simpa using this

theorem grp_single {h : ℕ} (i : Fin h) : grp p (Pi.single i (1 : ℤ_[p])) = 1 + X i := by
  classical
  rw [grp, Finset.prod_eq_single i]
  · rw [Pi.single_eq_same, onePlusXPow_one]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, onePlusXPow_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem exists_eq_single_of_degree_eq_one₄ {h : ℕ} (d : Fin h →₀ ℕ) (hd : Finsupp.degree d = 1) :
    ∃ i, d = Finsupp.single i 1 := by
  have hne : d ≠ 0 := by
    rintro rfl
    simp at hd
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne
  have hle := Finsupp.le_degree i d
  have hi1 : d i = 1 := by
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    omega
  refine ⟨i, ?_⟩
  have hle' : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.2 (by omega)
  have e := add_tsub_cancel_of_le hle'
  have hdeg : Finsupp.degree (d - Finsupp.single i 1) = 0 := by
    have := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single, hd] at this
    omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at hdeg
  exact le_antisymm hdeg hle'

theorem two_le_order_iff_constantCoeff_lin {h : ℕ} (f : padicIntMvPowerSeries p h) :
    2 ≤ f.order ↔ constantCoeff f = 0 ∧ lin p f = 0 := by
  constructor
  · intro hf
    refine ⟨?_, ?_⟩
    · rw [← coeff_zero_eq_constantCoeff_apply]
      apply coeff_of_lt_order
      rw [map_zero]
      exact lt_of_lt_of_le (by norm_num) hf
    · funext i
      apply coeff_of_lt_order
      rw [Finsupp.degree_single]
      exact lt_of_lt_of_le (by norm_num) hf
  · rintro ⟨h0, h1⟩
    have := nat_le_order (f := f) (n := 2) fun d hd => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | hd
      · have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
        subst this
        rwa [coeff_zero_eq_constantCoeff_apply]
      · obtain ⟨i, rfl⟩ := exists_eq_single_of_degree_eq_one₄ d hd
        exact congrFun h1 i
    exact_mod_cast this

theorem one_le_order_of_constantCoeff_eq_zero {h : ℕ} (f : padicIntMvPowerSeries p h) (hf : constantCoeff f = 0) : 1 ≤ f.order := by
  have := nat_le_order (f := f) (n := 1) fun d hd => by
    have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
    subst this
    rwa [coeff_zero_eq_constantCoeff_apply]
  exact_mod_cast this

theorem groupElementLinearTermRules_holds : GroupElementLinearTermRules p := fun h =>
  ⟨grp_zero_eq_one, grp_add_eq_mul, fun z => ⟨grp_cc z, lin_grp z⟩, grp_single, lin_mul_eq_constantCoeff_smul,
    two_le_order_iff_constantCoeff_lin⟩

end
end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
