import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateRankTwoLattice.FreeRankOneModule.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MultiplicativeLeafAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.KummerModule.Cocycle

noncomputable section

namespace AbsoluteGrothendieck.PolydiscTaylorSeries.Gd

open AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries

variable {p : ℕ} [Fact p.Prime] {h : ℕ}

theorem log_tay_single (z : Fin h → ℂ_[p]) (f : padicIntMvPowerSeries p h) (J0 : Fin h →₀ ℕ)
    (hf : ∀ J, J ≠ J0 → coeff J f = 0) (I : Fin h →₀ ℕ) :
    padicSeriesTaylorCoeff p z f I = (rankOneBaseCp p).ι (coeff J0 f) *
      ∏ i, (((J0 i).choose (I i) : ℕ) : ℂ_[p]) * z i ^ (J0 i - I i) := by
  unfold padicSeriesTaylorCoeff
  rw [tsum_eq_single J0 fun J hJ => by rw [hf J hJ, map_zero, zero_mul]]

theorem log_T_C (z : Fin h → ℂ_[p]) (a : ℤ_[p]) :
    taylorShift p z (C a) = C ((rankOneBaseCp p).ι a) := by
  classical
  ext I
  show padicSeriesTaylorCoeff p z (C a) I = _
  rw [log_tay_single z (C a) 0 (fun J hJ => by rw [coeff_C, if_neg hJ]), coeff_C,
    if_pos rfl, coeff_C]
  by_cases hI : I = 0
  · subst hI
    simp
  · rw [if_neg hI]
    obtain ⟨i, hi⟩ : ∃ i, I i ≠ 0 := by
      by_contra hne
      push Not at hne
      exact hI (Finsupp.ext hne)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]), mul_zero]

theorem log_T_X (z : Fin h → ℂ_[p]) (m : Fin h) :
    taylorShift p z (X m) = C (z m) + X m := by
  classical
  ext I
  show padicSeriesTaylorCoeff p z (X m) I = _
  rw [log_tay_single z (X m) (Finsupp.single m 1)
    (fun J hJ => by rw [coeff_X, if_neg hJ]), coeff_X, if_pos rfl, map_one, one_mul, map_add,
    coeff_C, coeff_X]
  by_cases h0 : I = 0
  · subst h0
    rw [if_pos rfl, if_neg (by
      intro hc
      have := congrArg (fun f => f m) hc
      simp at this), add_zero]
    rw [Finset.prod_eq_single m (fun i _ hi => by simp [Finsupp.single_apply, Ne.symm hi])
      (fun hm => absurd (Finset.mem_univ m) hm)]
    simp
  by_cases h1 : I = Finsupp.single m 1
  · subst h1
    rw [if_neg (by
      intro hc
      have := congrArg (fun f => f m) hc
      simp at this), if_pos rfl, zero_add]
    refine Finset.prod_eq_one fun i _ => ?_
    simp
  rw [if_neg h0, if_neg h1, add_zero]
  obtain ⟨i, hi⟩ : ∃ i, (Finsupp.single m 1 : Fin h →₀ ℕ) i < I i := by
    by_contra hne
    push Not at hne
    apply h1
    ext i
    have hle := hne i
    by_cases him : i = m
    · subst him
      have hm1 : I i ≤ 1 := by simpa using hle
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm1 with h' | h'
      · exfalso
        apply h0
        ext k
        by_cases hk : k = i
        · subst hk; simpa using h'
        · have := hne k
          simp [Finsupp.single_apply, Ne.symm hk] at this
          simpa using this
      · simp [h']
    · have := hne i
      simp [Finsupp.single_apply, Ne.symm him] at this
      simp [Finsupp.single_apply, Ne.symm him, this]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt hi]; simp)

theorem log_T_deriv (z : Fin h → ℂ_[p]) (m : Fin h) (f : padicIntMvPowerSeries p h) :
    pderiv (R := ℂ_[p]) m (taylorShift p z f) = taylorShift p z (pderiv (R := ℤ_[p]) m f) := by
  classical
  ext I
  rw [coeff_pderiv]
  show padicSeriesTaylorCoeff p z f (I + Finsupp.single m 1) * ((I m : ℂ_[p]) + 1) =
    padicSeriesTaylorCoeff p z (pderiv (R := ℤ_[p]) m f) I
  unfold padicSeriesTaylorCoeff
  rw [← tsum_mul_right]
  have hinj : Function.Injective fun J : Fin h →₀ ℕ => J + Finsupp.single m 1 :=
    add_left_injective _
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun J => ?_
    simp only [coeff_pderiv, map_mul, map_add, map_natCast, map_one]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have he : ∏ x ∈ Finset.univ.erase m, ((((J + Finsupp.single m 1 : Fin h →₀ ℕ) x).choose
        ((I + Finsupp.single m 1 : Fin h →₀ ℕ) x) : ℕ) : ℂ_[p]) *
          z x ^ ((J + Finsupp.single m 1 : Fin h →₀ ℕ) x - (I + Finsupp.single m 1 : Fin h →₀ ℕ) x) =
        ∏ x ∈ Finset.univ.erase m, (((J x).choose (I x) : ℕ) : ℂ_[p]) * z x ^ (J x - I x) := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxm : x ≠ m := Finset.ne_of_mem_erase hx
      simp [Finsupp.single_apply, Ne.symm hxm]
    rw [he]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    have hc := Nat.add_one_mul_choose_eq (J m) (I m)
    have hc' : (((J m + 1).choose (I m + 1) : ℕ) : ℂ_[p]) * ((I m : ℂ_[p]) + 1) =
        ((J m : ℂ_[p]) + 1) * (((J m).choose (I m) : ℕ) : ℂ_[p]) := by
      exact_mod_cast hc.symm
    rw [show J m + 1 - (I m + 1) = J m - I m by omega]
    linear_combination ((rankOneBaseCp p).ι (coeff (J + Finsupp.single m 1) f) * z m ^ (J m - I m) *
      ∏ x ∈ Finset.univ.erase m, (((J x).choose (I x) : ℕ) : ℂ_[p]) * z x ^ (J x - I x)) * hc'
  · intro J hJ
    by_contra hr
    apply hJ
    have hJm : J m = 0 := by
      by_contra h0
      apply hr
      refine ⟨J - Finsupp.single m 1, ?_⟩
      ext k
      by_cases hk : k = m
      · subst hk; simp; omega
      · simp [Finsupp.single_apply, Ne.symm hk]
    simp only
    rw [Finset.prod_eq_zero (Finset.mem_univ m) (by
      rw [hJm, Finsupp.add_apply, Finsupp.single_eq_same, Nat.choose_eq_zero_of_lt (by omega)]
      simp), mul_zero, zero_mul]

end AbsoluteGrothendieck.PolydiscTaylorSeries.Gd
