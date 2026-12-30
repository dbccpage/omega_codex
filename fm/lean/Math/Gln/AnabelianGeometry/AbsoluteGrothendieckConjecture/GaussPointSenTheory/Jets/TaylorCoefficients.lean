import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Jets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TaylorSeries.TorsionSubstitution

namespace AbsoluteGrothendieck.GaussPointSenTheory.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultivariableSenOperator.J AbsoluteGrothendieck.PolydiscTaylorSeries.Gd AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {g : ℕ} {r : ℝ} {z : Fin g → ℂ_[p]}

theorem a_pderiv_mem (hr0 : 0 < r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (i : Fin g) : pderiv (R := ℂ_[p]) i f ∈ tateAlgebraEqualRadius ℂ_[p] g r := by
  refine mem_of_tend ?_
  have hinj : Function.Injective (fun t : Fin g →₀ ℕ => t + Finsupp.single i 1) :=
    add_left_injective _
  have ht := ((tendsto_norm_coeff_mul_pow_of_mem_tateAlgebra hf).comp hinj.tendsto_cofinite).div_const r
  rw [zero_div] at ht
  refine squeeze_zero (fun t => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (fun t => ?_) ht
  rw [coeff_pderiv, Function.comp_apply, multiIndexTotalDegree_add, multiIndexTotalDegree_single, norm_mul, pow_succ,
    le_div_iff₀ hr0]
  have h1 : ‖((t i : ℂ_[p]) + 1)‖ ≤ 1 := by
    have := IsUltrametricDist.norm_natCast_le_one ℂ_[p] (t i + 1)
    simpa using this
  calc ‖coeff (t + Finsupp.single i 1) f‖ * ‖((t i : ℂ_[p]) + 1)‖ * r ^ multiIndexTotalDegree t * r
      ≤ ‖coeff (t + Finsupp.single i 1) f‖ * 1 * r ^ multiIndexTotalDegree t * r := by
        gcongr
    _ = ‖coeff (t + Finsupp.single i 1) f‖ * (r ^ multiIndexTotalDegree t * r) := by ring

theorem taylorCoeffAt_pderiv (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖z i‖ ≤ r)
    {f : MvPowerSeries (Fin g) ℂ_[p]} (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (i : Fin g)
    (K : Fin g →₀ ℕ) :
    taylorCoeffAt z (pderiv (R := ℂ_[p]) i f) K =
      ((K i + 1 : ℕ) : ℂ_[p]) * taylorCoeffAt z f (K + Finsupp.single i 1) := by
  classical
  have hinj : Function.Injective (fun t : Fin g →₀ ℕ => t + Finsupp.single i 1) :=
    add_left_injective _
  set F : (Fin g →₀ ℕ) → ℂ_[p] := fun J => coeff J f *
    ∏ j, (((J j).choose ((K + Finsupp.single i 1 : Fin g →₀ ℕ) j) : ℕ) : ℂ_[p]) *
      z j ^ (J j - (K + Finsupp.single i 1 : Fin g →₀ ℕ) j) with hF
  have hsupp : Function.support F ⊆ Set.range (fun t : Fin g →₀ ℕ => t + Finsupp.single i 1) := by
    intro J hJ
    by_cases hJi : J i = 0
    · exfalso
      apply hJ
      simp only [hF]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      rw [hJi, Finsupp.add_apply, Finsupp.single_eq_same, Nat.choose_eq_zero_of_lt (by omega),
        Nat.cast_zero, zero_mul]
    · refine ⟨J - Finsupp.single i 1, ?_⟩
      show J - Finsupp.single i 1 + Finsupp.single i 1 = J
      refine tsub_add_cancel_of_le ?_
      intro j
      by_cases hj : j = i
      · subst hj; rw [Finsupp.single_eq_same]; omega
      · rw [Finsupp.single_eq_of_ne hj]; exact Nat.zero_le _
  have hR : taylorCoeffAt z f (K + Finsupp.single i 1) = ∑' J, F J := rfl
  rw [hR, ← hinj.tsum_eq hsupp, ← tsum_mul_left]
  unfold taylorCoeffAt
  congr 1
  funext J
  simp only [hF]
  rw [coeff_pderiv]
  have hprod : ((K i + 1 : ℕ) : ℂ_[p]) * ∏ j, ((((J + Finsupp.single i 1 : Fin g →₀ ℕ) j).choose
        ((K + Finsupp.single i 1 : Fin g →₀ ℕ) j) : ℕ) : ℂ_[p]) *
        z j ^ ((J + Finsupp.single i 1 : Fin g →₀ ℕ) j - (K + Finsupp.single i 1 : Fin g →₀ ℕ) j) =
      ((J i + 1 : ℕ) : ℂ_[p]) * ∏ j, (((J j).choose (K j) : ℕ) : ℂ_[p]) * z j ^ (J j - K j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ (fun j => (((J j).choose (K j) : ℕ) : ℂ_[p]) * z j ^ (J j - K j))
        (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ.erase i, ((((J + Finsupp.single i 1 : Fin g →₀ ℕ) j).choose
          ((K + Finsupp.single i 1 : Fin g →₀ ℕ) j) : ℕ) : ℂ_[p]) *
          z j ^ ((J + Finsupp.single i 1 : Fin g →₀ ℕ) j - (K + Finsupp.single i 1 : Fin g →₀ ℕ) j) =
        ∏ j ∈ Finset.univ.erase i, (((J j).choose (K j) : ℕ) : ℂ_[p]) * z j ^ (J j - K j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hji, add_zero]
    rw [hrest]
    simp only [Finsupp.add_apply, Finsupp.single_eq_same]
    have hc : ((K i + 1 : ℕ) : ℂ_[p]) * (((J i + 1).choose (K i + 1) : ℕ) : ℂ_[p]) =
        ((J i + 1 : ℕ) : ℂ_[p]) * (((J i).choose (K i) : ℕ) : ℂ_[p]) := by
      have := Nat.add_one_mul_choose_eq (J i) (K i)
      rw [← Nat.cast_mul, ← Nat.cast_mul, this, mul_comm]
    have he : J i + 1 - (K i + 1) = J i - K i := by omega
    rw [he]
    calc ((K i + 1 : ℕ) : ℂ_[p]) * ((((J i + 1).choose (K i + 1) : ℕ) : ℂ_[p]) * z i ^ (J i - K i) *
          ∏ j ∈ Finset.univ.erase i, (((J j).choose (K j) : ℕ) : ℂ_[p]) * z j ^ (J j - K j))
        = (((K i + 1 : ℕ) : ℂ_[p]) * (((J i + 1).choose (K i + 1) : ℕ) : ℂ_[p])) * z i ^ (J i - K i) *
          ∏ j ∈ Finset.univ.erase i, (((J j).choose (K j) : ℕ) : ℂ_[p]) * z j ^ (J j - K j) := by ring
      _ = _ := by rw [hc]; ring
  push_cast at hprod ⊢
  linear_combination (-(coeff (J + Finsupp.single i 1) f)) * hprod

theorem shiftedMonomial_mem_tateAlgebra (r : ℝ) (z : Fin g → ℂ_[p]) (K : Fin g →₀ ℕ) :
    (shiftedMonomial z K : MvPowerSeries (Fin g) ℂ_[p]) ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  prod_mem fun i _ => pow_mem (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r (z i))) _

def taylorSeriesAt (z : Fin g → ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) : MvPowerSeries (Fin g) ℂ_[p] :=
  fun I => taylorCoeffAt z f I

theorem taylorSeriesAt_coeff (z : Fin g → ℂ_[p]) (f : MvPowerSeries (Fin g) ℂ_[p]) (I : Fin g →₀ ℕ) :
    coeff I (taylorSeriesAt z f) = taylorCoeffAt z f I := rfl

theorem taylorSeriesAt_mul (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f h : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (hh : h ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    taylorSeriesAt z (f * h) = taylorSeriesAt z f * taylorSeriesAt z h := by
  ext K
  rw [taylorSeriesAt_coeff, taylorCoeffAt_mul_eq_cauchyProductCoeff hr0 hz hf hh, coeff_mul]
  rfl

theorem taylorSeriesAt_X_sub_C (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) (i : Fin g) :
    taylorSeriesAt z (X i - C (z i)) = X i := by
  classical
  ext I
  rw [taylorSeriesAt_coeff, taylorCoeffAt_sub hr0 hz (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r (z i)), sub_tzC,
    X_def, taylorCoeffAt_monomial₂, one_mul]
  have hQ : translatedMonomial z (Finsupp.single i 1) = X i + C (z i) := by
    unfold translatedMonomial
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Finsupp.single_eq_same, pow_one]
    rw [Finset.prod_eq_one (fun j hj => by
      rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), pow_zero]), mul_one]
  rw [hQ, map_add, add_sub_cancel_right, X_def]

theorem taylorSeriesAt_pow (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {f : MvPowerSeries (Fin g) ℂ_[p]}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] g r) (n : ℕ) : taylorSeriesAt z (f ^ n) = taylorSeriesAt z f ^ n := by
  induction n with
  | zero =>
    ext I
    rw [pow_zero, pow_zero, taylorSeriesAt_coeff, ← map_one (C (σ := Fin g) (R := ℂ_[p])), sub_tzC]
  | succ n ih =>
    rw [pow_succ, taylorSeriesAt_mul hr0 hz (pow_mem hf n) hf, ih, pow_succ]

theorem taylorSeriesAt_prod (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) (s : Finset (Fin g))
    (F : Fin g → MvPowerSeries (Fin g) ℂ_[p]) (hF : ∀ i, F i ∈ tateAlgebraEqualRadius ℂ_[p] g r) :
    taylorSeriesAt z (∏ i ∈ s, F i) = ∏ i ∈ s, taylorSeriesAt z (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext I
    rw [Finset.prod_empty, Finset.prod_empty, taylorSeriesAt_coeff,
      ← map_one (C (σ := Fin g) (R := ℂ_[p])), sub_tzC]
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.prod_insert hb,
      taylorSeriesAt_mul hr0 hz (hF b) (prod_mem fun i _ => hF i), ih]

theorem taylorCoeffAt_shiftedMonomial (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖z i‖ ≤ r) (K I : Fin g →₀ ℕ) :
    taylorCoeffAt z (shiftedMonomial z K) I = if I = K then 1 else 0 := by
  classical
  have hmem : ∀ i, (X i - C (z i)) ^ (K i) ∈ tateAlgebraEqualRadius ℂ_[p] g r := fun i =>
    pow_mem (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r (z i))) _
  rw [← taylorSeriesAt_coeff]
  unfold shiftedMonomial
  rw [taylorSeriesAt_prod hr0 hz _ _ hmem]
  have e : ∏ i, taylorSeriesAt z ((X i - C (z i)) ^ (K i)) = ∏ i, (X i : MvPowerSeries (Fin g) ℂ_[p]) ^ (K i) :=
    Finset.prod_congr rfl fun i _ => by
      rw [taylorSeriesAt_pow hr0 hz (sub_mem (X_mem_tateAlgebraEqualRadius₃ r i) (C_mem_tateAlgebraEqualRadius₅ r (z i))), taylorSeriesAt_X_sub_C hr0 hz]
  rw [e, prod_X_pow_eq_monomial_sum_single, Finsupp.univ_sum_single, coeff_monomial]

theorem a_poly_mem {R k : ℕ} (r : ℝ) (z : Fin g → ℂ_[p]) (y : Fin R × multiIndexDegLe g k → ℂ_[p])
    (i : Fin R) : jetPolynomial z y i ∈ tateAlgebraEqualRadius ℂ_[p] g r :=
  Subring.sum_mem _ fun K _ => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (shiftedMonomial_mem_tateAlgebra r z K.1)

theorem taylorCoeffAt_finset_sum (hr0 : 0 < r) (hz : ∀ i, ‖z i‖ ≤ r) {ι : Type} (s : Finset ι)
    (F : ι → MvPowerSeries (Fin g) ℂ_[p]) (hF : ∀ l, F l ∈ tateAlgebraEqualRadius ℂ_[p] g r) (I : Fin g →₀ ℕ) :
    taylorCoeffAt z (∑ l ∈ s, F l) I = ∑ l ∈ s, taylorCoeffAt z (F l) I := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    unfold taylorCoeffAt
    simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      taylorCoeffAt_add hr0 hz (hF b) (Subring.sum_mem _ fun l _ => hF l), ih]

theorem a_jet_poly (hr0 : 0 < r) (hr1 : r < 1) (hz : ∀ i, ‖z i‖ ≤ r) {R k : ℕ}
    (y : Fin R × multiIndexDegLe g k → ℂ_[p]) : jetCoeffsAt z k (jetPolynomial z y) = y := by
  classical
  funext rK
  obtain ⟨l, I⟩ := rK
  simp only [jetCoeffsAt, jetPolynomial]
  rw [taylorCoeffAt_finset_sum hr0 hz Finset.univ (fun K : multiIndexDegLe g k => C (y (l, K)) * shiftedMonomial z K.1)
    (fun K => Subring.mul_mem _ (C_mem_tateAlgebraEqualRadius₅ r _) (shiftedMonomial_mem_tateAlgebra r z K.1))]
  rw [Finset.sum_eq_single I (fun K _ hK => ?_) (fun h => absurd (Finset.mem_univ I) h)]
  · rw [taylorCoeffAt_C_mul, taylorCoeffAt_shiftedMonomial hr0 hr1 hz, if_pos rfl, mul_one]
  · rw [taylorCoeffAt_C_mul, taylorCoeffAt_shiftedMonomial hr0 hr1 hz, if_neg (fun h => hK (Subtype.ext h.symm)), mul_zero]

end

end AbsoluteGrothendieck.GaussPointSenTheory.J
