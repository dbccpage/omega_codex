import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.GaussNormOne

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)

def residueClassModSmall (x : C') : unitBallModSmall C' ε := if h : ‖x‖ ≤ 1 then Ideal.Quotient.mk _ ⟨x, h⟩ else 0

theorem rescaledCoeffClass_eq {g : ℕ} (a : C') (f : MvPowerSeries (Fin g) C') (I : Fin g →₀ ℕ) :
    rescaledCoeffClass ε a f I = residueClassModSmall ε (coeff I f * a ^ (I.sum fun _ k => k)) := rfl

theorem residueClassModSmall_add {x y : C'} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residueClassModSmall ε (x + y) = residueClassModSmall ε x + residueClassModSmall ε y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  unfold residueClassModSmall
  rw [dif_pos hx, dif_pos hy, dif_pos hxy, ← map_add]
  rfl

theorem residueClassModSmall_mul {x y : C'} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    residueClassModSmall ε (x * y) = residueClassModSmall ε x * residueClassModSmall ε y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  unfold residueClassModSmall
  rw [dif_pos hx, dif_pos hy, dif_pos hxy, ← map_mul]
  rfl

theorem residueClassModSmall_sum {ι : Type*} (s : Finset ι) (x : ι → C') (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) :
    residueClassModSmall ε (∑ i ∈ s, x i) = ∑ i ∈ s, residueClassModSmall ε (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold residueClassModSmall
    rw [Finset.sum_empty, dif_pos (by simp), Finset.sum_empty]
    exact (Ideal.Quotient.eq_zero_iff_mem).2 (by show ‖(0 : C')‖ ≤ ε; simp)
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb]
    have hs : ‖∑ i ∈ s, x i‖ ≤ 1 :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => hx i (by simp [hi])
    rw [residueClassModSmall_add ε (hx b (by simp)) hs, ih fun i hi => hx i (by simp [hi])]

theorem residueClassModSmall_one : residueClassModSmall ε (1 : C') = 1 := by
  unfold residueClassModSmall
  rw [dif_pos (by simp)]
  rfl

theorem residueClassModSmall_zero : residueClassModSmall ε (0 : C') = 0 := by
  unfold residueClassModSmall
  rw [dif_pos (by simp)]
  exact (Ideal.Quotient.eq_zero_iff_mem).2 (by show ‖(0 : C')‖ ≤ ε; simp)

theorem residueClassModSmall_eq_zero_iff {x : C'} (hx : ‖x‖ ≤ 1) : residueClassModSmall ε x = 0 ↔ ‖x‖ ≤ ε := by
  unfold residueClassModSmall
  rw [dif_pos hx, Ideal.Quotient.eq_zero_iff_mem]
  rfl

section poly

variable {g : ℕ} (r : ℝ) [hr : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)] (a : C') (ha : ‖a‖ = r)
include ha

theorem norm_coeff_mul_pow_sum (f : MvPowerSeries (Fin g) C') (J : Fin g →₀ ℕ) :
    ‖coeff J f * a ^ (J.sum fun _ k => k)‖ = ‖coeff J f‖ * J.prod ((fun _ : Fin g => r) · ^ ·) := by
  rw [norm_mul, norm_pow, ha, prod_const_radius_pow_eq_pow_sum]

theorem norm_coeff_mul_pow_sum_le_one (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r))
    (hf : polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') ≤ 1) (J : Fin g →₀ ℕ) :
    ‖coeff J (f : MvPowerSeries (Fin g) C') * a ^ (J.sum fun _ k => k)‖ ≤ 1 := by
  rw [norm_coeff_mul_pow_sum r a ha]
  exact (norm_coeff_mul_le_polyradiusGaussNorm f.2 J).trans hf

omit ha in
theorem reductionModSmallExists_fin (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (hε : 0 < ε) :
    {J : Fin g →₀ ℕ | ¬ ‖coeff J (f : MvPowerSeries (Fin g) C')‖ * J.prod ((fun _ : Fin g => r) · ^ ·) < ε}.Finite :=
  Filter.eventually_cofinite.mp ((show MvPowerSeries.IsRestricted _ _ from f.2).eventually
    (gt_mem_nhds (show (0 : ℝ) < ε from hε)))

def tateReductionPoly (hε : 0 < ε) (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) : MvPolynomial (Fin g) (unitBallModSmall C' ε) :=
  ∑ J ∈ (reductionModSmallExists_fin ε r f hε).toFinset, MvPolynomial.monomial J (rescaledCoeffClass ε a (f : MvPowerSeries (Fin g) C') J)

theorem tateReductionPoly_coeff (hε : 0 < ε) (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) (J : Fin g →₀ ℕ) :
    (tateReductionPoly ε r a hε f).coeff J = rescaledCoeffClass ε a (f : MvPowerSeries (Fin g) C') J := by
  simp only [tateReductionPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hJ
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_not] at hJ
    rw [rescaledCoeffClass_eq]
    unfold residueClassModSmall
    split_ifs with h1
    · refine ((Ideal.Quotient.eq_zero_iff_mem).2 ?_).symm
      show ‖coeff J (f : MvPowerSeries (Fin g) C') * a ^ (J.sum fun _ k => k)‖ ≤ ε
      rw [norm_coeff_mul_pow_sum r a ha]; exact hJ.le
    · rfl

end poly

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
