import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Reduction.LocalizationMap
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] (ε : NNReal)
  {g : ℕ} (r : ℝ) [hr : Fact (∀ i : Fin g, 0 < (fun _ : Fin g => r) i)]
  (a : C') (ha : ‖a‖ = r) [Fact ((ε : ℝ) < 1)] (hε : 0 < ε)
include ha

theorem gaussReductionHom_ker (x : gaussValuationSubring (C' := C') (fun _ : Fin g => r)) :
    gaussReductionHom ε r a ha hε x = 0 ↔ ‖(x : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ ε := by
  set u := gaussFractionNum r a ha x
  have hu := gaussFractionNum_eq r a ha x
  have hv := gaussFractionDenom_norm r a ha x
  have hnx : ‖(x : tateGaussField C' g (fun _ : Fin g => r))‖ =
      polyradiusGaussNorm (fun _ : Fin g => r) ((u : polyradiusTateAlgebra C' g (fun _ : Fin g => r)) : MvPowerSeries (Fin g) C') := by
    rw [← norm_algebraMap_tateGaussField_eq_gaussNorm, hu, norm_mul, hv, mul_one]
  have hred : tateReductionHom ε r a ha hε u = 0 ↔ ‖(x : tateGaussField C' g (fun _ : Fin g => r))‖ ≤ ε := by
    rw [hnx, CompatibilityTheory.MvPolynomial.ext_iff]
    simp only [CompatibilityTheory.MvPolynomial.coeff_zero, tateReductionHom_coeff, rescaledCoeffClass_eq]
    have hle := norm_coeff_mul_pow_sum_le_one r a ha u.1 (tatePowerBounded_gauss r u.2)
    simp only [residueClassModSmall_eq_zero_iff ε (hle _), norm_coeff_mul_pow_sum r a ha]
    constructor
    · intro h; exact polyradiusGaussNorm_le_of_forall_le (NNReal.coe_nonneg ε) h
    · intro h J; exact (norm_coeff_mul_le_polyradiusGaussNorm u.1.2 J).trans h
  rw [← hred]
  show IsLocalization.mk' _ _ _ = 0 ↔ _
  rw [IsLocalization.mk'_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hnz := nagataSubstitution_lemma4 (unitBallModSmall C' ε) g m.2
    rw [mem_nonZeroDivisors_iff] at hnz
    exact hnz.1 _ hm
  · intro h
    exact ⟨1, by rw [h, mul_zero]⟩

theorem gaussReductionHom_alg (f : polyradiusTateAlgebra C' g (fun _ : Fin g => r))
    (hf : ‖algebraMap _ (tateGaussField C' g (fun _ : Fin g => r)) f‖ ≤ 1) :
    gaussReductionHom ε r a ha hε ⟨_, hf⟩ = algebraMap _ _ (tateReductionHom ε r a ha hε ⟨f, hf⟩) := by
  show gaussReductionFun ε r a ha hε ⟨_, hf⟩ = _
  rw [gaussReductionFun_eq ε r a ha hε ⟨_, hf⟩ ⟨f, hf⟩ 1 (by simp) (by simp)]
  have h1 : (⟨tateReductionHom ε r a ha hε 1, tatePowerBounded_reduction_content ε r a ha hε 1 (by simp)⟩ :
      contentOneSubmonoid (unitBallModSmall C' ε) g) = 1 := Subtype.ext (map_one _)
  rw [h1, IsLocalization.mk'_one]

theorem pow_exponent_sum_ne_zero (J : Fin g →₀ ℕ) : a ^ (J.sum fun _ k => k) ≠ 0 := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have : J = 0 := Subsingleton.elim _ _
    subst this
    simp
  · have hr0 : 0 < r := hr.out ⟨0, hg⟩
    have : a ≠ 0 := by
      intro h0; rw [h0, norm_zero] at ha; linarith
    exact pow_ne_zero _ this

omit [Fact ((ε : ℝ) < 1)] in
theorem seriesAddFirstVar_poly [Fact ((ε : ℝ) < 1)] (P : MvPolynomial (Fin g) (unitBallModSmall C' ε)) :
    ∃ f : polyradiusTateAlgebra C' g (fun _ : Fin g => r),
      polyradiusGaussNorm (fun _ : Fin g => r) (f : MvPowerSeries (Fin g) C') ≤ 1 ∧
      ∀ I, P.coeff I = rescaledCoeffClass ε a (f : MvPowerSeries (Fin g) C') I := by
  choose o ho using fun J : Fin g →₀ ℕ => Ideal.Quotient.mk_surjective (P.coeff J)
  set poly : MvPolynomial (Fin g) C' :=
    ∑ J ∈ P.support, MvPolynomial.monomial J ((o J : C') * (a ^ (J.sum fun _ k => k))⁻¹)
  have hcoeff : ∀ J, MvPolynomial.coeff J poly =
      if J ∈ P.support then (o J : C') * (a ^ (J.sum fun _ k => k))⁻¹ else 0 := by
    intro J
    simp only [poly, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hterm : ∀ J, MvPolynomial.coeff J poly * a ^ (J.sum fun _ k => k) =
      if J ∈ P.support then (o J : C') else 0 := by
    intro J
    rw [hcoeff]
    split_ifs
    · rw [mul_assoc, inv_mul_cancel₀ (pow_exponent_sum_ne_zero r a ha J), mul_one]
    · rw [zero_mul]
  have hres : MvPowerSeries.IsRestricted (fun _ : Fin g => r) (poly : MvPowerSeries (Fin g) C') := by
    refine tendsto_const_nhds.congr' ?_
    refine Filter.eventually_cofinite.2 ((P.support.finite_toSet).subset fun J hJ => ?_)
    simp only [Set.mem_setOf_eq] at hJ
    by_contra hJs
    have hJs' : J ∉ P.support := by simpa using hJs
    apply hJ
    rw [CompatibilityTheory.MvPolynomial.coeff_coe, hcoeff, if_neg hJs', norm_zero, zero_mul]
  refine ⟨⟨_, hres⟩, ?_, fun I => ?_⟩
  · refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun J => ?_
    rw [← norm_coeff_mul_pow_sum r a ha, CompatibilityTheory.MvPolynomial.coeff_coe, hterm]
    split_ifs
    · exact (o J).2
    · rw [norm_zero]; exact zero_le_one
  · rw [rescaledCoeffClass_eq]
    change _ = residueClassModSmall ε (MvPolynomial.coeff I poly * a ^ (I.sum fun _ k => k))
    rw [hterm]
    split_ifs with hI
    · have hcl : residueClassModSmall ε ((o I : unitBallValuationSubring C') : C') = Ideal.Quotient.mk _ (o I) := by
        unfold residueClassModSmall
        split_ifs with h
        · rfl
        · exact absurd (o I).2 h
      rw [hcl]
      exact (ho I).symm
    · rw [residueClassModSmall_zero]
      exact CompatibilityTheory.MvPolynomial.notMem_support_iff.1 hI

omit ha in
theorem reductionModSmallExists_thm : reductionModSmallExists := by
  intro C' _ _ g r _ a ha ε _ hε
  refine ⟨gaussReductionHom ε r a ha hε, gaussReductionHom_ker ε r a ha hε, fun f hf => ?_,
    fun P => seriesAddFirstVar_poly ε r a ha P⟩
  exact ⟨_, fun I => tateReductionHom_coeff ε r a ha hε ⟨f, hf⟩ I, gaussReductionHom_alg ε r a ha hε f hf⟩

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
