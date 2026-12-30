import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.Coefficients.LiftedSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.TateAlgebra.Basic

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.NagataSubstitution

noncomputable section

theorem prod_const_radius_pow_eq_pow_sum {g : ℕ} (r : ℝ) (I : Fin g →₀ ℕ) :
    I.prod ((fun _ : Fin g => r) · ^ ·) = r ^ (I.sum fun _ k => k) := by
  rw [Finsupp.prod_pow, Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype]
  intro i; rfl

theorem finsupp_sum_cons_zero {g : ℕ} (J : Fin g →₀ ℕ) :
    ((Finsupp.cons 0 J : Fin (g + 1) →₀ ℕ).sum fun _ k => k) = J.sum fun _ k => k := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
    Fin.sum_univ_succ, Finsupp.cons_zero, zero_add]
  simp [Finsupp.cons_succ]

theorem seriesAddFirstVar_coeff_cons {C' : Type*} [NontriviallyNormedField C'] {g : ℕ}
    (t : MvPowerSeries (Fin g) C') (J : Fin g →₀ ℕ) :
    coeff (Finsupp.cons 0 J) (seriesAddFirstVar t) = coeff J t := by
  show (if (Finsupp.cons 0 J : Fin (g + 1) →₀ ℕ) 0 = 0 then coeff (Finsupp.tail (Finsupp.cons 0 J)) t else 0) = _
  rw [Finsupp.cons_zero, if_pos rfl, Finsupp.tail_cons]

theorem seriesAddFirstVar_coeff_ne {C' : Type*} [NontriviallyNormedField C'] {g : ℕ}
    (t : MvPowerSeries (Fin g) C') (I : Fin (g + 1) →₀ ℕ) (h : I 0 ≠ 0) :
    coeff I (seriesAddFirstVar t) = 0 := by
  show (if I 0 = 0 then coeff (Finsupp.tail I) t else 0) = 0
  rw [if_neg h]

theorem mapDomain_succ_tail_of_apply_zero {g : ℕ} (I : Fin (g + 1) →₀ ℕ) (h : I 0 = 0) :
    Finsupp.mapDomain Fin.succ (Finsupp.tail I) = I := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [Finsupp.mapDomain_notin_range _ _ (by simp [Fin.succ_ne_zero]), h]
  · rw [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective g), Finsupp.tail_apply]

theorem rescaledCoeffClass_zero {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
    (ε : NNReal) (a : C') (f : MvPowerSeries (Fin g) C') (I : Fin g →₀ ℕ) (h : coeff I f = 0) :
    rescaledCoeffClass ε a f I = 0 := by
  unfold rescaledCoeffClass
  have h1 : ‖coeff I f * a ^ (I.sum fun _ k => k)‖ ≤ 1 := by rw [h, zero_mul, norm_zero]; exact zero_le_one
  rw [dif_pos h1]
  have : (⟨coeff I f * a ^ (I.sum fun _ k => k), h1⟩ : unitBallValuationSubring C') = 0 := by
    ext1; simp [h]
  rw [this, map_zero]

theorem liftedSeriesReductionPolynomial_thm : liftedSeriesReductionPolynomial := by
  intro C' _ _ g r hr a ha ε _ hε0 t ht ht1
  have hrh : ∀ i : Fin (g + 1), 0 < (fun _ : Fin (g + 1) => r) i := fun _ => hr
  have hrh' : ∀ i : Fin g, 0 < (fun _ : Fin g => r) i := fun _ => hr
  have hres : MvPowerSeries.IsRestricted (fun _ : Fin g => r) t := by
    have h1 : MvPowerSeries.IsRestricted (fun _ : Fin (g + 1) => r) (seriesAddFirstVar t) := ht
    have hinj : Function.Injective (fun J : Fin g →₀ ℕ => (Finsupp.cons 0 J : Fin (g + 1) →₀ ℕ)) :=
      fun J J' h => by simpa using congrArg Finsupp.tail h
    have := h1.comp hinj.tendsto_cofinite
    refine this.congr fun J => ?_
    simp only [Function.comp_apply, seriesAddFirstVar_coeff_cons, prod_const_radius_pow_eq_pow_sum, finsupp_sum_cons_zero]
  have hnorm : ∀ J : Fin g →₀ ℕ, ‖coeff J t * a ^ (J.sum fun _ k => k)‖ =
      ‖coeff J t‖ * J.prod ((fun _ : Fin g => r) · ^ ·) := by
    intro J; rw [norm_mul, norm_pow, ha, prod_const_radius_pow_eq_pow_sum]
  have hle1 : ∀ J, ‖coeff J t‖ * J.prod ((fun _ : Fin g => r) · ^ ·) ≤ 1 := fun J =>
    (norm_coeff_mul_le_polyradiusGaussNorm hres J).trans ht1.le
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0] at ht1
    have : polyradiusGaussNorm (fun _ : Fin g => r) (0 : MvPowerSeries (Fin g) C') = 0 :=
      MvPowerSeries.gaussNorm_zero _ _ norm_zero
    rw [this] at ht1; exact zero_ne_one ht1
  obtain ⟨J0, hJ0⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hrh' hres ht0
  rw [ht1] at hJ0
  have hfin : {J : Fin g →₀ ℕ | ¬ ‖coeff J t‖ * J.prod ((fun _ : Fin g => r) · ^ ·) < ε}.Finite :=
    Filter.eventually_cofinite.mp (hres.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε0)))
  have hsupp : ∀ J, rescaledCoeffClass ε a t J ≠ 0 → J ∈ hfin.toFinset := by
    intro J hJ
    rw [Set.Finite.mem_toFinset]
    intro hlt
    apply hJ
    unfold rescaledCoeffClass
    have h1 : ‖coeff J t * a ^ (J.sum fun _ k => k)‖ ≤ 1 := by rw [hnorm]; exact hle1 J
    rw [dif_pos h1, Ideal.Quotient.eq_zero_iff_mem]
    show ‖coeff J t * a ^ (J.sum fun _ k => k)‖ ≤ ε
    rw [hnorm]; exact hlt.le
  let T : MvPolynomial (Fin g) (unitBallModSmall C' ε) :=
    ∑ J ∈ hfin.toFinset, MvPolynomial.monomial J (rescaledCoeffClass ε a t J)
  have hT : ∀ J, T.coeff J = rescaledCoeffClass ε a t J := by
    intro J
    simp only [T, CompatibilityTheory.MvPolynomial.coeff_sum, CompatibilityTheory.MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hJ
    · rfl
    · by_contra hne
      exact hJ (hsupp J (Ne.symm hne))
  refine ⟨T, ?_, ?_, ?_⟩
  ·
    show MvPolynomial.map (IsLocalRing.residue (unitBallModSmall C' ε)) T ≠ 0
    intro h0
    have hc := congrArg (fun P => MvPolynomial.coeff J0 P) h0
    simp only [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero, hT] at hc
    have h1 : ‖coeff J0 t * a ^ (J0.sum fun _ k => k)‖ ≤ 1 := by rw [hnorm]; exact hle1 J0
    have hn1 : ‖coeff J0 t * a ^ (J0.sum fun _ k => k)‖ = 1 := by rw [hnorm]; exact hJ0
    unfold rescaledCoeffClass at hc
    rw [dif_pos h1] at hc
    have hne : coeff J0 t * a ^ (J0.sum fun _ k => k) ≠ 0 := by
      intro h; rw [h, norm_zero] at hn1; exact zero_ne_one hn1
    have hinv : (coeff J0 t * a ^ (J0.sum fun _ k => k))⁻¹ ∈ unitBallValuationSubring C' := by
      show ‖(coeff J0 t * a ^ (J0.sum fun _ k => k))⁻¹‖ ≤ 1
      rw [norm_inv, hn1, inv_one]
    have hu : IsUnit (⟨_, h1⟩ : unitBallValuationSubring C') := by
      refine IsUnit.of_mul_eq_one (b := (⟨_, hinv⟩ : unitBallValuationSubring C')) ?_
      ext1
      exact mul_inv_cancel₀ hne
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (hu.map _) hc
  · refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun I => ?_
    by_cases h : I 0 = 0
    · have hI : I = Finsupp.cons 0 (Finsupp.tail I) := by
        rw [← h, Finsupp.cons_tail]
      rw [hI, seriesAddFirstVar_coeff_cons, prod_const_radius_pow_eq_pow_sum, finsupp_sum_cons_zero, ← prod_const_radius_pow_eq_pow_sum]
      exact hle1 _
    · rw [seriesAddFirstVar_coeff_ne t I h, norm_zero, zero_mul]; exact zero_le_one
  · intro I
    by_cases h : I 0 = 0
    · rw [← mapDomain_succ_tail_of_apply_zero I h, CompatibilityTheory.MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective g), hT,
        mapDomain_succ_tail_of_apply_zero I h]
      have hI : I = Finsupp.cons 0 (Finsupp.tail I) := by rw [← h, Finsupp.cons_tail]
      conv_rhs => rw [hI]
      unfold rescaledCoeffClass
      rw [seriesAddFirstVar_coeff_cons, finsupp_sum_cons_zero]
    · rw [CompatibilityTheory.MvPolynomial.coeff_rename_eq_zero, rescaledCoeffClass_zero _ _ _ _ (seriesAddFirstVar_coeff_ne t I h)]
      intro u hu
      exfalso
      apply h
      rw [← hu, Finsupp.mapDomain_notin_range _ _ (by simp [Fin.succ_ne_zero])]

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
