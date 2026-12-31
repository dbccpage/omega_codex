import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.KummerExponentialCoefficients
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.W4Base Filter Topology

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

theorem expLin_mem_tateAlgebra (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p) :
    S.expLin lam ∈ polyradiusTateAlgebra Cp S.g S.rad :=
  (Subring.mem_inf.1 (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_mem lam (fun _ => Subfield.mem_top _) hlam)).1

theorem gaussNorm_expLin_sub_expPartialSumPoly_le (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ K,
      polyradiusGaussNorm S.rad (S.expLin lam - (expPartialSumPoly S lam K : S.PS)) ≤ ρ ^ K := by
  have hom : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1
  set ρ : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p) with hρ
  have hx0 : ∀ j, 0 ≤ S.rad j * ‖lam j‖ := fun j =>
    mul_nonneg (rad_pos₂ S j).le (norm_nonneg _)
  have hρ0 : 0 ≤ ρ := le_trans (div_nonneg (hx0 0) hom.le)
    (Finset.le_sup' (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p) (Finset.mem_univ 0))
  have hρ1 : ρ < 1 := by
    rw [hρ, Finset.sup'_lt_iff]
    intro j _
    rw [div_lt_one hom]; exact hlam j
  refine ⟨ρ, hρ0, hρ1, fun K => ?_⟩
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (pow_nonneg hρ0 _) fun I => ?_
  rw [map_sub, CompatibilityTheory.MvPolynomial.coeff_coe, coeff_expPartialSumPoly]
  split_ifs with hK
  · rw [sub_self, norm_zero, zero_mul]; exact pow_nonneg hρ0 _
  · rw [sub_zero]
    have hw := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.gaussWeightTerm_exp S lam I
    unfold AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.gaussWeightTerm at hw
    rw [hw]
    have hfac : ∀ j, (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ ≤ ρ ^ (I j) := by
      intro j
      refine (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_factor_le S _ 0 (hx0 j) (hlam j) _).trans
        (pow_le_pow_left₀ (div_nonneg (hx0 j) hom.le) ?_ _)
      exact Finset.le_sup' (fun j => S.rad j * ‖lam j‖ / expConvergenceRadius p) (Finset.mem_univ j)
    calc ∏ j, (S.rad j * ‖lam j‖) ^ (I j) / ‖((I j).factorial : Cp)‖ ≤ ∏ j, ρ ^ (I j) :=
          Finset.prod_le_prod₀ (fun j _ => AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_factor_nonneg S lam j _)
            (fun j _ => hfac j)
      _ = ρ ^ I.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ K := pow_le_pow_of_le_one hρ0 hρ1.le (not_lt.1 hK)

theorem polyToGaussField_C_inv (c : Cp) : polyToGaussField S (MvPolynomial.C c⁻¹) = (polyToGaussField S (MvPolynomial.C c))⁻¹ := by
  exact map_inv₀ ((polyToGaussField S).comp MvPolynomial.C) c

theorem polyToGaussField_E (lam : Fin S.g → Cp) (K : ℕ) :
    polyToGaussField S (expPartialSumPoly S lam K) =
      ∑ k ∈ Finset.range K, polyToGaussField S (linearFormPoly lam) ^ k / (k.factorial : polydiscGaussField S) := by
  rw [expPartialSumPoly, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hn : polyToGaussField S (MvPolynomial.C (k.factorial : Cp)) = (k.factorial : polydiscGaussField S) :=
    map_natCast ((polyToGaussField S).comp MvPolynomial.C) _
  rw [map_mul, map_pow, polyToGaussField_C_inv, hn, div_eq_inv_mul]

theorem norm_linearFormPoly_lt_expConvergenceRadius (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p) :
    ‖polyToGaussField S (linearFormPoly lam)‖ < expConvergenceRadius p := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun j => S.rad j * ‖lam j‖)
    Finset.univ_nonempty
  have hmax : ∀ j, S.rad j * ‖lam j‖ ≤ S.rad i0 * ‖lam i0‖ := fun j => hi0 j (Finset.mem_univ j)
  have hE := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.w_exp_sub_one (S := S) lam hlam i0 hmax
  have hE1 : S.expLin lam - 1 ∈ polyradiusTateAlgebra Cp S.g S.rad := sub_mem (expLin_mem_tateAlgebra S lam hlam) (one_mem _)
  rw [norm_polynomialMap_eq_polyradiusGaussNorm]
  refine lt_of_le_of_lt ?_ (hlam i0)
  rw [← hE]
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _) fun I => ?_
  have hc : MvPowerSeries.coeff I ((linearFormPoly lam : MvPolynomial (Fin S.g) Cp) : S.PS) =
      if I.degree = 1 then MvPowerSeries.coeff I (S.expLin lam - 1) else 0 := by
    rw [CompatibilityTheory.MvPolynomial.coeff_coe]
    have h1 := coeff_lin_pow' S lam 1 I
    rw [pow_one] at h1
    rw [h1]
    split_ifs with hd
    · have hI0 : I ≠ 0 := fun h => by rw [h, map_zero] at hd; exact zero_ne_one hd
      rw [map_sub, MvPowerSeries.coeff_one, if_neg hI0, sub_zero,
        AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_coeff_expLin, Finset.prod_div_distrib]
      simp
    · rfl
  rw [hc]
  split_ifs
  · exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm hE1 I
  · rw [norm_zero, zero_mul]; exact AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_nonneg _ _

theorem seriesToGaussField_exp (lam : Fin S.g → Cp) (hlam : ∀ j, S.rad j * ‖lam j‖ < expConvergenceRadius p) :
    seriesToGaussField S (S.expLin lam) = AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.normedFieldExpSeries₂ (polyToGaussField S (linearFormPoly lam)) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := gaussNorm_expLin_sub_expPartialSumPoly_le S lam hlam
  have hmem := expLin_mem_tateAlgebra S lam hlam
  have h1 : Tendsto (fun K => polyToGaussField S (expPartialSumPoly S lam K)) atTop (𝓝 (seriesToGaussField S (S.expLin lam))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have e : ∀ K, polyToGaussField S (expPartialSumPoly S lam K) - seriesToGaussField S (S.expLin lam) =
        -seriesToGaussField S (S.expLin lam - (expPartialSumPoly S lam K : S.PS)) := by
      intro K
      have hsplit : S.expLin lam = (S.expLin lam - (expPartialSumPoly S lam K : S.PS)) + (expPartialSumPoly S lam K : S.PS) := by
        ring
      conv_lhs => rw [hsplit]
      rw [seriesToGaussField_add S (sub_mem hmem (isRestricted_rad_coe_mvPolynomial S _)) (isRestricted_rad_coe_mvPolynomial S _), seriesToGaussField_poly]
      ring
    simp_rw [e, norm_neg]
    refine squeeze_zero (fun K => norm_nonneg _) (fun K => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    rw [norm_seriesMap_eq_polyradiusGaussNorm S (sub_mem hmem (isRestricted_rad_coe_mvPolynomial S _))]
    exact hρ K
  have hy := norm_linearFormPoly_lt_expConvergenceRadius S lam hlam
  have hsum := ((AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.expSecondOrderEstimate_thm (polydiscGaussField S) p hp.out (extendsPadicNorm_polydiscGaussField S)
    (polyToGaussField S (linearFormPoly lam)) hy).1).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun K => polyToGaussField S (expPartialSumPoly S lam K)) atTop
      (𝓝 (AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.normedFieldExpSeries₂ (polyToGaussField S (linearFormPoly lam)))) := by
    simp_rw [polyToGaussField_E]
    exact hsum
  exact tendsto_nhds_unique h1 h2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm
