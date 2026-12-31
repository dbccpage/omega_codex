import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Equivariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Injectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.Connection

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem restriction_algebraic_identities (hM : linearFormMatrixIsUnit S hgh) (hds : invariantDerivationLaws S hgh) : restrictionIdentities S hgh := by
  intro hd n
  exact ⟨ainfExpMapScaled_add S hgh n, ainfExpMapScaled_mul S hgh n, restriction_const S hgh n,
    fun x => ainfExpMapScaled_succ S hgh n x, fun x => ainfExpMapScaled_ainfDerivation S hgh hds hd n x,
    fun a ha => ainfExpMapScaled_mono_eq_multLeafGroupElement S hgh (hM hd) n a ha, restriction_scaled_var S hgh n, constantCoeff_ainfExpMapScaled S hgh n,
    fun σ x => ainfExpMapScaled_ainfAction S hgh (hM hd) σ n x⟩

theorem dAmem_thm : derivationPreservesLevel S := by
  intro n x hx
  obtain ⟨N, a, f, h, rfl⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.exists_eq_sum_fin_mono S n ⊤ hx
  rw [map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [ainfDerivation_mono]
  refine AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.mono_mem_A_of_mem_lat_of_mem_OP (h i).1 (Subring.mul_mem _ ?_ (Subring.add_mem _
    (Subring.mul_mem _ ?_ (h i).2) (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pderiv_OP (h i).2)))
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩
  · exact Subring.mem_inf.2 ⟨MvPowerSeries.isRestricted_C _ _, fun _ => Subfield.mem_top _⟩

theorem gnorm_pow (c : ℕ) (a : padicRationalSpace p S.h) :
    S.gnorm ((p : ℚ_[p]) ^ c • a) = (p : ℝ)⁻¹ ^ c * S.gnorm a := by
  have hz : (((p : ℤ_[p]) ^ c : ℤ_[p]) : ℚ_[p]) = (p : ℚ_[p]) ^ c := by
    rw [PadicInt.coe_pow, PadicInt.coe_natCast]
  unfold W4Base.gnorm
  rw [Real.mul_iSup_of_nonneg (by positivity)]
  congr 1
  funext i
  rw [← hz, lin_padicInt_smul, norm_mul, map_pow, map_natCast, norm_pow, S.norm_p]
  ring

theorem shift_thm : admissibleShiftExists S hgh := by
  intro _ hN
  obtain ⟨n1, hn1⟩ := hN.T_sub
  have hrad : ∀ j, 0 < S.rad j := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S
  have hom : 0 < expConvergenceRadius p := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1
  set B : ℝ := (∑ j, ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j) +
    (∑ i, S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p) + 1 with hB
  have hgn : ∀ a, 0 ≤ S.gnorm a := fun a => by
    unfold W4Base.gnorm
    exact Real.iSup_nonneg fun i => mul_nonneg (hrad i).le (norm_nonneg _)
  have hB1 : 1 ≤ B := by
    have h1 : 0 ≤ ∑ j, ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (hrad j).le
    have h2 : 0 ≤ ∑ i, S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p :=
      Finset.sum_nonneg fun i _ => div_nonneg (hgn _) hom.le
    linarith
  have hp1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / B by positivity) hp1
  have hc' : (p : ℝ)⁻¹ ^ c * B < 1 := by
    have := mul_lt_mul_of_pos_right hc (show 0 < B by linarith)
    rwa [one_div, inv_mul_cancel₀ (by linarith)] at this
  have hpc0 : 0 ≤ (p : ℝ)⁻¹ ^ c := by positivity
  refine ⟨c, max c n1, ?_, ?_, le_max_left _ _, ?_⟩
  · intro j i
    have ht : ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j ≤ B := by
      have h1 : ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j ≤ ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j :=
        Finset.single_le_sum (f := fun i => ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j)
          (fun i _ => div_nonneg (norm_nonneg _) (hrad j).le) (Finset.mem_univ i)
      have h2 : ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j ≤ ∑ j, ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j :=
        Finset.single_le_sum (f := fun j => ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j)
          (fun j _ => Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (hrad j).le)
          (Finset.mem_univ j)
      have h3 : 0 ≤ ∑ i, S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p :=
        Finset.sum_nonneg fun i _ => div_nonneg (hgn _) hom.le
      linarith
    have h4 : (p : ℝ)⁻¹ ^ c * (‖multLeafLinMatrixInv S hgh j i‖ / S.rad j) ≤ 1 := by
      calc (p : ℝ)⁻¹ ^ c * (‖multLeafLinMatrixInv S hgh j i‖ / S.rad j) ≤ (p : ℝ)⁻¹ ^ c * B :=
            mul_le_mul_of_nonneg_left ht hpc0
        _ ≤ 1 := hc'.le
    rw [mul_div_assoc'] at h4
    exact (div_le_one (hrad j)).mp h4
  · intro i
    show S.gnorm ((p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i) < expConvergenceRadius p
    rw [gnorm_pow]
    have ht : S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p ≤ B := by
      have h1 : S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p ≤ ∑ i, S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p :=
        Finset.single_le_sum (f := fun i => S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p)
          (fun i _ => div_nonneg (hgn _) hom.le) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j, ∑ i, ‖multLeafLinMatrixInv S hgh j i‖ / S.rad j :=
        Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (hrad j).le
      linarith
    have h4 : (p : ℝ)⁻¹ ^ c * (S.gnorm (multLeafBasisVec S hgh i) / expConvergenceRadius p) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht hpc0) hc'
    rw [mul_div_assoc'] at h4
    exact (div_lt_one hom).mp h4
  · intro a ha
    exact S.lat_mono (le_max_right c n1) (hn1 ha)

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
