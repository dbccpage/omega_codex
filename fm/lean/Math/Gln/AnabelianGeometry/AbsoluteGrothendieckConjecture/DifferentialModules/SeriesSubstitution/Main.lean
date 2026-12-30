import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.SeriesSubstitution.Coefficients
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.T0 AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {m : ℕ}

omit [IsUltrametricDist CC] in
theorem norm_mul_prod_mul_finsupp_prod_pow (c : CC) (w : Fin (m + 1) → CC) (ρ' : Fin (m + 1) → ℝ) (J : Fin (m + 1) →₀ ℕ) :
    ‖c * ∏ i, w i‖ * J.prod (ρ' · ^ ·) = ‖c‖ * ∏ i, (‖w i‖ * ρ' i ^ J i) := by
  rw [norm_mul, norm_prod, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finset.prod_mul_distrib, mul_assoc]

theorem finsupp_prod_pow_eq_prod_univ₃ (ρ : Fin (m + 1) → ℝ) (I : Fin (m + 1) →₀ ℕ) : I.prod (ρ · ^ ·) = ∏ i, ρ i ^ I i :=
  Finsupp.prod_fintype _ _ fun _ => pow_zero _

variable {u : Fin (m + 1) → PowerSeries CC} {ρ ρ' : Fin (m + 1) → ℝ}

theorem norm_coeff_sb_mul_prod_le (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, 0 < ρ' i)
    (hl : ∀ i, BoundedOnClosedDisc (ρ' i) (u i) (ρ i)) (f : PS m CC) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ I, ‖coeff I f‖ * I.prod (ρ · ^ ·) ≤ B) (J : Fin (m + 1) →₀ ℕ) :
    ‖coeff J (sb u f)‖ * J.prod (ρ' · ^ ·) ≤ B := by
  rw [coeff_sb_eq_finsum u hu]
  refine norm_finsum_mul_le _ _ _ (polyradius_prod_pow_pos₂ hρ' J).le hB fun I => le_trans ?_ (hf I)
  rw [norm_mul_prod_mul_finsupp_prod_pow, finsupp_prod_pow_eq_prod_univ₃]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun i _ => mul_nonneg (norm_nonneg _) (pow_nonneg (hρ' i).le _))
    fun i _ => norm_coeff_pow_mul_pow_le (u i) (hρ i).le (hρ' i).le (hl i).2 (I i) (J i)) (norm_nonneg _)

theorem sb_monomial_mem_isRestricted_subring (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (hl : ∀ i, BoundedOnClosedDisc (ρ' i) (u i) (ρ i))
    (I : Fin (m + 1) →₀ ℕ) (c : CC) : sb u (monomial I c) ∈ IsRestricted.subring (R := CC) ρ' := by
  unfold sb
  rw [subst_monomial (hasSubst_oneVariableSeries u hu), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  refine mul_mem (isRestricted_C ρ' c) (prod_mem fun i _ => pow_mem ?_ _)
  exact (isRestricted_oneVariableSeries_iff_tendsto i (u i) ρ').2 (hl i).1

theorem isRestricted_seriesSubst (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, 0 < ρ' i)
    (hl : ∀ i, BoundedOnClosedDisc (ρ' i) (u i) (ρ i)) (f : PS m CC) (hf : IsRestricted ρ f) : IsRestricted ρ' (sb u f) := by
  classical
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun J =>
    ha.trans_le (mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ hρ' J).le), fun a ha => ?_⟩
  have hε : 0 < a / 2 := half_pos ha
  have hfin : {I : Fin (m + 1) →₀ ℕ | ¬ ‖coeff I f‖ * I.prod (ρ · ^ ·) < a / 2}.Finite :=
    Filter.eventually_cofinite.1 (hf.eventually (gt_mem_nhds hε))
  obtain ⟨P, hP⟩ : ∃ P : PS m CC, P = ∑ I ∈ hfin.toFinset, monomial I (coeff I f) := ⟨_, rfl⟩
  have hPc : ∀ I, coeff I P = if I ∈ hfin.toFinset then coeff I f else 0 := fun I => by
    rw [hP, map_sum]
    simp only [coeff_monomial]
    rw [Finset.sum_ite_eq]
  have hPr : IsRestricted ρ' (sb u P) := by
    rw [← sb_hom_apply_eq_sb u hu, hP, map_sum]
    refine (IsRestricted.subring (R := CC) ρ').sum_mem fun I _ => ?_
    rw [sb_hom_apply_eq_sb]
    exact sb_monomial_mem_isRestricted_subring hu hl I _
  have hT : ∀ I, ‖coeff I (f - P)‖ * I.prod (ρ · ^ ·) ≤ a / 2 := fun I => by
    rw [map_sub, hPc]
    split_ifs with h
    · rw [sub_self, norm_zero, zero_mul]
      exact hε.le
    · rw [sub_zero]
      by_contra h2
      exact h (hfin.mem_toFinset.2 fun h3 => h2 h3.le)
  have he : sb u f = sb u P + sb u (f - P) := by
    rw [← sb_hom_apply_eq_sb u hu, ← sb_hom_apply_eq_sb u hu, ← sb_hom_apply_eq_sb u hu, ← map_add, add_sub_cancel]
  filter_upwards [hPr.eventually (gt_mem_nhds hε)] with J hJ
  have h1 := norm_coeff_sb_mul_prod_le hu hρ hρ' hl (f - P) hε.le hT J
  rw [he, map_add]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (polyradius_prod_pow_pos₂ hρ' J).le).trans_lt ?_
  rw [add_mul]
  linarith

theorem gaussNorm_le_gaussNorm_sb (hu : ∀ i, PowerSeries.constantCoeff (u i) = 0) (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, 0 < ρ' i)
    (hl : ∀ i, BoundedOnClosedDisc (ρ' i) (u i) (ρ i)) (f : PS m CC) (hf : IsRestricted ρ f)
    (h : ∀ i, ‖PowerSeries.coeff 1 (u i)‖ * ρ' i = ρ i ∧
      ∀ n, 2 ≤ n → ‖PowerSeries.coeff n (u i)‖ * ρ' i ^ n < ρ i) :
    polyradiusGaussNorm ρ f ≤ polyradiusGaussNorm ρ' (sb u f) := by
  classical
  by_cases hG : polyradiusGaussNorm ρ f ≤ 0
  · exact hG.trans (polyradiusGaussNorm_nonneg _ _)
  have hG0 : 0 < polyradiusGaussNorm ρ f := not_le.1 hG
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hG (polyradiusGaussNorm_le_of_forall_le le_rfl fun t => by simp)
  obtain ⟨J, hJ⟩ := exists_norm_coeff_mul_eq_polyradiusGaussNorm hρ hf hf0
  refine le_trans (le_of_eq ?_) (norm_coeff_mul_le_polyradiusGaussNorm (isRestricted_seriesSubst hu hρ hρ' hl f hf) J)
  rw [coeff_sb_eq_finsum u hu, finsum_eq_sum_of_support_subset (s := insert J (finite_support_coeff_mul_prod_coeff_pow u hu f J).toFinset) _
    (fun I hI => by simpa using Or.inr hI)]
  refine (norm_sum_mul_eq_of_dominant_term _ _ _ _ (polyradius_prod_pow_pos₂ hρ' J).le hG0 J (Finset.mem_insert_self _ _) ?_ fun I _ hI => ?_).symm
  · rw [norm_mul_prod_mul_finsupp_prod_pow, ← hJ, finsupp_prod_pow_eq_prod_univ₃]
    congr 1
    exact Finset.prod_congr rfl fun i _ => norm_coeff_pow_self_mul_pow_eq (u i) (hu i) (hρ i) (hρ' i).le (hl i).2 (h i).2 (h i).1 _
  · by_cases hc : coeff I f = 0
    · rw [hc, zero_mul, norm_zero, zero_mul]
      exact hG0
    · obtain ⟨j, hj⟩ : ∃ j, J j ≠ I j := by
        by_contra h2
        exact hI (Finsupp.ext fun j => by
          by_contra h3
          exact h2 ⟨j, fun h4 => h3 h4.symm⟩)
      refine lt_of_lt_of_le ?_ (norm_coeff_mul_le_polyradiusGaussNorm hf I)
      rw [norm_mul_prod_mul_finsupp_prod_pow, finsupp_prod_pow_eq_prod_univ₃]
      exact mul_lt_mul_of_pos_left (prod_lt_prod_of_le_of_lt_at _ _
        (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg (hρ' i).le _)) (fun i => pow_pos (hρ i) _)
        (fun i => norm_coeff_pow_mul_pow_le (u i) (hρ i).le (hρ' i).le (hl i).2 (I i) (J i)) j
        (norm_coeff_pow_mul_pow_lt_of_ne (u j) (hu j) (hρ j) (hρ' j).le (hl j).2 (h j).2 (I j) (J j) hj)) (norm_pos_iff.2 hc)

theorem oneVariableSubstitution_holds (CC : Type) [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] (m : ℕ) :
    OneVariableSubstitution CC m := by
  intro u hu
  refine ⟨⟨oneVariableSubstRingHom u hu, sb_hom_apply_eq_sb u hu, fun c => ?_, fun i => ?_, fun i g => ?_⟩, kill_sb_comm u hu,
    fun ρ ρ' hρ hρ' hl f hf => ?_⟩
  · rw [sb_hom_apply_eq_sb]
    exact subst_C c
  · rw [sb_hom_apply_eq_sb]
    exact subst_X (hasSubst_oneVariableSeries u hu) i
  · rw [sb_hom_apply_eq_sb, sb_inV_eq_inV_subst u hu]
  · have h1 : polyradiusGaussNorm ρ' (sb u f) ≤ polyradiusGaussNorm ρ f := polyradiusGaussNorm_le_of_forall_le (polyradiusGaussNorm_nonneg _ _)
      (norm_coeff_sb_mul_prod_le hu hρ hρ' hl f (polyradiusGaussNorm_nonneg _ _) (norm_coeff_mul_le_polyradiusGaussNorm hf))
    exact ⟨isRestricted_seriesSubst hu hρ hρ' hl f hf, h1, fun h => le_antisymm h1 (gaussNorm_le_gaussNorm_sb hu hρ hρ' hl f hf h)⟩

end
end AbsoluteGrothendieck.DifferentialModuleFamily
