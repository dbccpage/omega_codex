import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.PowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Operators

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

section Gen

variable {p : ℕ} [Fact p.Prime]

theorem gaussNorm_map_le_max_inv_pow {h k : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ∈ padicSeriesMaximalIdeal p h ^ k) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    polyradiusGaussNorm (fun _ : Fin h => r) (MvPowerSeries.map (rankOneBaseCp p).ι f) ≤ (max r (p : ℝ)⁻¹) ^ k := by
  have hf' := AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.maxIdeal_pow_le_maxIdealPowBoundIdeal p h k hf
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  set ρ := max r (p : ℝ)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := le_max_of_le_left hr0
  have hρ1 : ρ ≤ 1 := max_le hr1 (inv_le_one_of_one_le₀ hp1)
  unfold polyradiusGaussNorm MvPowerSeries.gaussNorm
  refine ciSup_le fun I => ?_
  rw [AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.finsupp_prod_const_pow_eq_pow_degree r I]
  simp only [MvPowerSeries.coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  have h1 : ‖coeff I f‖ ≤ ρ ^ (k - I.degree) := by
    have hJb : ‖coeff I f‖ ≤ (p : ℝ) ^ (-((k - I.degree : ℕ) : ℤ)) := hf' I
    rw [zpow_neg, zpow_natCast, ← inv_pow] at hJb
    exact hJb.trans (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
  have h2 : r ^ I.degree ≤ ρ ^ I.degree := pow_le_pow_left₀ hr0 (le_max_left _ _) _
  calc ‖coeff I f‖ * r ^ I.degree ≤ ρ ^ (k - I.degree) * ρ ^ I.degree :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = ρ ^ (k - I.degree + I.degree) := (pow_add _ _ _).symm
    _ ≤ ρ ^ k := pow_le_pow_of_le_one hρ0 hρ1 (by omega)

theorem tendsto_finsupp_degree_cofinite_atTop {h : ℕ} :
    Tendsto (fun t : Fin h →₀ ℕ => t.degree) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  refine Filter.Tendsto.cofinite_of_finite_preimage_singleton fun n => ?_
  refine Set.Finite.subset (Set.Finite.pi' (ι := Fin h) (t := fun _ => Set.Iic n)
    (fun _ => Set.finite_Iic n) |>.image (fun v => Finsupp.equivFunOnFinite.symm v)) ?_
  intro t ht
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at ht
  refine ⟨fun i => t i, fun i => ?_, by simp⟩
  simp only [Set.mem_Iic]
  rw [← ht]
  exact Finsupp.le_degree i t

theorem map_padicInt_mem_tateAlgebraEqualRadius {h : ℕ} (f : padicIntMvPowerSeries p h) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    MvPowerSeries.map (rankOneBaseCp p).ι f ∈ tateAlgebraEqualRadius ℂ_[p] h r := by
  show MvPowerSeries.IsRestricted _ _
  unfold MvPowerSeries.IsRestricted
  have hlim : Tendsto (fun t : Fin h →₀ ℕ => r ^ t.degree) cofinite (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp tendsto_finsupp_degree_cofinite_atTop
  simp only [AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly.finsupp_prod_const_pow_eq_pow_degree]
  refine squeeze_zero (fun t => by positivity) (fun t => ?_) hlim
  simp only [MvPowerSeries.coeff_map, AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.iota_norm]
  exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one _)

end Gen

section Leaf

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

def openImagePadicIntPullbackHom (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) : padicIntMvPowerSeries p (d + 1 + e) →+* S.PS :=
  (openImagePullbackRingHom O Y).comp (MvPowerSeries.map (rankOneBaseCp p).ι)

theorem openImagePadicIntPullbackHom_apply (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    openImagePadicIntPullbackHom O Y f = openImagePadicIntPullback O Y f := by
  rw [openImagePadicIntPullback_eq_complexPullback, ← openImagePullbackRingHom_apply]
  rfl

theorem openImagePadicIntPullback_eq_coe_hom (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) :
    openImagePadicIntPullback O Y = ⇑(openImagePadicIntPullbackHom O Y) :=
  funext fun f => (openImagePadicIntPullbackHom_apply O Y f).symm

end Leaf

theorem openImagePulledCocycleIntegral_holds : openImagePulledCocycleIntegral := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U _ σ _ i j
  rw [Matrix.map_apply]
  exact openImagePadicIntPullback_mem_integralPowerSeries O Y _

theorem openImage_pulled_cocycle_one : openImagePulledCocycleAtOne := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U hGD
  rw [map_one, hGD.2.1, openImagePadicIntPullback_eq_coe_hom]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem openImagePulledCocycleMul_holds : openImagePulledCocycleMul := by
  intro p _ _ d e act c up F S O L Y hHT _ _ R H0 U hGD σ hσ τ hτ
  have hσ' : O.res σ ∈ H0 := hσ
  have hτ' : O.res τ ∈ H0 := hτ
  rw [map_mul, hGD.2.2.1 _ hσ' _ hτ', openImagePadicIntPullback_eq_coe_hom, Matrix.map_mul]
  congr 1
  ext i j
  simp only [Matrix.map_apply]
  rw [openImagePadicIntPullbackHom_apply, openImagePadicIntPullbackHom_apply, act_openImagePadicIntPullback hHT O Y σ]

theorem openImagePulledCocycleContinuous_holds : openImagePulledCocycleContinuous := by
  intro p _ _ d e act c up F S O L Y _ _ _ R H0 U hGD r hr ε hε
  have hr0 : 0 < r :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) hr.1
  have hr1 : r < 1 := hr.2.1
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hρ1 : max r (p : ℝ)⁻¹ < 1 := max_lt hr1 (inv_lt_one_of_one_lt₀ hp1)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hρ1
  have hcont := hGD.2.2.2.1 k
  have ht : Tendsto O.res (𝓝 1) (𝓝 1) := by
    have := O.res_cont.tendsto 1
    rwa [map_one] at this
  filter_upwards [ht.eventually hcont] with σ hσ hσH i j
  have hmem := hσ hσH i j
  have e1 : (U (O.res σ)).map (openImagePadicIntPullback O Y) i j - (1 : Matrix (Fin R) (Fin R) S.PS) i j =
      openImagePadicIntPullback O Y (U (O.res σ) i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) i j) := by
    rw [Matrix.map_apply, ← openImagePadicIntPullbackHom_apply, ← openImagePadicIntPullbackHom_apply, map_sub]
    congr 1
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · exact (map_one _).symm
    · exact (map_zero _).symm
  rw [e1, openImagePadicIntPullback_eq_complexPullback]
  have htate := map_padicInt_mem_tateAlgebraEqualRadius (U (O.res σ) i j - (1 : Matrix (Fin R) (Fin R) (padicIntMvPowerSeries p (d + 1 + e))) i j)
    hr0.le hr1
  refine ((openImagePadicComplexPullback_mem_and_gaussNorm_le O Y hr htate).2).trans ?_
  exact (gaussNorm_map_le_max_inv_pow hmem hr0.le hr1.le).trans hk.le

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
