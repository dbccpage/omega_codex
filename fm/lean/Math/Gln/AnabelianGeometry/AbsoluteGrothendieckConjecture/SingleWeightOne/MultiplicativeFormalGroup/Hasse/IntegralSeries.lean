import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Hasse.Units
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness MvPowerSeries Finset

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem mvHasseDerivCommRing_int (I : Fin S.g →₀ ℕ) {f : S.PS} (hf : f ∈ S.integralPowerSeries) : mvHasseDerivCommRing I f ∈ S.integralPowerSeries := by
  intro J
  rw [coeff_hs, norm_mul, norm_prod]
  refine mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    (fun k _ => IsUltrametricDist.norm_natCast_le_one Cp _)) (norm_nonneg _) (hf _)

theorem onePlusXPow_int (I : Fin S.g →₀ ℕ) : (onePlusXPow I : S.PS) ∈ S.integralPowerSeries :=
  Subring.prod_mem _ fun i _ => Subring.pow_mem _ (Subring.add_mem _ (Subring.one_mem _) (X_mem_integralPowerSeries₃ S i)) _

theorem invariantHasseDeriv_int (I : Fin S.g →₀ ℕ) {f : S.PS} (hf : f ∈ S.integralPowerSeries) : invariantHasseDeriv I f ∈ S.integralPowerSeries :=
  Subring.mul_mem _ (onePlusXPow_int S I) (mvHasseDerivCommRing_int S I hf)

def integralMulTaylorFun (f : S.integralPowerSeries) : MvPowerSeries (Fin S.g) S.integralPowerSeries :=
  fun I => ⟨invariantHasseDeriv I (f : S.PS), invariantHasseDeriv_int S I f.2⟩

theorem map_subtype_integralMulTaylorFun (f : S.integralPowerSeries) :
    MvPowerSeries.map S.integralPowerSeries.subtype (integralMulTaylorFun S f) = mulTaylorRingHom (f : S.PS) := by
  ext I : 1
  rw [coeff_map, coeff_mulTaylorRingHom]
  rfl

theorem eq_of_map_integralPowerSeries_subtype_eq {F G : MvPowerSeries (Fin S.g) S.integralPowerSeries}
    (h : MvPowerSeries.map S.integralPowerSeries.subtype F = MvPowerSeries.map S.integralPowerSeries.subtype G) : F = G := by
  ext I : 1
  apply Subtype.ext
  have := congrArg (coeff I) h
  rwa [coeff_map, coeff_map] at this

def integralMulTaylorHom : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries where
  toFun := integralMulTaylorFun S
  map_one' := eq_of_map_integralPowerSeries_subtype_eq S (by rw [map_subtype_integralMulTaylorFun, Subring.coe_one, map_one, map_one])
  map_mul' f g := eq_of_map_integralPowerSeries_subtype_eq S (by
    rw [map_subtype_integralMulTaylorFun, Subring.coe_mul, map_mul, map_mul, map_subtype_integralMulTaylorFun, map_subtype_integralMulTaylorFun])
  map_zero' := eq_of_map_integralPowerSeries_subtype_eq S (by rw [map_subtype_integralMulTaylorFun, Subring.coe_zero, map_zero, map_zero])
  map_add' f g := eq_of_map_integralPowerSeries_subtype_eq S (by
    rw [map_subtype_integralMulTaylorFun, Subring.coe_add, map_add, map_add, map_subtype_integralMulTaylorFun, map_subtype_integralMulTaylorFun])

theorem coe_coeff_integralMulTaylorHom (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ) :
    ((coeff I (integralMulTaylorHom S f) : S.integralPowerSeries) : S.PS) = invariantHasseDeriv I (f : S.PS) := rfl

theorem integral_mul_taylor_laws : taylorMapLaws S (integralMulTaylorHom S) where
  hzero f := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coe_coeff_integralMulTaylorHom, invariantHasseDeriv_zero]
  hcoeff f I := by
    rw [coe_coeff_integralMulTaylorHom, constantCoeff_invariantHasseDeriv]
  hlin c f g _ hg I := by
    rw [coe_coeff_integralMulTaylorHom, coe_coeff_integralMulTaylorHom, hg, invariantHasseDeriv_C_mul]

theorem dprime_comm (f : S.PS) (I : Fin S.g →₀ ℕ) :
    invariantHasseDeriv I (vectorFieldDerivation (multLeafNormalizedCoeff S hgh) f) = vectorFieldDerivation (multLeafNormalizedCoeff S hgh) (invariantHasseDeriv I f) := by
  rw [AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.dprime_apply, invariantHasseDeriv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [multLeafNormalizedCoeff, powerSeriesPartialDeriv]
  rw [mul_assoc, invariantHasseDeriv_C_mul, invariantHasseDeriv_theta, mul_assoc]

theorem integralMulTaylorHom_thm : groupLawTaylorExists S hgh := fun _ =>
  ⟨integralMulTaylorHom S, integral_mul_taylor_laws S, fun f I => rfl,
    fun f hf I => by
      rw [coe_coeff_integralMulTaylorHom, coe_coeff_integralMulTaylorHom]
      exact dprime_comm S hgh (f : S.PS) I,
    fun a _ h I => by
      rw [coe_coeff_integralMulTaylorHom]
      exact invariantHasseDeriv_multLeafGroupElement S hgh a I⟩

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
