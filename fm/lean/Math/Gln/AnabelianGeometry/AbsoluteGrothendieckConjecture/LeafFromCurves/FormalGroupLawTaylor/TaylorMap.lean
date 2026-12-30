import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.FormalGroupLawTaylor.TaylorCoefficients

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.UltrametricPolydiscs
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G}

def groupLawTaylorFun (D : FormalLogarithmData S) (f : S.integralPowerSeries) : MvPowerSeries (Fin S.g) S.integralPowerSeries :=
  fun I => ⟨D.TranslateCoefficient I f, taylorCoeff_mem_integralPowerSeries D I f.2⟩

theorem map_DeF (D : FormalLogarithmData S) (f : S.integralPowerSeries) :
    MvPowerSeries.map S.integralPowerSeries.subtype (groupLawTaylorFun D f) = cur (subst D.FormalGroupLawOfLog (f : S.PS)) := by
  ext I : 1
  rw [coeff_map]
  rfl

theorem map_integralPowerSeries_subtype_injective {F F' : MvPowerSeries (Fin S.g) S.integralPowerSeries}
    (h : MvPowerSeries.map S.integralPowerSeries.subtype F = MvPowerSeries.map S.integralPowerSeries.subtype F') : F = F' := by
  ext I : 1
  apply Subtype.ext
  have := congrArg (coeff I) h
  rwa [coeff_map, coeff_map] at this

theorem sFl_one (D : FormalLogarithmData S) : subst D.FormalGroupLawOfLog (1 : S.PS) = 1 := by
  rw [← substAlgHom_apply (hasSubst_groupLaw D), map_one]

theorem sFl_zero (D : FormalLogarithmData S) : subst D.FormalGroupLawOfLog (0 : S.PS) = 0 := by
  rw [← substAlgHom_apply (hasSubst_groupLaw D), map_zero]

def groupLawTaylorHom (D : FormalLogarithmData S) : S.integralPowerSeries →+* MvPowerSeries (Fin S.g) S.integralPowerSeries where
  toFun := groupLawTaylorFun D
  map_one' := map_integralPowerSeries_subtype_injective (by
    rw [map_DeF, Subring.coe_one, sFl_one, currySeries_one, map_one])
  map_mul' f g := map_integralPowerSeries_subtype_injective (by
    rw [map_DeF, Subring.coe_mul, subst_mul (hasSubst_groupLaw D), currySeries_mul, map_mul, map_DeF,
      map_DeF])
  map_zero' := map_integralPowerSeries_subtype_injective (by
    rw [map_DeF, Subring.coe_zero, sFl_zero, map_zero, ← curryRingHom_apply, map_zero])
  map_add' f g := map_integralPowerSeries_subtype_injective (by
    rw [map_DeF, Subring.coe_add, subst_add (hasSubst_groupLaw D), currySeries_add, map_add, map_DeF,
      map_DeF])

theorem coeff_taylorMap_eq_taylorCoeff (D : FormalLogarithmData S) (f : S.integralPowerSeries) (I : Fin S.g →₀ ℕ) :
    ((coeff I (groupLawTaylorHom D f) : S.integralPowerSeries) : S.PS) = D.TranslateCoefficient I f := rfl

theorem taylorMapLaws_groupLawTaylorHom (D : FormalLogarithmData S) : taylorMapLaws S (groupLawTaylorHom D) where
  hzero f := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorMap_eq_taylorCoeff, curve_taylorCoeff_zero]
  hcoeff f I := by
    rw [coeff_taylorMap_eq_taylorCoeff, constantCoeff_taylorCoeff]
  hlin c f g _ hg I := by
    rw [coeff_taylorMap_eq_taylorCoeff, coeff_taylorMap_eq_taylorCoeff, hg, taylorCoeff_C_mul]

end

end AbsoluteGrothendieck.TiltCurvesLeaf
