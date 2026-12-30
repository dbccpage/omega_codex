import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Derivation

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RestrictionMapIdentities MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem actX_const (σ : G) (i : Fin S.g) : constantCoeff (multLeafActVar S hgh σ i) = 0 := by
  rw [multLeafActVar, map_sub, constantCoeff_multLeafGroupElement, map_one, sub_self]

theorem hasSubst_actX (σ : G) : HasSubst (multLeafActVar S hgh σ) :=
  hasSubst_of_constantCoeff_zero (actX_const S hgh σ)

def multLeafActRingHom (σ : G) : S.PS →+* S.PS :=
  (substAlgHom (hasSubst_actX S hgh σ)).toRingHom.comp (powerSeriesCoeffAction S σ)

theorem multLeafAct_eq_seriesActionRingHom (σ : G) (f : S.PS) : multLeafAct S hgh σ f = multLeafActRingHom S hgh σ f := by
  rw [multLeafActRingHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  rfl

theorem map_log1 (σ : G) :
    MvPowerSeries.map (MulSemiringAction.toRingHom G Cp σ) (mulFormalLog (Cp := Cp)) = mulFormalLog := by
  ext I
  rw [coeff_map, mulFormalLog_coeff]
  split_ifs <;> simp [map_div₀]

theorem mapS_log (σ : G) (i : Fin S.g) : powerSeriesCoeffAction S σ (logOnePlusVar S i) = logOnePlusVar S i := by
  rw [powerSeriesCoeffAction, logOnePlusVar, map_subst (hasSubst_Xi S i), map_log1]
  simp only [map_X]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
