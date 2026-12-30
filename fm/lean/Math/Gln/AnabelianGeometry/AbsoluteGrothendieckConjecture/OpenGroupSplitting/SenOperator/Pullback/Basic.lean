import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.OpenAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.SenOperator.Pullback.Statement

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.O

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

def basisElementSubOne₂ (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) : S.PS :=
  Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1

theorem basisElementSubOne₂_const (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    constantCoeff (basisElementSubOne₂ O Y i) = 0 := by
  unfold basisElementSubOne₂
  rw [map_sub, Y.unit_constantCoeff _ (single_one_mem_lat_zero _), map_one, sub_self]

theorem basisElementSubOne₂_int (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e))
    (I : Fin S.g →₀ ℕ) : ‖coeff I (basisElementSubOne₂ O Y i)‖ ≤ 1 :=
  S.integralPowerSeries.sub_mem (Y.unit_integral _ (single_one_mem_lat_zero _)) S.integralPowerSeries.one_mem I

theorem hasSubst_basisElementSubOne (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) :
    HasSubst (basisElementSubOne₂ O Y) :=
  hasSubst_of_constantCoeff_zero (basisElementSubOne₂_const O Y)

theorem iwasawaPullbackCp_eq_subst_map (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    iwasawaPullbackCp O Y f = subst (basisElementSubOne₂ O Y) (MvPowerSeries.map O.io f) := rfl

def leafPullbackRingHom₂ (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) : padicComplexPowerSeries p (d + 1 + e) →+* S.PS :=
  (substAlgHom (R := Cp) (hasSubst_basisElementSubOne O Y)).toRingHom.comp (MvPowerSeries.map O.io)

theorem leafPullbackRingHom₂_apply (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackRingHom₂ O Y f = iwasawaPullbackCp O Y f := by
  simp [leafPullbackRingHom₂, iwasawaPullbackCp_eq_subst_map, coe_substAlgHom]

theorem iwasawaPullbackCp_add (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    iwasawaPullbackCp O Y (f + g) = iwasawaPullbackCp O Y f + iwasawaPullbackCp O Y g := by
  simp only [← leafPullbackRingHom₂_apply, map_add]

theorem iwasawaPullbackCp_mul (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    iwasawaPullbackCp O Y (f * g) = iwasawaPullbackCp O Y f * iwasawaPullbackCp O Y g := by
  simp only [← leafPullbackRingHom₂_apply, map_mul]

theorem iwasawaPullbackCp_C (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (a : ℂ_[p]) :
    iwasawaPullbackCp O Y (C a) = C (O.io a) := by
  rw [iwasawaPullbackCp_eq_subst_map, MvPowerSeries.map_C, subst_C]

theorem iwasawaPullbackCp_X (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    iwasawaPullbackCp O Y (X i) = basisElementSubOne₂ O Y i := by
  rw [iwasawaPullbackCp_eq_subst_map, MvPowerSeries.map_X, subst_X (hasSubst_basisElementSubOne O Y)]

theorem iwasawaPullback_eq_iwasawaPullbackCp_map (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    iwasawaPullback O Y f = iwasawaPullbackCp O Y (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  rw [iwasawaPullbackCp_eq_subst_map]
  unfold iwasawaPullback
  congr 1
  ext I
  simp [MvPowerSeries.coeff_map, O.ι_eq]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.O
