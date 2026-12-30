import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.OpenImageStatement

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback

open AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.Stmt AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageBaseStatements
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : padicInertiaSubgroup p →* (padicRationalSpace p (d + 1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S}

def openImageBasisSubOne (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) : S.PS :=
  Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1

theorem single_one_mem_lat_zero (k : Fin S.h) : (Pi.single k 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro m
  rcases eq_or_ne m k with rfl | hm
  · simp
  · simp [hm]

theorem openImageBasisSubOne_const (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    constantCoeff (openImageBasisSubOne O Y i) = 0 := by
  unfold openImageBasisSubOne
  rw [map_sub, Y.unit_constantCoeff _ (single_one_mem_lat_zero _), map_one, sub_self]

theorem openImageBasisSubOne_int (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e))
    (I : Fin S.g →₀ ℕ) : ‖coeff I (openImageBasisSubOne O Y i)‖ ≤ 1 :=
  S.integralPowerSeries.sub_mem (Y.unit_integral _ (single_one_mem_lat_zero _)) S.integralPowerSeries.one_mem I

theorem hasSubst_openImageBasisSubOne (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) :
    HasSubst (openImageBasisSubOne O Y) :=
  hasSubst_of_constantCoeff_zero (openImageBasisSubOne_const O Y)

theorem openImagePadicComplexPullback_eq_subst (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y f = subst (openImageBasisSubOne O Y) (MvPowerSeries.map O.io f) := rfl

def openImagePullbackRingHom (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) : padicComplexPowerSeries p (d + 1 + e) →+* S.PS :=
  (substAlgHom (R := Cp) (hasSubst_openImageBasisSubOne O Y)).toRingHom.comp (MvPowerSeries.map O.io)

theorem openImagePullbackRingHom_apply (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePullbackRingHom O Y f = openImagePadicComplexPullback O Y f := by
  simp [openImagePullbackRingHom, openImagePadicComplexPullback_eq_subst, coe_substAlgHom]

theorem openImagePadicComplexPullback_add (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y (f + g) = openImagePadicComplexPullback O Y f + openImagePadicComplexPullback O Y g := by
  simp only [← openImagePullbackRingHom_apply, map_add]

theorem openImagePadicComplexPullback_mul (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y (f * g) = openImagePadicComplexPullback O Y f * openImagePadicComplexPullback O Y g := by
  simp only [← openImagePullbackRingHom_apply, map_mul]

theorem openImagePadicComplexPullback_sub (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    openImagePadicComplexPullback O Y (f - g) = openImagePadicComplexPullback O Y f - openImagePadicComplexPullback O Y g := by
  simp only [← openImagePullbackRingHom_apply, map_sub]

theorem openImagePadicComplexPullback_one (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) :
    openImagePadicComplexPullback O Y 1 = 1 := by
  simp only [← openImagePullbackRingHom_apply, map_one]

theorem openImagePadicComplexPullback_C (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (a : ℂ_[p]) :
    openImagePadicComplexPullback O Y (C a) = C (O.io a) := by
  rw [openImagePadicComplexPullback_eq_subst, MvPowerSeries.map_C, subst_C]

theorem openImagePadicComplexPullback_X (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    openImagePadicComplexPullback O Y (X i) = openImageBasisSubOne O Y i := by
  rw [openImagePadicComplexPullback_eq_subst, MvPowerSeries.map_X, subst_X (hasSubst_openImageBasisSubOne O Y)]

theorem openImagePadicIntPullback_eq_complexPullback (O : liesOverOpenImage d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    openImagePadicIntPullback O Y f = openImagePadicComplexPullback O Y (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  rw [openImagePadicComplexPullback_eq_subst]
  unfold openImagePadicIntPullback
  congr 1
  ext I
  simp [MvPowerSeries.coeff_map, O.ι_eq]


end

end AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback
