import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.Statements.Defs

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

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

def leafBasisSubOne (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) : S.PS :=
  Y.ua (Pi.single (Fin.cast O.hh.symm i) 1) - 1

theorem pi_single_one_mem_lat_zero (k : Fin S.h) : (Pi.single k 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro m
  rcases eq_or_ne m k with rfl | hm
  · simp
  · simp [hm]

theorem leafBasisSubOne_const (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    constantCoeff (leafBasisSubOne O Y i) = 0 := by
  unfold leafBasisSubOne
  rw [map_sub, Y.unit_constantCoeff _ (pi_single_one_mem_lat_zero _), map_one, sub_self]

theorem leafBasisSubOne_int (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e))
    (I : Fin S.g →₀ ℕ) : ‖coeff I (leafBasisSubOne O Y i)‖ ≤ 1 :=
  S.integralPowerSeries.sub_mem (Y.unit_integral _ (pi_single_one_mem_lat_zero _)) S.integralPowerSeries.one_mem I

theorem hasSubst_leafBasisSubOne (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) :
    HasSubst (leafBasisSubOne O Y) :=
  hasSubst_of_constantCoeff_zero (leafBasisSubOne_const O Y)

theorem pullC_eq (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackCp O Y f = subst (leafBasisSubOne O Y) (MvPowerSeries.map O.io f) := rfl

def leafPullbackRingHom (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) : padicComplexPowerSeries p (d + 1 + e) →+* S.PS :=
  (substAlgHom (R := Cp) (hasSubst_leafBasisSubOne O Y)).toRingHom.comp (MvPowerSeries.map O.io)

theorem leafPullbackRingHom_apply (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackRingHom O Y f = leafPullbackCp O Y f := by
  simp [leafPullbackRingHom, pullC_eq, coe_substAlgHom]

theorem pullC_add (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackCp O Y (f + g) = leafPullbackCp O Y f + leafPullbackCp O Y g := by
  simp only [← leafPullbackRingHom_apply, map_add]

theorem pullC_mul (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackCp O Y (f * g) = leafPullbackCp O Y f * leafPullbackCp O Y g := by
  simp only [← leafPullbackRingHom_apply, map_mul]

theorem pullC_sub (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f g : padicComplexPowerSeries p (d + 1 + e)) :
    leafPullbackCp O Y (f - g) = leafPullbackCp O Y f - leafPullbackCp O Y g := by
  simp only [← leafPullbackRingHom_apply, map_sub]

theorem pullC_one (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) :
    leafPullbackCp O Y 1 = 1 := by
  simp only [← leafPullbackRingHom_apply, map_one]

theorem pullC_C (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (a : ℂ_[p]) :
    leafPullbackCp O Y (C a) = C (O.io a) := by
  rw [pullC_eq, MvPowerSeries.map_C, subst_C]

theorem pullC_X (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (i : Fin (d + 1 + e)) :
    leafPullbackCp O Y (X i) = leafBasisSubOne O Y i := by
  rw [pullC_eq, MvPowerSeries.map_X, subst_X (hasSubst_leafBasisSubOne O Y)]

theorem leafPullback_eq_leafPullbackCp_map (O : baseLyingOverHodgeTateDatum d e act c up S) (Y : leafFunctionData S L) (f : padicIntMvPowerSeries p (d + 1 + e)) :
    leafPullback₂ O Y f = leafPullbackCp O Y (MvPowerSeries.map (rankOneBaseCp p).ι f) := by
  rw [pullC_eq]
  unfold leafPullback₂
  congr 1
  ext I
  simp [MvPowerSeries.coeff_map, O.ι_eq]


end

end AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃
