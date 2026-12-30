import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.DimensionShifting
import Gln.Functoriality.SmallRank.HomologicalAlgebra.ArithmeticGroupCohomology.RestrictionLemmas
open CategoryTheory groupCohomology ArithmeticGroupCohomology.HochschildSerrePairMaps ArithmeticGroupCohomology.LevelDescentCohomology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArithmeticGroupCohomology

theorem levDesc : LevDesc := by
  intro S T Γ 𝒢 _ _ _ _ _ ι L L' a a' N _ _ h hnorm hfin hchi hop hcom
  haveI := hnorm
  haveI := hfin
  letI : Fintype (Delta L L') := Fintype.ofFinite _
  have D : Datum a a' := ⟨h, hchi, hop, hcom⟩
  have hC : ∀ i, IsControlledBy (coef a' N ι) (levelCochainRep N ι D i) := fun i => isControlledBy_ptRep _ _
  refine ⟨fun I n hI t ht x => ?_, fun 𝔪 q h𝔪 hq j hj => ?_, fun q hq => ?_, fun hU j => ?_⟩
  · exact shift_kill (chainE N ι D) I n (fun i j hj t ht x => smul_cohomology_eq_zero_of_isControlledBy (hC i) j t (hI j hj t ht) x) n le_rfl 0 t ht x
  · exact dies_groupCohomology_of_dimension_shift (chainE N ι D) 𝔪 h𝔪 q (fun i j hj => dies_groupCohomology_of_isControlledBy (hC i) 𝔪 j (hq j hj)) j hj 0
  · exact shift_fin (chainE N ι D) q (fun i j hj => finite_cohomology_of_isControlledBy (hC i) j (hq j hj)) q le_rfl 0
  · refine ⟨(levelInclusionRepMap N ι D).coh j, emb_inj N ι D hU.unit ?_ j⟩
    rw [IsUnit.unit_spec, Subgroup.index, Nat.card_eq_fintype_card]

end ArithmeticGroupCohomology
