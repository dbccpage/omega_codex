import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.FamilySteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedLine.ResidueValues
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part18

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Polynomial IntermediateField
theorem family_proPGroup_holds : NormalClosedSubgroupCover := by
  intro p _ K Ω _ _ _ _ _ t _ _ _ ht _ f f0
  have cv : Cv K⟮t⟯ ∅ := FinitelyGeneratedFields.Cv_adjoin_of_transcendental t ht
  have y : aeval (AdjoinSimple.gen K t) f ≠ 0 := fun o => ht ⟨f, f0, by
    rw [← AdjoinSimple.algebraMap_gen K t, aeval_algebraMap_apply, o, map_zero]⟩
  refine ⟨normal_map_Nu _ _ _, ?_, _, ⟨cv.1, cv.2.1, cv.2.2.1, cv.2.2.2.1, (MarkedLine.rationalPointDecomposition_holds K Ω _ ∅ ⊤ cv).2.2 _ y⟩, ?_⟩
  · refine (isClosed_Ge K⟮t⟯).isClosedEmbedding_subtypeVal.isClosedMap _ ?_
    rw [MaxProPUnramifiedKernel, Subgroup.coe_sInf]
    exact isClosed_biInter fun U h => U.isClosed_of_isOpen h.2.1
  · refine congrArg (fun S : Set (Subgroup (Ge K⟮t⟯)) => (sInf S).map (Ge K⟮t⟯).subtype) (Set.ext fun U => and_congr_right' (and_congr_right' (and_congr_right' (forall₂_congr fun V v => imp_congr_left (not_congr ?_)))))
    exact (and_iff_right fun c => by exact v.2 _ (isAlgebraic_algebraMap c)).symm
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
