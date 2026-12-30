import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.LogarithmBound
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Analytic.Stability
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.AbelianCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.SymplecticSimilitudes
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.WordEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.WordMatrix
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.RegularRepresentation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.DerivationCriterion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.MatrixActionOnHomomorphisms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.TensorAlgebraPairing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.AdjointAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.AugmentationIdealPowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.TopDegreeAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.GradedSubalgebras
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.SymmetricProduct
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Symplectic.Substitution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Orthogonality
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Scaling
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.WeightReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.CentraliserReduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.LeadingTerms.Derivations
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Genericity.Surjectivity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CocycleClause.Antisymmetry
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.BilinearCommutator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceGroups.UnitAutomorphism

namespace ProPGrothendieck.SurfaceGroupOuterActions
open A
theorem sp_holds₃ : HandleSymplecticLieAlgebra := fun _ _ _ _ s => ⟨infinitesimalTransvection_sq_zero_and_symplectic s, mem_span_transvection_and_mem_span_lie s, fun N h B b => symplectic_mem_of_ne_zero_mem_lie_stable (fun v => (infinitesimalTransvection_sq_zero_and_symplectic s v).1) (fun M m => (mem_span_transvection_and_mem_span_lie s M m).1) N h B b,
  fun N h h' m o B b => exists_even_symplectic_mem_of_not_scalar (fun v => (infinitesimalTransvection_sq_zero_and_symplectic s v).1) (fun M m => (mem_span_transvection_and_mem_span_lie s M m).1) (fun M m => (mem_span_transvection_and_mem_span_lie s M m).2) N h h' m o B b⟩
theorem an_holds₂ : LogarithmConvergenceBounds := logarithm_bounds_of_parts (a1_main padicCharacterCoordinates_holds) a2_main
theorem li_of_an (an : LogarithmConvergenceBounds) : WordsAreLogarithmCombinations := words_logarithm_combinations_of_bounds an (k0_of an)
theorem rp_of_an (an : LogarithmConvergenceBounds) : FamiliesDerivationsFromGenerators := families_from_generators_of_bounds an r1_main
theorem wordGrading_of (an : LogarithmConvergenceBounds) (_ : WordsAreLogarithmCombinations) : WordGrading := gr_of (A.groupAlgebraDegreeOneProjector_of an (k0_of an) padicCharacterCoordinates_holds (actionBySymplecticSimilitudes_of_characterCoordinates padicCharacterCoordinates_holds) sp_holds₃) (projectorActionOnWords_of an (k0_of an))
  (gc_main an (gradedRingOneRelation_of_of an (rp_of_an an)) fun _ _ X c => let ⟨d, h⟩ := exists_arc_detecting_surfaceRelationIdeal (rp_of_an an) X c; ⟨Fin d, _, _, h⟩)
theorem ns_of_an_of_rp_of_gr (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (gr : WordGrading) : NonScalarLeadingTerm := nonScalarLeadingTerm_of_noProjectiveDeformation an rp gr (k0_of an) padicCharacterCoordinates_holds (noProjectiveDeformation_of_hypothesis sp_holds₃)
theorem repDeformation_n1 (an : LogarithmConvergenceBounds) (rp : FamiliesDerivationsFromGenerators) (gr : WordGrading) (ns : NonScalarLeadingTerm) : N1 :=
  have fm := gradedRingOneRelation_of_of an rp
  have sk := sk_of an (k0_of an) fm (actionBySymplecticSimilitudes_of_characterCoordinates padicCharacterCoordinates_holds)
  n1_of sk gr sp_holds₃ (nonscalarOffHandleTermExists_of_nonScalarLeadingTerm sk fm gr (sz_main sp_holds₃) ns) (evenSymplecticOffHandleTerm_of_wordGrading sk fm gr)
theorem repDeformation_co (gr : WordGrading) (n1 : N1) : GoodPointsDenseInCone := co_of c1_main c2_main (c3_main gr n1 (sz_main sp_holds₃) sp_holds₃)
theorem me_holds₂ : FrattiniTrivialActionExists := frattiniTrivialActionExists_of_similitudesLift padicCharacterCoordinates_holds (similitudesLift_of_padicCharacterCoordinates padicCharacterCoordinates_holds)
end ProPGrothendieck.SurfaceGroupOuterActions
