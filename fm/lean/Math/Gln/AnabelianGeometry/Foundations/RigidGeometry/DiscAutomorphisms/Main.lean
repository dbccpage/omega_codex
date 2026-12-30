import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Reduction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Main
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.PreservedSubrings
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SemilinearSubstitution.ActionOnSystems
noncomputable section
namespace PadicSections.G.LocalCurveModels
open PadicSections.G.SectionDatumSenTheory

theorem disc_automorphisms_of_substitution_on_terms (hL1 : L1) (hAx : AxLemma₄) (hN4 : N4) (hf : O6f) : O6 := disc_automorphisms_of_classes_of_terms hL1 hAx (substitution_on_classes_of hN4) hf

theorem U5_of_u (hL1 : L1) (hN4 : N4) (hu : U5u) : U5 := U5_of_parts (existsSemilinearSubstitution_isAwayFromConstantTerms hL1) substitution_preserves_subrings (U5s_of hN4) hu

end PadicSections.G.LocalCurveModels
