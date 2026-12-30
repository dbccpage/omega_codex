import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.FormsResiduesStatements
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.AlgebraicallyClosed
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.Existence
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.FunctionWithVanishing
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.LocalRegularity
import Gln.AnabelianGeometry.Foundations.Curves.Curves.TraceOfForms.ResidueTrace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.Residues.ResidueTheorem
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.DivisorOfForm
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.CanonicalClass
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.GlobalSections
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannHurwitz.CyclicCoverGenus
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Forms

namespace PadicSections
namespace V

theorem forms_and_residues_facts : FormsResiduesFactsAlgClosed ∧ CurveTheoremsFiniteClosure :=
  formsResiduesFacts_algClosed_and_finiteClosure CBaseT_base PadicSections.K.riemannRoch_algClosed laurent_expansion_of_base_facts residue_maps_of_expansion exists_vanishing_function_of_riemannRoch local_trace_regular_of_laurent_expansion
    traceResidueOfLaurentExpansion_holds residueSumOfTraceLemmas_holds formDivisorOfResidueMaps_holds canonicalRiemannRochOfResidues_holds holomorphic_forms_dim_of_base_facts hurwitz_cyclic_cover_of_riemannRoch

theorem riemannRoch_form_divisor : RiemannRochCanonical₂.{0} := forms_and_residues_facts.1.1

theorem holomorphicForms_dim_eq_genus_algClosed : HolomorphicFormsDimEqGenus.{0} := forms_and_residues_facts.1.2.1

theorem residueTheorem_algClosed : ResidueTheoremAlgClosed₂.{0} := forms_and_residues_facts.1.2.2.1

theorem exists_residue_maps : ResidueMapExists₂ := forms_and_residues_facts.1.2.2.2.1

theorem sum_residues_eq_zero : ResidueTheoremSum := forms_and_residues_facts.1.2.2.2.2.1

theorem exists_form_divisor : NonzeroFormHasDivisor := forms_and_residues_facts.1.2.2.2.2.2.1

theorem hurwitz_cyclic_cover : HurwitzCyclicCover := forms_and_residues_facts.1.2.2.2.2.2.2

theorem riemannRochCanonicalFiniteClosure_holds : RiemannRochCanonicalFiniteClosure := forms_and_residues_facts.2.1

theorem holomorphicForms_dim_finiteClosure : HolomorphicFormsDimFiniteClosure₂ := forms_and_residues_facts.2.2.1

theorem sum_residues_eq_zero_algebraic_finite : ResidueSumZeroFiniteClosure := forms_and_residues_facts.2.2.2.2.2.1

theorem riemannRoch_form_divisor_algebraic_finite_of_base : RiemannRochCanonicalFiniteClosureOfBase := fun _ _ => riemannRochCanonicalFiniteClosure_holds

theorem residueMapExistsOfBaseFacts_holds : ResidueMapExistsOfBaseFacts := fun _ => exists_residue_maps

theorem riemannRochForFormsAlgClosed_holds : Y.RiemannRochSerreDualityFormsAlgClosed.{0} := holomorphic_forms_of_riemannRoch CBaseT_base riemannRoch_form_divisor

end V
end PadicSections
