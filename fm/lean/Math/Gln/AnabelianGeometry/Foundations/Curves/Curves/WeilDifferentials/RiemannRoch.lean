import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsBasic
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsOnePlace
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RepartitionsMonotone
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.OneStepUp
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Dimension
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.MultiplicationByFunctions
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.FieldAction
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.DegreeBound
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RankOne
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.LargestDivisor
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Duality
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.Degree
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.ClassicalTheorems
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

universe u

namespace PadicSections
namespace K

theorem weilDifferentialDimension_holds : WeilDifferentialDimension.{u} := weilDifferential_dimension repartition_mem_some_bound repartitionSpace_sup (weilDifferential_step_dichotomy repartitionSpace_add_place)

theorem weilDifferentialRankOne_holds : WeilDifferentialsProportional.{u} := weilDifferential_rank_one weilDifferentialDimension_holds weilDifferential_smul_mem

theorem weilDifferentialHasDivisor_holds : WeilDifferentialHasDivisor.{u} :=
  weilDifferential_has_divisor repartitionSpace_sup (weilDifferential_deg_le weilDifferentialDimension_holds weilDifferential_smul_mem functional_action_module)

theorem weilDifferentialSerreDuality_holds : WeilDifferentialSerreDuality.{u} := weilDifferential_serre_duality weilDifferential_smul_mem functional_action_module weilDifferentialRankOne_holds

theorem existsNonzeroWeilDifferential_holds : ExistsNonzeroWeilDifferential.{u} := exists_nonzero_weilDifferential weilDifferentialDimension_holds

theorem riemannRoch_of_base_facts (hB : V.CurveBasicProperties.{u}) : V.RiemannRochAlgClosed.{u} := by
  intro k F _ _ _ _ hF g hg
  obtain ⟨-, h1, h2, h3', h4, h5, -⟩ := hB k F hF
  have hb : FunctionFieldBasicFacts k F := ⟨h1, h2, h3', h4, h5⟩
  obtain ⟨D₁, ω, hω, hω0⟩ := existsNonzeroWeilDifferential_holds k F hb g hg
  obtain ⟨K, hK⟩ := weilDifferentialHasDivisor_holds k F hb g hg ω D₁ hω hω0
  refine ⟨K, fun D => ?_⟩
  obtain ⟨hfin, hdim⟩ := weilDifferentialDimension_holds k F hb g hg D
  rw [← weilDifferentialSerreDuality_holds k F hb g hg ω K hω0 hK D hfin]
  omega

theorem riemannRoch_by_repartitions : V.RiemannRochAlgClosed.{0} := riemannRoch_of_base_facts V.CBaseT_base

end K
end PadicSections
