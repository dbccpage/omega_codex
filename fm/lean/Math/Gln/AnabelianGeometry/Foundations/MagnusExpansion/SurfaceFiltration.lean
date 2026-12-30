import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SeparatedSurjectiveStatements
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FiltrationProperties
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.DivisibleAbelianisation
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.GeneratorsRaiseFiltration
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceFiltrationSeparated
import Gln.AnabelianGeometry.Foundations.MagnusExpansion.SurfaceSurjectivity

namespace PadicSections
namespace MagnusFiltration

theorem s2Step_of (hm : SurfaceStepsMeetTrivial) (ho : AbelianizationSurjective) : SurfaceStepFiltration := by
  intro p _ hp5 g hg F _ _ x hF ab hc hab hx w hw
  have := hF.prop.grp
  refine ⟨fun n => ?_, fun n φ φ' h1 h1' h2 h2' =>
      SurfaceMagnusMaps.unique p x hF n φ φ' ⟨h1, h2⟩ ⟨h1', h2'⟩,
    fun m => ?_, SurfaceStepProperties.anti_step p hw x hF, fun m hm' => SurfaceStepProperties.top_step p hw x hF m hm',
    hm p hp5 g hg F x hF w hw, fun a b => SurfaceStepProperties.comm_step p hw x hF a b,
    ho p hp5 g hg F x hF ab hc hab hx,
    fun k hk f hy => DivisibleAbelianizationStep.mem_step_of_pow_dvd_abelianization hw x hF ab hc hab hx k hk f hy,
    fun Y _ y hspan φ hφ v hv m hmw f hf =>
      GeneratorRaisingSteps.raise hw x hF ab hc hab hx Y y hspan φ hφ v hv m hmw f hf⟩
  · exact SurfaceMagnusMaps.exists_good p hw x hF n
  · obtain ⟨h1, h2, h3⟩ := SurfaceStepProperties.props p hw x hF m
    exact ⟨h1, h2, h3, fun α hα f hf => CharacteristicSteps.char p hw x hF α hα m f hf⟩

theorem s2Step : SurfaceStepFiltration := s2Step_of s2Meet s2Onto

end MagnusFiltration
end PadicSections
