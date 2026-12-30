import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Basic

namespace PadicSections.GrothendieckTeichmullerTheory
namespace FreeProfiniteGroupLemmas
def FreeGroupResiduallyFinite : Prop := ∀ ι : Type, Function.Injective (Hat.of (G := FreeGroup ι))
end FreeProfiniteGroupLemmas
end PadicSections.GrothendieckTeichmullerTheory
