import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.GaussSums.ExtensionStatement
import Gln.AnabelianGeometry.Foundations.LFunctions.PlacesAbove.PlaceBelow

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem every_place_liesOver_place : EveryPlaceLiesOverPlace := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi hEnv N _ hNo hNi _ hlN C hC η M ch hH ka' _ hK' r
    hcard hfin j pi' hpi' g' K0' om' ψ' hEnv' hg hcnt M' ch' hOK
  exact existsPlaceBelow_holds l p hp hlp ka K hEnv.1 N hNo hNi hlN C hC η ka' hK' r hcard hfin j

end FunctionFieldLFunctionRoots
end G
end PadicSections
