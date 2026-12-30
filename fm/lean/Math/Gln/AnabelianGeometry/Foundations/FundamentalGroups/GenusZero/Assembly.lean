import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZero.LastMarkedElement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.FiniteResidueField
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.OffFinitePlaces

namespace PadicSections
namespace G

theorem nf0Each_of_leaves (hs : MatchExtensionOfRigidityUnit) (hw : MarkedProLActionRigidity) (ht : TypeZeroMarkedProperties) (ht2 : LastMarkedUnitValue)
    (hd : Nf0DenL) (hg : Nf0GenL) : Nf0Each :=
  nf0Each_of (hs hw ht ht2) nrm_holds₄ hd hg

theorem nf0Core_of_leaves (hs : MatchExtensionOfRigidityUnit) (hw : MarkedProLActionRigidity) (ht : TypeZeroMarkedProperties) (ht2 : LastMarkedUnitValue)
    (hd : Nf0DenL) (hg : Nf0GenL) : Nf0Core :=
  nf0Core_of_each (nf0Each_of_leaves hs hw ht ht2 hd hg) offFinitePlaces_holds

end G
end PadicSections
