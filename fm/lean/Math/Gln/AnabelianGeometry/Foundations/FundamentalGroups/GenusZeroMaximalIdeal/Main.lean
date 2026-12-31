import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroMaximalIdeal.GeneratorPermutation

namespace PadicSections
namespace G
namespace GenusZeroMaximalIdealLemmas
namespace In

open PadicSections.G.HE

variable {K : Type} [Field K] (I : In K)

theorem exists_isMaximal_framedPlacesDatum (p l : ℕ) (Km : ℕ → IntermediateField K (Cl K)) (hU : I.PlacesUnbounded) (h2 : I.O2)
    (h3 : I.O3) (h4 : I.O4 l) (hc : I.Consts p) (hk : I.IsFixingGaloisTower l Km)
    (hcount : ∀ h : I.mm.IsMaximal, I.OCount h) :
    ∃ h : I.mm.IsMaximal, I.FramedPlacesDatum p l Km h :=
  I.block p l Km hU h2 h3 h4 hc hk hcount (I.o6_holds p l)

end In
end GenusZeroMaximalIdealLemmas
end G
end PadicSections
