import Mathlib
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.ResidueCharacteristicsStatement
import Gln.AnabelianGeometry.Foundations.NumberFields.FrobeniusDensity.Lemmas

noncomputable section

namespace PadicSections
namespace G

theorem residueCharacteristics_holds : Nf0DfChr := by
  intro K _ _ T hT
  refine (hT.biUnion (t := fun v => {l : ℕ | l.Prime ∧ v.valuation (l : K) < 1})
    (fun v _ => Set.Subsingleton.finite (fun p hp q hq =>
      Nf0DfA.char_unique v p q hp.1 hq.1 hp.2 hq.2))).subset ?_
  rintro l ⟨hl, v, hv, hlt⟩
  exact Set.mem_biUnion hv ⟨hl, hlt⟩

end G
end PadicSections
