import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.GroupHypotheses
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.Models

set_option autoImplicit false

namespace SectionsAndComplements.FunctionField₂
open MainClauses.AnabelianReciprocity

theorem law_of_localToGlobal (h : AnabelianReciprocityLaw.LocalToGlobal) (hD : D) : LocalToGlobalReciprocityLaw := by
  intro K _ _ X g hg hX hloc hram
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hu : X.toLaw.curvePlaces = Set.univ := Set.eq_univ_of_forall fun v => by
    have : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    let j : AlgebraicClosure K →ₐ[K] AlgebraicClosure (v.adicCompletion K) := IsAlgClosed.lift
    obtain ⟨res, hr⟩ := hD.res K v j
    obtain ⟨F, _, _, S, hF⟩ := hloc v j res hr
    exact hF.model hr
  obtain ⟨M⟩ := h K X.toLaw 3 (X.isHyperbolic_toLaw g hg hX) (hu ▸ naturalDensityOne_univ K) (X.finitelyRamified_toLaw 3 hram)
  exact ⟨_, _, _, _, Ext.realises_of_model M⟩

end SectionsAndComplements.FunctionField₂
