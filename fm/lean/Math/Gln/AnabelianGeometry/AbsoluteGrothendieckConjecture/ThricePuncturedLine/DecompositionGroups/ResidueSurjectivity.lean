import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ConjugatePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.DecompositionGroups.ResidueSurjectivityGeneral

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
noncomputable section

theorem residueSurjectivity_holds : Res_Cut := by
  intro K O ψ h
  have : IsGalois K (Kb ℚ) := isGalois_algClosure_rat_intermediateField K
  obtain ⟨δ, h1, h2⟩ := exists_decomposition_lift_residue_aut (L := K) O ψ (fun z hz => h z (by
    obtain ⟨x, hx⟩ := hz
    rw [← hx]
    exact x.2))
  obtain ⟨σ, hσ⟩ := exists_Gk_eq_ringEquiv δ.toRingEquiv
  refine ⟨σ, fun z => ?_, fun z hz => (hσ z).trans (δ.commutes ⟨z, hz⟩), fun z w hw => h2 z w (hw.trans (hσ z))⟩
  rw [hσ]
  exact h1 z

end
end AbsoluteGrothendieck.ThricePuncturedLine
