import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Irreducibility
set_option autoImplicit false

theorem ArtinGalois.Fam.locIrr_holds : ArtinGalois.Fam.LocIrr := by
  unfold ArtinGalois.Fam.LocIrr
  intro x n σ Uw W ho hc hW h
  rcases ArtinGalois.CuspidalOccurrence.locIrr_holds x n σ Uw ho hc (W.comap (ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw).subtype)
    (fun t Tw hT y hy => h t Tw hT y.1 hy y.2) with h1 | h1
  · left
    rw [Submodule.eq_bot_iff]
    intro v hv
    have : (⟨v, hW hv⟩ : ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw) ∈ W.comap (ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw).subtype := hv
    rw [h1, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  · right
    refine le_antisymm hW fun v hv => ?_
    have : (⟨v, hv⟩ : ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw) ∈ W.comap (ArtinGalois.CohomologicalHeckeSystems.Fix σ Uw).subtype := by
      rw [h1]; trivial
    exact this
