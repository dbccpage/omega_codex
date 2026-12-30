import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.ConductorBound
import Gln.Functoriality.Statements.AutomorphicForms.Parameters.SatakeInductionRestriction

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
open LocalCorrespondence LocalCorrespondence.LF NumberField

theorem ArtinGalois.LocalConstantReductions.nCondInd2_holds : ArtinGalois.LocalConstantReductions.NCondInd2 := by
  unfold ArtinGalois.LocalConstantReductions.NCondInd2
  intro hP hllc _ a ε r hL F K _ _ _ _ _ n V v D
  have hS : LocalCorrespondence.LocalDataNonempty := hllc.2.1
  let P := {w : RamanujanSelberg.Pl K // w.under (𝓞 F) = v}
  have : Fintype P := (AutomorphicRepComparison.SatakeInductionRestriction.fib_finite v).fintype
  let w : Fin (Fintype.card P) ≃ P := (Fintype.equivFin P).symm
  have he : ∀ i, ∃ e : LocalCorrespondence.Ext (lf v) (lf (w i).1), e.Over := fun i => by
    obtain ⟨u, hu⟩ := w i
    subst hu
    exact hS.2.2 F K u
  choose e he using he
  obtain ⟨c, hc⟩ := ArtinGaloisProofs.InducedConductorBound.bound hP hL hS e D (fun i => V (w i).1)
  exact ⟨c, fun ψ θ hψ hI => hc _ _ _ _ (fun i => hψ (w i).1 (w i).2) (hI.1 v _ w e he)⟩
