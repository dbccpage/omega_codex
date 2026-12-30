import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.InducedDataAutomorphic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TrivialCharacterOccurs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.TwistedInductionAutomorphic
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeakInductionTransitivity
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)
open DworkFamily.St (Fld)
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (trAt)

def MinkowskiUnramifiedCharacter (r : LocalCorrespondence.Rec) : Prop := ∀ (α : RamanujanSelberg.Form ℚ) (c : Fam ℚ), ArtinGalois.InducedDatumApproximation.FinChar α → OfForm r α c →
  (∀ l, (c.fin l).inv = ⊤) → EqAtAlmostAllPlaces (cuspFormDatum α) 1

variable {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (H : ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.CorrespondenceInputs a ε r)
include H

theorem inertiaActsTriviallyAt_of_trace_eq_one {α : RamanujanSelberg.Form ℚ} (hs : Sph α.φ) (h1 : α.n = 1) {c : Fam ℚ} (hc : OfForm r α c) {l : RamanujanSelberg.Pl ℚ}
    (h : ∀ w, (c.fin l).tr w = 1) : InertiaActsTriviallyAt r α l := by
  rw [inertiaActsTriviallyAt_iff_inv_eq_top H hs hc l]
  have hcn : c.n = 1 := (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.form_n H hc).trans h1
  obtain ⟨cn, fin, re, co, dR, dC, unr⟩ := c
  dsimp only at hcn h ⊢
  subst hcn
  exact inv_of_tr1 fun w _ => h w

end ArtinGaloisProofs.WeakInductionTransitivity
