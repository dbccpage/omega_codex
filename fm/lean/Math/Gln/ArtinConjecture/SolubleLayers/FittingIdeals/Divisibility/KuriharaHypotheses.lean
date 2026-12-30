import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaHypotheses
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.LargeModuli.Nonvanishing
namespace ArtinSoluble.R.Divides
open Setting Iwasawa
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : Slice D} {S : Set (Place p)} {B : Type} [CommRing B]
  {y : D.Pt X.toSliceRing} {L : D.Layer} {Q : Finset D.Probe}

theorem barAt_eq (h : pPlaces p ⊆ S) (r) :
    X.barAt le_rfl h r = mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.clToΓ h) r) := by
  rw [Slice.barAt_apply, show D.toTorus le_rfl h = D.clToΓ h from
    ContinuousMonoidHom.ext ((toCl_surjective _ S).forall.2 fun g => by simp)]

theorem through (hX : X.Laws) (t b : Bool) (hS : D.IsGoodModulus S) (hy : D.MemOpenSet y) (hQ : L.Splits Q)
    (hs : ∀ q ∈ Q, D.Simple y q) {f : Iwasawa X.Λ (Cl D.K.toSubgroup S) →+* B}
    (hf : ∀ r, mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.clToΓ hS.pPlaces_subset) r) ∉ y.asIdeal → IsUnit (f r))
    (h1 : ∀ q ∈ Q, f (of X.Λ (toCl _ S q.φK)) = 1) : (X.sys t b).Through S (fun q : Q => q.1.toMarked) f :=
  hX.through t b hS.toIsModulus hy (hQ.mono le_top) hs (fun q _ => q.notMem hS)
    (fun r h => hf r (by rwa [barAt_eq] at h)) fun q hq => by rw [← h1 q hq, ← cl_coe]; rfl

theorem euler_notMem (hX : X.Laws) (t b : Bool) (hS : D.IsGoodModulus S) {w : Place p} (hw : w ∉ S)
    (hh : D.Harmless y w) {φ : 𝔾 p} (hφ : w.IsFrob D.K φ) :
    mapCoeff _ (Ideal.Quotient.mk X.𝔓) (push X.Λ (D.clToΓ hS.pPlaces_subset) ((X.sys t b).euler S w φ)) ∉ y.asIdeal := by
  rw [← barAt_eq]
  exact hX.euler_notMem t b _ hh (fun h => hw (hS.R_subset h)) hφ

end ArtinSoluble.R.Divides
