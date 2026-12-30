import Gln.ArtinConjecture.AllFields.EveryField.Companions.PowerSeries
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ContinuationOrder
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Lemmas
import Gln.ArtinConjecture.AllFields.EveryField.Companions.Retractions
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ContinuationAlongMaps.ReferenceMeasureUnit
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.PowerSeriesAlongArc
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An

theorem app_mem {R G ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] (D : Subring R) {Δ : (ι → G) → R}
    {c : ι → G →₀ R} (hΔ : ∀ g, Δ g ∈ D) (hc : ∀ i g, c i g ∈ D) : ArtinSoluble.C.Gal.app Δ c ∈ D := by
  unfold ArtinSoluble.C.Gal.app
  exact D.sum_mem fun g _ => D.mul_mem (D.prod_mem fun i _ => hc i (g i)) (hΔ g)

theorem push_mem {G H ι A : Type} [CommRing A] (D : Subring A) (φ : G → H) {c : Form G ι A}
    (hc : ∀ a, c a ∈ D) (b : H × ι) : Form.push φ c b ∈ D := by
  unfold Form.push
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine D.sum_mem fun a _ => ?_
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs
  · exact hc a
  · exact D.zero_mem

variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {F : Fld E} {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
  {x : MatRep F.G (Fin N) R}

theorem xi_isOver (r : Retr 𝒯 X T) (cs : Half u × Fin N → Form u.K.fixingSubgroup (Fin N) (𝒯.E.𝔸 R))
    (hcs : ∀ i a, Bdry.IsOver ((cs i) a)) :
    Bdry.IsOver (r.xi t j x (algebraMap _ (𝒯.E.𝔸 (𝕆 R))) fun i => (cs i).map (𝒯.E.spec (algebraMap R (𝕆 R)))) := by
  let D : Subring (𝒯.E.𝔸 (𝕆 R)) := (Bdry.dagger _ _).toSubring
  show _ ∈ D
  unfold Retr.xi MC.xi
  refine app_mem D (fun g => ?_) (fun i g => ?_)
  · exact ⟨0, 0, Bdry.over_algebraMap _⟩
  · unfold Conds.glue
    refine push_mem D _ (fun a => ?_) g
    by_cases h : i.1 = u
    · subst h
      rw [Function.update_self]
      unfold Form.map
      rw [Finsupp.mapRange_apply]
      exact Edge.isOver_map _ _ (hcs _ _)
    · rw [Function.update_of_ne h]
      unfold Conds.map Form.map
      rw [Finsupp.mapRange_apply]
      exact ⟨0, 0, Bdry.over_algebraMap _⟩

end ArtinAllFieldsProofs.PowerSeriesAlongArc
