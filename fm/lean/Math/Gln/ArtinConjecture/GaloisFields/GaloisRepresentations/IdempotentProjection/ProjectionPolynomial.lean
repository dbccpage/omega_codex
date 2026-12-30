import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.IdempotentProjection.ProjectionFromMatch
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Projectors.Main
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical NumberField
open Polynomial Filter CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Data ArtinGalois.BImp ArtinGalois.Newton ArtinGalois.B8 ArtinGalois.JG ArtinGalois.InertiaProjectorUpToConjugation ArtinGalois.JetResidueLattice
noncomputable section
namespace ArtinGaloisProofs.NewtonIdempotentProjection

theorem fix_of {k : Fld} {g : G} (h : g ∈ Gal k) {x : Qb} (hx : x ∈ k) : g x = x := h ⟨x, hx⟩

theorem projPhi : ProjPhi := by
  intro U i
  have hAt := U.hAt
  have hag : ∀ m, ∀ x ∈ U.Δ.d11.Fn m, (U.Q m).φ i x = i.1 x := by
    intro m x hx
    have hfr := (U.auxDataAdmissible m).frob i
    rw [U.hQP m i] at hfr
    have := (U.Δ.d11.frob i.1 i.2 m).2.2 _ hfr x hx
    simpa using this
  have hrefl := (U.Δ.d11.refl i.1 i.2).1
  have hδK : ArtinGalois.Data.sq (-(U.Δ.d2.q1 : ℚ)) ∈ U.Δ.d9.K := by
    have h1 : ArtinGalois.Data.sq (-(U.Δ.d2.q1 : ℚ)) ∈ U.Δ.d2.E := IntermediateField.subset_adjoin ℚ _ rfl
    have h2 : U.Δ.d2.E ≤ U.Δ.d2.k := by
      unfold I2.k; exact le_sup_left.trans le_sup_left
    have h3 : U.Δ.d2.k ≤ U.Δ.d9.K := by
      unfold I9.K Kf; exact le_sup_right.trans (le_sup_left.trans le_sup_left)
    exact h3 (h2 h1)
  have hFn : ∀ m, U.Δ.d9.K ⊔ sqrtF (U.Δ.d2.l1 : ℚ) ≤ U.Δ.d11.Fn m := fun m =>
    le_sup_left.trans (U.Δ.d11.big m)
  have hsFn : ∀ m, ArtinGalois.Data.sq (U.Δ.d2.l1 : ℚ) ∈ U.Δ.d11.Fn m := fun m =>
    hFn m (le_sup_right (a := U.Δ.d9.K) (IntermediateField.subset_adjoin ℚ _ rfl))
  have hδFn : ∀ m, ArtinGalois.Data.sq (-(U.Δ.d2.q1 : ℚ)) ∈ U.Δ.d11.Fn m := fun m => hFn m (le_sup_left (b := sqrtF _) hδK)
  have hgδ : i.1 (ArtinGalois.Data.sq (-(U.Δ.d2.q1 : ℚ))) = ArtinGalois.Data.sq (-(U.Δ.d2.q1 : ℚ)) :=
    fix_of hrefl.2.1 ((le_sup_left : U.Δ.d9.K ≤ U.Δ.d9.K ⊔ U.Δ.d10.Ω) hδK)
  have hgs : i.1 (ArtinGalois.Data.sq (U.Δ.d2.l1 : ℚ)) ≠ ArtinGalois.Data.sq (U.Δ.d2.l1 : ℚ) := by
    intro h
    have := hrefl.2.2
    simp [I2.ω, quad, h] at this
  refine ⟨Eventually.of_forall fun m => ?_, ?_⟩
  · rw [ArtinGaloisProofs.B3proj.mem_gal_quadraticExtension_iff, hAt.δ, hAt.F]
    refine ⟨?_, by rw [hag m _ (hδFn m)]; exact hgδ⟩
    have := ((U.auxDataAdmissible m).frob i).1
    simpa using inv_mem this
  · unfold ultralimitQuadraticCharacter
    rw [if_neg]
    rw [hAt.s]
    intro h
    obtain ⟨m, hm⟩ := h.exists
    exact hgs (by rw [← hag m _ (hsFn m)]; exact hm)

end ArtinGaloisProofs.NewtonIdempotentProjection
