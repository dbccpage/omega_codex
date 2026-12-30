import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime] {E₁ : ImagQuad p} {F : Fld E₁} {n : ℕ} {E : PField p}

theorem isCNL_Kb : ArtinSoluble.CA.IsCNL (Kb p) := ⟨⟩

theorem sol_map_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (P : Sol F n R) (f : R →+* R')
    (g : R' →+* R'') : (P.map f).map g = P.map (g.comp f) := by
  cases P
  simp only [Sol.map, Matrix.map_map]
  rfl

theorem cmpMap_map {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] (c : Cmp F n R) (f : R →+* R')
    (g : R' →+* R'') (v g') : ((cmpMap f c) v g').map g = (c v g').map (g.comp f) := by
  simp [cmpMap, Matrix.map_map]

theorem exists_pt_of {L : Dom E} (B : Dom E) (i : L →ₐ[IntegerSubring₂ E] B) {R : Type} [CommRing R] [Algebra L R] (π : R →+* B)
    (hπ : Function.Surjective π) (hπi : ∀ a, π (algebraMap L R a) = i a) (l : L.Pt) (β : R →+* PadicAlgCl p)
    (hβ : IsPt l β) (hker : RingHom.ker π ≤ RingHom.ker β) :
    ∃ b : B.Pt, (∀ r, b.f (π r) = β r) ∧ ∀ a, b.f (i a) = l.f a := by
  classical
  let e := RingHom.quotientKerEquivOfSurjective hπ
  let bf : B →+* PadicAlgCl p := (Ideal.Quotient.lift (RingHom.ker π) β fun a ha => hker ha).comp e.symm.toRingHom
  have hbf : ∀ r, bf (π r) = β r := fun r => by
    have : e.symm (π r) = Ideal.Quotient.mk (RingHom.ker π) r := by
      rw [RingEquiv.symm_apply_eq]; rfl
    show (Ideal.Quotient.lift (RingHom.ker π) β fun a ha => hker ha) (e.symm (π r)) = β r
    rw [this]; rfl
  have hunit : ∀ r, ¬ IsUnit (π r) → ¬ IsUnit r := fun r h hr => h (hr.map π)
  refine ⟨⟨bf, fun a => ?_, fun x => ?_, fun x hx => ?_⟩, hbf, fun a => ?_⟩
  · rw [← i.commutes, ← hπi, hbf, hβ.onL, l.lin]
  · obtain ⟨r, rfl⟩ := hπ x; rw [hbf]; exact hβ.le r
  · obtain ⟨r, rfl⟩ := hπ x; rw [hbf]; exact hβ.lt r (hunit r hx)
  · rw [← hπi, hbf, hβ.onL]

theorem isLocalHom_algebraMap (L : Dom E) (c : Cmp F n L) (S : F.Lev) [ArtinSoluble.CA.IsCNL (U c S)] :
    IsLocalHom (algebraMap L (U c S)) := by
  have e : algebraMap L (U c S) = (Ideal.Quotient.mk (solIdeal c S)).comp (algebraMap L (Ser L (SolutionCoordinate F n))) := rfl
  have : IsLocalHom (Ideal.Quotient.mk (solIdeal c S)) :=
    Function.Surjective.isLocalHom (Ideal.Quotient.mk (solIdeal c S)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap L (Ser L (SolutionCoordinate F n))) := AnalyticLocalRing.loc
  rw [e]; infer_instance

end ArtinAllFieldsProofs.EventuallyVersal
