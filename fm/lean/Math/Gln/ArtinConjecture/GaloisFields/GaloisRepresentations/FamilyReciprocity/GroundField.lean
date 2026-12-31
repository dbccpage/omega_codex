import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FamilyReciprocity.DeterminantTransport
import Gln.ArtinConjecture.GaloisFields.Families.HeckeRingBaseChange.CoordinatesAndPlaces
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Polynomial Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ReciprocityGaloisIdentification
open ArtinGalois.ReciprocityTheoremAssembly
open ArtinGalois.Fam (Base Datum Coef F0 Off)
open ArtinSoluble.Main

section pt
variable {B : Base}

abbrev ground {Δ : Data B} (x : Pt (toReciprocityData Δ)) : Ground Δ x.c :=
  ⟨x.D, x.gr.1, x.A, x.gr.2.1, x.gr.2.2, x.𝔊, x.φ, x.seed, x.𝓕, x.a⟩

theorem fitsOf {Δ : Data B} {c : Coef B} {G : Ground Δ c} {S : Setting B.p} (h : G.Fits S) :
    Fits (toReciprocityData Δ) G.A S := ⟨h.E, h.P, h.F, h.K, h.ω, h.rot, h.c_L, h.R, h.d, h.ξ⟩

theorem smul_mem_pR {S : Setting B.p} {g : 𝔾 B.p} (hg : g ∈ S.K) {u : Place B.p} (h : u ∈ S.pR) : g • u ∈ S.pR := by
  rcases h with h | h
  · left; rwa [Place.smul_mem_pPlaces]
  · right; exact S.R_primeSet.stable g (S.K_le_F hg) _ h

theorem mem_pR_of_mem_SR {Δ : FamilySystemData B} {D : Datum B} {A : F0 D} {S : Setting B.p} (hf : Fits Δ A S) (hS0 : D.S0p)
    {w : Place B.p} (hw : w ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR D) : w ∈ S.pR := by
  obtain ⟨g, v, hg, rfl, h | ⟨i, hi⟩⟩ := hw
  · obtain ⟨s, hs, hl⟩ := h
    left
    rw [Place.smul_mem_pPlaces]
    show (Place.ofSeq B.p v).char = _
    rw [Place.char_ofSeq]
    exact Germ.coe_eq.2 (Eventually.of_forall fun n =>
      QPlace.char_eq_of_mem Fact.out ((ArtinGaloisProofs.CoordinateCoefficientChange.nat_mem (hl n) B.p).1 ((hS0 s).1 hs)))
  · right
    have hK : g ∈ S.K := (hf.K g).2 hg
    exact S.R_primeSet.stable g (S.K_le_F hK) _ ((hf.R v).2 ⟨i, hi⟩)

variable {Δ : Data B} {Bz : Z.Base B.p}

def φM (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) : M.Y.𝕋 ≃+* x.X.T := M.e.trans x.l.eT.symm

theorem hH (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) (hs : Same x.S M.S) :
    ∀ w, x.S.Good w → w.IsDeep x.S.K → w ∉ x.S.R → (M.Y.H w).map (φM x M : M.Y.𝕋 →+* x.X.T) = x.X.H w := by
  intro w hg _ hR
  have hwp : w ∉ x.S.pR := fun h => h.elim hg.1 hR
  obtain ⟨g, hgK, v, w', rfl, hl, hoff⟩ := ArtinGaloisProofs.CoordinateCoefficientChange.core x.D x.S x.fits.F x.fits.K x.fits.R w
  have hsr : ∀ u, u ∈ ArtinGalois.Fam.FamilyThroughAnchor.SR x.D → u ∈ x.S.pR := fun u hu => mem_pR_of_mem_SR x.fits x.seed.2.1 hu
  have hOff : Off x.D w' := hoff.2 ⟨hwp, fun h => hwp (hsr _ h.2)⟩
  have hv : Place.ofSeq B.p v ∉ x.S.pR := fun h => hwp (smul_mem_pR hgK h)
  have hY : M.Y.H (g • Place.ofSeq B.p v) = M.Y.H (Place.ofSeq B.p v) := M.H_smul _ g ((hs.mem_K g).1 hgK)
  have hX : x.X.H (g • Place.ofSeq B.p v) = x.X.H (Place.ofSeq B.p v) := by
    refine x.X.H_smul _ ?_ g hgK
    rintro (h | h)
    · exact hv h
    · exact hv (hsr _ ((x.l.lev _).1 h).2)
  rw [hY, hX]
  have h1 := M.H v w' (by rw [← hs.badPlaces_eq_of_same]; exact hv) hl
  have h2 := x.l.H v w' hl hOff
  have e : ((φM x M : M.Y.𝕋 ≃+* x.X.T) : M.Y.𝕋 →+* x.X.T) = x.l.eT.symm.toRingHom.comp M.e.toRingHom := by
    ext a; rfl
  rw [e, ← Polynomial.map_map, h1, ← h2, Polynomial.map_map]
  convert Polynomial.map_id using 2
  ext a; simp

theorem same (hext : K_ext) (x : Pt (toReciprocityData Δ)) (M : (ground x).Model Bz) : Same x.S M.S := by
  have h := hext B (toReciprocityData Δ) x.D x.D x.A x.A x.S M.S x.gr x.gr le_rfl x.fits (fitsOf M.fits)
  exact ⟨OpenSubgroup.ext fun g => (x.fits.K g).trans ((fitsOf M.fits).K g).symm, h.ω.symm, h.R.symm, h.c⟩

end pt
end ArtinGaloisProofs.ReciprocityGaloisIdentification
