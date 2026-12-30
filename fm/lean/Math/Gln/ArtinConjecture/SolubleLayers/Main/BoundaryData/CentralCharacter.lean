import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.CriticalPoint
import Gln.ArtinConjecture.SolubleLayers.Main.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct
open FrobeniusInertiaGalois₂ (Fld Gal)
open ArtinGalois.Data (LieOverSamePlace)

theorem exists_weil (K : Fld) [NumberField K] (v : QPlace) {s : GQ} (hI : s ∈ v.I) (hK : s ∈ Gal K) :
    ∃ (w : RamanujanSelberg.Pl K) (i : _) (u : (LocalCorrespondence.lf w).W), ArtinGalois.Fam.Lies v.ideal w ∧ RegularReciprocity.St.Over w i ∧ LocalCorrespondence.LF.deg u = 0 ∧ RegularReciprocity.St.IsWeilGroupImage i u s := by
  let x := WeilDeligneTheory.ptP K inferInstance v.ideal v.isMaximal
  obtain ⟨⟨_, _, _, i, alg, _, θ, eq, deg, _, _⟩, h, hc⟩ := LocalCorrespondence.Fin0.modelExistsAtPoint_holds (LocalCorrespondence.lf x.v) x (.refl _) ⟨fun _ => rfl, rfl⟩
  dsimp only at h; subst h
  dsimp only at hc; subst hc
  obtain ⟨u, hu⟩ := θ.surjective ⟨s, WeilDeligneTheory.localInertiaGroup_le_weilGroup (k := K) (P := v.ideal) ⟨hI, hK⟩⟩
  exact ⟨x.v, i, u, ⟨v.isMaximal, rfl⟩, alg, (deg u).symm.trans (by rw [hu]; exact WeilDeligneTheory.deg_eq_zero_of_mem_localInertiaGroup (k := K) (P := v.ideal) ⟨hI, hK⟩),
    by have := eq u; rwa [hu] at this⟩

theorem exists_isL : ∃ a ε r, LocalCorrespondence.IsLocalLanglandsData a ε r := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1

variable {B : ArtinGalois.Fam.Base} {Δ : Data B} {c : ArtinGalois.Fam.Coef B} {G : Main.Ground Δ c} {Bz : Z.Base B.p} {τ : GQ}

theorem central_eq_one (hF : FamilyTheorems) (M : G.Model Bz) (h : Hyp Δ.d10 M.S Bz τ) (ne : ¬ LieOverSamePlace Δ.d7.kk (Bz.inducedPlace τ).ideal Δ.d7.fv)
    (x : M.S.GK) (hx : ↑x ∈ (Bz.place τ).I) : M.Y.central x = 1 := by
  obtain ⟨ζ, cen, e⟩ := M.central
  obtain ⟨a, ε, r, l⟩ := exists_isL
  have hK := (M.fits.K x).1 x.2
  obtain ⟨w, i, u, lies, ov, deg, img⟩ := exists_weil G.D.K _ ((Place.bijOn_ofQ (Bz.inducedPlace τ)).2.1 hx) hK
  refine Units.ext (M.e.injective ?_)
  rw [e x ⟨x, hK⟩ rfl, (((hF.f8_2b _ _ _ _ _ G.fam).2 ζ cen).2 (fun w _ => (hF.f10_1 _ _ _ _ _ G.seed).1.2 w) a ε r l w i u _ ⟨x, hK⟩
    ?_ ov deg img (Place.ofAbsGaloisRat_toGQ_of_mem_decomposition ((Bz.place τ).I_le_D hx)).symm).1 ?_]
  · simp
  · rw [← lies.2, Ideal.mem_comap, map_natCast]; exact (isOver (Bz.char_inducedPlace τ)).2
  rintro ⟨v, hv, P, hP, P1, P2⟩
  obtain ⟨-, -, ek, fv, usesPlaceSet, -⟩ := G.datumOf
  rw [ArtinGalois.Fam.Datum.P, if_pos usesPlaceSet] at hv
  obtain ⟨w', ⟨Q, hQ, Q1, Q2⟩, -, R, hR, R1, R2⟩ := hv
  refine ne (h.samePl (w := ⟨Q, hQ⟩) (samePl_mono (L := G.D.F) (le_of_gal fun g hg => ?_) _ _
    ((Q2.trans P2.symm).trans (samePl_mono G.D.hFK ⟨P, hP⟩ _ (P1.trans lies.2.symm)))) ?_)
  · simpa using h.mem_F.1 ((M.fits.F (ofAbsGaloisRat _ g)).2 (by rwa [toAbsGaloisRat_ofAbsGaloisRat]))
  · rw [← ek]; exact (samePl_mono G.D.hkk ⟨Q, hQ⟩ ⟨R, hR⟩ (Q1.trans R1.symm)).trans (R2.trans fv.2.symm)

end ArtinSoluble.Main.BoundaryDataConstruction
