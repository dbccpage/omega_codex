import Gln.ArtinConjecture.GaloisFields.Families.LevelZeroPoints.SimpleUnobstructed
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f7_72
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

end ArtinGaloisProofs.f7_72

theorem ArtinGalois.Fam.goodPointEisensteinImplication_holds : ArtinGalois.Fam.GoodPointEisensteinImplication := by
  unfold ArtinGalois.Fam.GoodPointEisensteinImplication
  intro hS hL h71 hL7 B D c H C hH χ y hδ hμ hy ho
  have p1 : ∀ f0 : ArtinGalois.Fam.LevelWeightDiamondAlgebra D c 0 →+* DworkFamily.St.Ql B.p, ArtinGalois.Fam.EvS χ 0 f0 → ∀ i, C.OccursInDegree i y → C.OccursAtLevelZero f0 (ArtinGalois.Fam.eigensystemAtPoint y) i :=
    fun f0 hf0 i hi => by
      obtain ⟨ι, hem, -, -⟩ := hH.lvl0 χ f0 y hμ hδ hf0 hy i
      exact ArtinGaloisProofs.f7_72.occ0_sysY_of_occ (ArtinGaloisProofs.f7_72.bdd hH) hem hi
  obtain ⟨f0, hf0⟩ := ArtinGaloisProofs.f7_72.exists_f0 hδ hy
  refine ⟨p1, ?_, fun φ hc hsph hsys => ?_⟩
  · obtain ⟨S, hr, ha, hs, -⟩ := hH.iso0 χ f0 (ArtinGalois.Fam.eigensystemAtPoint y) D.β hδ hμ hf0 (p1 f0 hf0 _ ho)
    exact ⟨S, hr, ha, hs⟩
  obtain ⟨g, φ', hg0, hgT, hform, hsph', hev', hsp⟩ := ArtinGaloisProofs.f7_72.core hS hL hH hδ hμ hf0 hy ho ⟨hc, hsph⟩ hsys
  have h0 := (h71 B D c H C hH).1 0 χ φ' g hμ hform hsph' hev'
  have s : ArtinGaloisProofs.f7_72.Setup C χ f0 y g :=
    ⟨hH, hδ, hμ, hf0, hy, ho, hg0, hgT, (hH.form 0 χ φ' g _ hμ hform hsph' hev' rfl).2.2⟩
  have hu : ∀ w : ArtinGalois.Fam.PlaceOutsideLevel D 0, ∃ a, ArtinGalois.Fam.HasSatakeParameters₂ w.1 φ a := fun w => by
    obtain ⟨-, ψ, hψ, hne, a, ha⟩ := hform.2.2.2.1 w.1 w.2
    exact ⟨a, (ArtinGaloisProofs.f7_72.satR_congr_of_sp_eq hsp _ _).1 ⟨ψ, hψ, hne, ha⟩⟩
  have hev : ArtinGalois.Fam.EvF 0 χ φ g := ArtinGaloisProofs.f7_72.evF_of_sp_eq hsp hev'
  have hunob : D.IsGal → ArtinGalois.Fam.IsInv φ → C.IsUnobstructed₂ D.β y := fun hG hI =>
    s.unobstructed_of_levelZero (h0.2 hG (ArtinGaloisProofs.f7_72.isInv_eq hsp.symm hI))
  refine ⟨fun w hw => ?_, fun fs hfs t => ?_, s.simple h0.1, hunob, fun hG hI hold hN => ?_⟩
  · exact hu ⟨w, fun ⟨v, hv, hov⟩ => hw ⟨v, by simpa [ArtinGalois.Fam.Datum.AuxiliaryPlaceSet₂] using hv, hov⟩⟩
  · refine (s.lim t).congr' (hfs.mono fun n hn => ?_)
    show g (ArtinGaloisProofs.f7_72.psi n (t.at n)) = fs n (t.at n)
    exact RingHom.congr_fun (ArtinGaloisProofs.f7_72.evF_unique (fun w : ArtinGalois.Fam.PlaceOutsideLevel D n => hu ⟨w.1, ArtinGaloisProofs.f7_72.g0 w.2⟩)
      (ArtinGaloisProofs.f7_72.evF_comp_psi hδ hev n) hn) (t.at n)
  · have hl : ArtinGalois.Fam.LimOf χ y (fun _ => φ) :=
      ⟨fun n => g.comp (ArtinGaloisProofs.f7_72.psi n), hold.2.mono fun n hn => ⟨hn, ArtinGaloisProofs.f7_72.evF_comp_psi hδ hev n⟩, fun t => s.lim t⟩
    exact ⟨inferInstance, hunob hG hI, hL7 B D c H C hH χ φ y hμ ⟨hold, hl⟩ hN⟩
