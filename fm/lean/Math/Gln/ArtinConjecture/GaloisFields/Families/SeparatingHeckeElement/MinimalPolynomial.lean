import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.EtaleComponent
import Gln.ArtinConjecture.GaloisFields.Families.SeparatingHeckeElement.Statement
import Gln.ArtinConjecture.GaloisFields.Families.FamilyThroughPoint.GoodPoint
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.LocalEvaluation
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Polynomial
open ArtinGalois.Fam ArtinGalois.Fam.F12_three

theorem ArtinGalois.Fam.F12_three.minimalPolynomialTheorem_holds : ArtinGalois.Fam.F12_three.MinimalPolynomialTheorem := by
  unfold ArtinGalois.Fam.F12_three.MinimalPolynomialTheorem
  intro _ hU _ hO hS hF h11 _ _ _ _ h101
  unfold ArtinGalois.Fam.F12_three.Pol
  intro B D c A H C φ0 𝓕 _ hSeed hC ls hls l _ hsep
  obtain ⟨hdom, hnoeth, hic, -⟩ := ArtinGaloisProofs.AnchorFamilyExistence.srRing (D := D) (c := c) hO hS
  have hor : 𝓕.χ0.IsOrigin := (((h101 B D A c φ0 hSeed).2 C.loci 𝓕.can).2 𝓕).1
  obtain ⟨-, ⟨l0, lsurj, hl0⟩, -⟩ := hS B D c
  have hsurj : Function.Surjective ls := by
    intro x
    obtain ⟨s, rfl⟩ := lsurj x
    exact ⟨s, ((hl0 s _).1 ((hls s (ls s)).2 rfl)).symm⟩
  have hov : LiesOverCharacter 𝓕.χ0 (𝓕.x0.comp 𝓕.π) := ArtinGaloisProofs.f2_21xa.overS_of_isOldFormLimitPoint hS 𝓕.hx0.1 𝓕.anc.2.2.1
  have hgood : C.Good (𝓕.x0.comp 𝓕.π) := ((hF B D c H C 𝓕.can hC).2 φ0 𝓕).2.2.2.2.1
  letI := ArtinGaloisProofs.MinimalPrimeEtale.etaleComponentAlgebra C ls hls
  have hbn : IsNoetherianRing (ArtinGaloisProofs.F8F_rec.base ls hls).A := hnoeth
  have hfin : Module.Finite (WeightDiamondIwasawaAlgebra D c) (XX C ls hls) := ArtinGaloisProofs.f6_64.x_finite (ArtinGaloisProofs.F8F_rec.base ls hls) C hC
  obtain ⟨𝒬, m, hmin, hpr, hall, hmon, hseed⟩ :=
    ArtinGaloisProofs.MinimalPrimeEtale.core (R := WeightDiamondIwasawaAlgebra D c) (X := XX C ls hls) (L := DworkFamily.St.Ql B.p) h11 (mkX C ls hls (tB l))
  refine ⟨𝒬, m, hpr, hall, hmon, fun Q hQ ⟨y, hy, hQy⟩ => ?_⟩
  have hgy : C.Good (y.comp (mkX C ls hls)) := hy ▸ hgood
  exact hseed Q hQ y hQy
    (fun z hz hzt => ArtinGaloisProofs.MinimalPrimeEtale.sep_pt C ls hls hU hC hsurj 𝓕 l hsep hor hov y hy z hz hzt)
    (fun Q' hQ' hle => ArtinGaloisProofs.MinimalPrimeEtale.uniq_min C ls hls hU hC y hgy Q Q' (hmin Q hQ) hQ' hQy hle)
    (ArtinGaloisProofs.MinimalPrimeEtale.etale_at C ls hls hU hC y hgy Q (hmin Q hQ) hQy)
