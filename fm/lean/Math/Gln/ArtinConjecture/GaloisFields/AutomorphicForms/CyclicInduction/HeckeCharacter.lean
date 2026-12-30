import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.DihedralDescent.PowerPolynomials
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CompatibilityTransfer
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicInduction.CMField
set_option autoImplicit false
open NumberField
noncomputable section
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb)

theorem ArtinGalois.Fam.CuspidalInduction.pHk_holds : ArtinGalois.Fam.CuspidalInduction.PHk := by
  unfold ArtinGalois.Fam.CuspidalInduction.PHk
  intro hIns B D A η hAri k hk L _ hL
  haveI : NumberField ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.nf_G A
  haveI : IsCMField ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.RankOneHeckeRestriction.cm_G A
  haveI : IsTotallyComplex ↥(D.kF ⊔ A.M : Fld) := ArtinGaloisProofs.InertiaFiniteIndex.isTotallyComplex_sup A
  have hrep := ArtinGaloisProofs.DescentsExistUnique.isRep_psiEta A hAri.1
  obtain ⟨χ0, hc, hBel, hPar⟩ := hIns.hecke.1 B (D.kF ⊔ A.M) (A.psiEta η) k hrep hk.1 hk.2
  have hCu0 : IsAlmostSphericalCuspForm χ0 := ⟨hc, hBel.1⟩
  obtain ⟨χ, hBC, hParE, hloc⟩ := hIns.hecke.2.1 (D.kF ⊔ A.M) L hL χ0 hCu0
  have hCu : IsAlmostSphericalCuspForm χ := ⟨hBC.2.1, hBC.2.2.2.1⟩
  refine ⟨χ, hCu, fun σ => hParE _ _ (hPar σ), ?_⟩
  exact ArtinGaloisProofs.RankOneHeckeRestriction.loc_tr B.iC hL (A.psiEta η) χ0 hc χ hIns.llc hIns.smo hBel hCu0 hCu hloc
