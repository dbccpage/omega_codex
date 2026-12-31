import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.HeckeLine
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam

theorem heckeLineOfLocalGlobal_holds : ArtinGalois.Fam.HeckeLineOfLocalGlobal := by
  unfold ArtinGalois.Fam.HeckeLineOfLocalGlobal
  intro hP hO
  unfold ArtinGalois.Fam.HeckeEigenlineAtAuxPlace
  intro B D c W0 hN hS n χ f φ hn hfin hF hE i w hq hR ar ε r hL e Φ U he hΦ hB
  obtain ⟨σ, χq, hloc, hgen, hchi, hqq, hU, hroots⟩ :=
    hP B D c W0 hN hS n χ f φ hn hfin hF hE i w hq hR ar ε r hL e Φ U he hΦ hB
  exact ⟨σ, χq, hgen, hchi, hqq, hU, hroots,
    hO B D c W0 hN hS n χ f φ hn hfin hF hE i w hq hR ar ε r hL e Φ U he hΦ hB σ χq hloc hgen hchi hqq⟩

end ArtinGalois.Fam
