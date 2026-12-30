import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.FirstHypotheses
set_option autoImplicit false
namespace ArtinGalois.Fam.FirstHypotheses

theorem normalityComposition_holds : ArtinGalois.Fam.FirstHypotheses.NormalityComposition := by
  intro hflat hc hF hP hV h1v hh h3 hn
  have rF := hF hflat
  have n2 := h3 hflat rF (hc hflat) (hh hflat (h1v rF (hP hflat) (hV rF)))
  exact ⟨hn n2, n2⟩

theorem c_tr_holds : ArtinGalois.Fam.FirstHypotheses.C_tr := by
  intro j pl j3 bc2 tr2 lift desc j2 bc hens char lvl lim
  exact j pl (j3 bc2 tr2 lift desc) (j2 bc hens char lvl lim)

theorem c_2b_holds : ArtinGalois.Fam.FirstHypotheses.C_2b := by
  intro j fr jl fin cong av ram cheb un
  exact j fr (jl (fin av) ram (cong av)) cheb un

theorem c_2c_holds : ArtinGalois.Fam.FirstHypotheses.C_2c := by
  intro j conj bc
  exact j conj bc

theorem c_91_holds : ArtinGalois.Fam.FirstHypotheses.C_91 := by
  intro j a b c d
  exact j a b c d

end ArtinGalois.Fam.FirstHypotheses
