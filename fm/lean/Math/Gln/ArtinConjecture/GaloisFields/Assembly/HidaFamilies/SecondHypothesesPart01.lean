import Gln.ArtinConjecture.GaloisFields.Statements.FamilyAssembly.SecondHypotheses
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.Fam.SecondHypotheses
open ArtinGalois.Fam

theorem c_11_holds : ArtinGalois.Fam.SecondHypotheses.C_11 := by
  unfold ArtinGalois.Fam.SecondHypotheses.C_11
  intro hOne hHid hS1 q1 q3 q4 hS2 r6 co hC hSmallSpreadSmallDefect sep ex dens hB iw alg nrm dw hlim hone p1 p2 p3
  have hSeparatedHidaFamiliesExist : F11_one.SeparatedHidaFamiliesExist := by
    intro inst hh
    exact @hHid (hlim hh.2.1 hh.2.2.1) (hone p1 p2 p3) @dens (@hS1 @q1 @q3 @q4) (@hS2 @r6 @co)
      (@hC (@hSmallSpreadSmallDefect @sep @ex)) inst hh
  exact @hOne @hSeparatedHidaFamiliesExist @dens (@hB @iw @alg @nrm @dw)

theorem c_120_holds : ArtinGalois.Fam.SecondHypotheses.C_120 := by
  unfold ArtinGalois.Fam.SecondHypotheses.C_120
  intro hZero hSig hCo nrm tor w d hConj o b l s
  exact @hZero (@hSig @nrm) (@hConj @o @b @l @s) (@hCo @nrm @tor @w @d)

end ArtinGalois.Fam.SecondHypotheses
