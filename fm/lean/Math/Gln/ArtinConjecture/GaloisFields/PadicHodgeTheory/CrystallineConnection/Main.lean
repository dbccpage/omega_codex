import Gln.ArtinConjecture.GaloisFields.Statements.CrystallineConnection.ApproximateEquality
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.Reflexivity
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.RankOneLattices
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.Twist
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineConnection.DirectSum
set_option autoImplicit false

namespace ArtinGalois.Loc

theorem approxFacts_holds : ApproxFacts where
  refl := by
    intro p n _ k P U t h
    exact ArtinGaloisProofs.B3approx.approx_refl t h
  symm := by
    intro p n _ k P U U' t a
    exact ArtinGaloisProofs.B3approx.approx_symm t a
  trans := by
    intro p n _ k P U U' U'' t a b
    exact ArtinGaloisProofs.B3approx.approx_trans t a b
  sum := by
    intro p n m _ k P U U' V V' W W' t a b s s'
    exact ArtinGaloisProofs.B3approx.approx_sum t a b s s'
  twist := by
    intro p n _ k P U U' χ χ' t a b
    exact ArtinGaloisProofs.B3approx.approx_twist t a b
  big := by
    intro p n _ k P U U' ρ ρ' t a hU hU' l l'
    exact ArtinGaloisProofs.B3approx.approx_big t a hU hU' l l'
  res := by
    intro p n _ k k' P ρ ρ' X X' t le f c
    exact ArtinGaloisProofs.B3approx.connect_res t le f X X' c
  chars := by
    intro p _ k P χ χ' t h h' w
    exact ArtinGaloisProofs.B3approx.approx_chars t h h' w

theorem approxRelationFacts_holds : ApproxRelationFacts := approxFacts_holds

end ArtinGalois.Loc
