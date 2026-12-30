import Gln.ArtinConjecture.GaloisFields.Statements.EtaleLocalStructure.FinitenessAndEtale
import Gln.ArtinConjecture.GaloisFields.Algebra.EtaleAlgebras.EtaleOverReduced

set_option autoImplicit false
open scoped TensorProduct

theorem ArtinGalois.Fam.etaleBaseChangeReduced_holds : ArtinGalois.Fam.EtaleBaseChangeReduced := by
  unfold ArtinGalois.Fam.EtaleBaseChangeReduced
  intro A A' R _ _ _ _ _ _ _
  have : IsReduced (R ⊗[A] A') := ArtinGaloisProofs.f6_63red.red_etale R (R ⊗[A] A')
  exact isReduced_of_injective (Algebra.TensorProduct.comm A A' R)
    (Algebra.TensorProduct.comm A A' R).injective
