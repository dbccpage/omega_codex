import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.FrobeniusRoots.RootExistence
set_option autoImplicit false
namespace ArtinGalois.ReciprocityTheoremAssembly

theorem r11_3_holds : SplitFrobeniusRootsExist := fun hAlg _ _ _ _ _ _ _ _ a hlev _ w hw g hg =>
  ArtinGaloisProofs.ReflectProductPolynomial.core hAlg a hlev w hw g hg

end ArtinGalois.ReciprocityTheoremAssembly
