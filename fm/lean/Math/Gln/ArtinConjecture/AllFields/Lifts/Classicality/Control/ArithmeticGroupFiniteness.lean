import Gln.ArtinConjecture.AllFields.Lifts.Classicality.Control.CongruenceSubgroupHomology
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.FinitenessStatement
namespace ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl

theorem arithmeticGroup_orbits_finite : ArtinAllFieldsProofs.P3_11.FiniteDoubleCosetOrbits := fun _ _ _ _ _ o => CongruenceSubgroupHomology.classes o

theorem arithmeticGroup_homology_finite : ArtinAllFieldsProofs.P3_11.ArithmeticGroupHomologyFG := fun _ _ _ J c o g _ _ _ =>
  let e := (Homeomorph.mulLeft g).trans (.mulRight g⁻¹)
  CongruenceSubgroupHomology.homology (U := J.map (MulAut.conj g).toMonoidHom) (e.isOpenMap _ o) (c.image e.continuous)

end ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl
