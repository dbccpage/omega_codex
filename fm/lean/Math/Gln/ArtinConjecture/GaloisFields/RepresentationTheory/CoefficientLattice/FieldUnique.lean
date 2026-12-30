import Gln.ArtinConjecture.GaloisFields.Lattices.CoefficientLattices.LatticeIsomorphism
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
set_option autoImplicit false
open NumberField Matrix ArtinSoluble ArtinSoluble.Z ArtinGalois.Z ArtinGalois.ZZ
noncomputable section
namespace ArtinGaloisProofs.LatticeSpanEmbeddingMatrix

theorem eUniq : ArtinGalois.CoefficientLatticeShape.AdelicEmbeddingExtensionUnique := by
  unfold ArtinGalois.CoefficientLatticeShape.AdelicEmbeddingExtensionUnique
  intro p _ B K _ σ e e' he he' h h'
  have hd : DenseRange (algebraMap K (ArtinGalois.Z.FiniteAdeles₈ K)) := AutomorphicRepresentationsGL.strongApproximation_finiteAdeles
  have := hd.equalizer he he' (funext fun x => by simp only [Function.comp_apply, h, h'])
  exact RingHom.ext (congrFun this)

end ArtinGaloisProofs.LatticeSpanEmbeddingMatrix
