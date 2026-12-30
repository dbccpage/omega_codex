import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DifferentialForms
import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.ParametricIntegral
import Gln.ArtinConjecture.GaloisFields.Analysis.ShuffleTriangulation.DifferentialForms

set_option autoImplicit false
open scoped Classical ContDiff

theorem ArtinGalois.Z.tri_holds : ArtinGalois.Z.Tri := by
  unfold ArtinGalois.Z.Tri ArtinGalois.Z.ForallFiniteDimensionalSets
  intro E _ _ _ O _ q q' β c hβ hc
  have hs : ArtinGalois.Z.Setup.simp = ArtinGaloisProofs.z6tri.cornerSimplex := rfl
  have hsh : ArtinGalois.Z.shuffleSimplex = ArtinGaloisProofs.z6tri.shuffleMap := rfl
  unfold ArtinGalois.Z.simplexFormIntegral
  rw [hs, hsh]
  rw [hs] at hc
  exact ArtinGaloisProofs.z6tri.tri_main q q' β c hβ hc

theorem ArtinGalois.Z.dominatedParametricIntegralSmooth_holds : ArtinGalois.Z.DominatedParametricIntegralSmooth := by
  unfold ArtinGalois.Z.DominatedParametricIntegralSmooth ArtinGalois.Z.ForallFiniteDimensionalSets
  intro E _ _ _ O hO F _ _ _ α _ μ f hs hm hb
  exact ArtinGaloisProofs.z6tri.dominatedParametricIntegralSmooth_core hO F f hs hm hb
