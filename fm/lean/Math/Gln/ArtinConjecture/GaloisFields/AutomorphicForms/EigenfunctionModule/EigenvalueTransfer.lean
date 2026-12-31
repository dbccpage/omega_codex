import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalVectors.InverseRootsEigenvalue
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
set_option autoImplicit false
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.Mo
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

theorem eigenfunctionTransportClaim_holds : ArtinGalois.AutomorphicHeckeAnalysis.Mo.EigenfunctionTransportClaim := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Mo.EigenfunctionTransportClaim EigenfunctionTransportInverseRoots
  intro k _ _ _ r Z hr e Sg x φ he hx
  obtain ⟨-, hjF, -⟩ := RamanujanSelberg.isoB k r e he
  have hinv : ∀ (v : RamanujanSelberg.Pl k) (g : GL (Fin r) (v.adicCompletion k)), e.symm (AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v g) = RamanujanSelberg.finitePlaceEmbedding v g :=
    fun v g => by rw [← hjF v g]; exact e.symm_apply_apply _
  intro v hv
  obtain ⟨hex, hK, hH⟩ := hx.2 v hv
  refine ⟨fun y hy g => ?_, fun y g => ?_⟩
  · show φ (e.symm (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v y)) = φ (e.symm g)
    rw [map_mul, hinv]
    exact hK y hy _
  · have h1 : (∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v r) ((y : GL (Fin r) (v.adicCompletion k)) : _ ⧸ RamanujanSelberg.KO v r),
        φ (e.symm (g * AutomorphicRepresentationsGL.finitePlaceEmbeddingGL v h.out))) = RamanujanSelberg.hecke v y φ (e.symm g) := by
      unfold RamanujanSelberg.hecke
      refine finsum_mem_congr rfl fun h _ => ?_
      rw [map_mul, hinv]
    rw [h1, hH]
    congr 1
    apply ArtinGalois.AutomorphicHeckeAnalysis.CapelliGelfandInvariants.sphericalEigenvalue_inverseRoots_holds
    · intro i
      unfold inverseRootsAt
      rw [dif_pos hex]
      exact inv_ne_zero (hex.choose_spec.1 i)
    · intro m
      unfold inverseRootsAt
      simp only [dif_pos hex, inv_inv]
      exact hex.choose_spec.2 m

end ArtinGalois.AutomorphicHeckeAnalysis.Mo
