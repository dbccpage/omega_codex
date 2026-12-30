import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.NakayamaFibreSupport
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.MappingCone
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open CategoryTheory

theorem endo_locus {R : Type} [CommRing R] [IsNoetherianRing R] {Q : ArtinAllFields.OperatorCalculus.Cx R} (hQ : FinFree Q) (φ : Q ⟶ Q) :
    ∃ I : Ideal R, ∀ (K : Type) [Field K] (g : R →+* K),
      (∃ n : ℤ, ¬ Function.Bijective (HomologicalComplex.homologyMap ((ArtinAllFields.OperatorCalculus.tens g).cx.map φ) n).hom) ↔
        I ≤ RingHom.ker g := by
  obtain ⟨I, hI⟩ := fibre_support (Cone.finFree_cone hQ φ)
  refine ⟨I, fun K _ g => ?_⟩
  rw [Cone.nontrivial_homology_iff, ← hI K g]
  exact exists_congr fun n => (Cone.homology_coeff_cone (ArtinAllFields.OperatorCalculus.tens g) φ n).symm

end ArtinAllFieldsProofs.InducedTowerSupport
