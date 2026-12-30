import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulTriangularChange
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulReindex
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.KoszulNullHomotopy
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation
open CategoryTheory Limits _root_.ArtinAllFields.EF.Sh

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [HasBinaryBiproducts 𝒞]

theorem kos_triangle (C : CochainComplex 𝒞 ℤ) (f g : ι → (C ⟶ C)) (c : ι → R) (rank : ι → ℕ) (S : ι → Finset ι)
    (s : ι → ι → (C ⟶ C)) (hf : ∀ i j, f i ≫ f j = f j ≫ f i) (hg : ∀ i j, g i ≫ g j = g j ≫ g i)
    (hfg : ∀ i j, f i ≫ g j = g j ≫ f i) (hsf : ∀ i k j, s i k ≫ f j = f j ≫ s i k) (hsg : ∀ i k j, s i k ≫ g j = g j ≫ s i k)
    (hS : ∀ i, ∀ k ∈ S i, rank i < rank k) (e : ∀ i, f i = c i • g i + ∑ k ∈ S i, s i k ≫ f k) :
    ∃ (F : kos.obj (Kos.of C f) ⟶ kos.obj (Kos.of C g)) (G : kos.obj (Kos.of C g) ⟶ kos.obj (Kos.of C f)),
      F ≫ G = (∏ i, c i) • 𝟙 _ ∧ G ≫ F = (∏ i, c i) • 𝟙 _ :=
  KosTriK.kos_triangle_core C f g c rank S s hf hg hfg hsf hsg hS e

theorem kos_reindex (A : Kos ι 𝒞) (σ : ι ≃ ι) : Nonempty (kos.obj (Kos.of A.C (A.U ∘ σ)) ≅ kos.obj A) :=
  kosReindex_iso A σ

theorem kos_htpy_smul (A : Kos ι 𝒞) (T : A ⟶ A) (l : R) (s : ι → (A ⟶ A)) (e : T.1 = l • 𝟙 _ + ∑ i, (s i).1 ≫ A.U i) :
    Nonempty (Homotopy (kos.map T) (l • 𝟙 _)) :=
  KosHtpy.kos_htpy A T l s e

end ArtinAllFieldsProofs.KoszulPermutation
