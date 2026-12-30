import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.SmoothModuleDefs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.KoszulPermutation.ConeScalars
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.KoszulPermutation
open CategoryTheory Limits _root_.ArtinAllFields.EF.Sh

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞] [HasBinaryBiproducts 𝒞]

def kosSmul (A : Kos ι 𝒞) (c : ι → R) : Kos ι 𝒞 := Kos.of A.C fun i => c i • A.U i

theorem kosSmul_U (A : Kos ι 𝒞) (c : ι → R) (i : ι) : (kosSmul A c).U i = c i • A.U i := by
  have h : ∀ i j, (c i • A.U i) ≫ (c j • A.U j) = (c j • A.U j) ≫ (c i • A.U i) := fun i j => by
    simp only [Linear.comp_smul, Linear.smul_comp, A.comm i j, smul_comm (c i) (c j)]
  simp only [kosSmul, Kos.of]
  rw [if_pos h]

theorem kos_smul_isog (A : Kos ι 𝒞) (c : ι → R) : ∃ (f : kos.obj (kosSmul A c) ⟶ kos.obj A) (g : kos.obj A ⟶ kos.obj (kosSmul A c)),
    f ≫ g = (∏ i, c i) • 𝟙 _ ∧ g ≫ f = (∏ i, c i) • 𝟙 _ := by
  obtain ⟨F, G, h₁, h₂, -, -⟩ := PermKosScale.cones_pair c (kosSmul A c) A (𝟙 A.C) (𝟙 A.C) 1
    ((Category.comp_id (𝟙 A.C)).trans (one_smul R (𝟙 A.C)).symm) ((Category.comp_id (𝟙 A.C)).trans (one_smul R (𝟙 A.C)).symm)
    (fun i => by rw [kosSmul_U]; exact (Category.comp_id (c i • A.U i)).trans (Category.id_comp _).symm)
    (fun i => by rw [kosSmul_U]; exact (Category.comp_id (c i • A.U i)).trans (Category.id_comp _).symm) Finset.univ.toList
  rw [one_mul, Finset.prod_map_toList] at h₁ h₂
  exact ⟨F, G, h₁, h₂⟩

theorem kos_smul_qIsog {G : Type} [Group G] (A : Kos ι (Rep.{0} R G)) (c : ι → R) :
    ∃ (f : kos.obj (kosSmul A c) ⟶ kos.obj A) (g : kos.obj A ⟶ kos.obj (kosSmul A c)),
      f ≫ g = (∏ i, c i) • 𝟙 _ ∧ g ≫ f = (∏ i, c i) • 𝟙 _ ∧ IsIsogenyQuasiIsoUpToScalar (∏ i, c i) f ∧ IsIsogenyQuasiIsoUpToScalar (∏ i, c i) g := by
  obtain ⟨f, g, fg, gf⟩ := kos_smul_isog A c
  exact ⟨f, g, fg, gf, PermKosScale.qIsog_of_strict _ f g fg gf, PermKosScale.qIsog_of_strict _ g f gf fg⟩

end ArtinAllFieldsProofs.KoszulPermutation
