import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange.Koszul
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulPermutation
open CategoryTheory Limits _root_.ArtinAllFields.EF.Sh

variable {ι : Type} [Fintype ι] {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasBinaryBiproducts 𝒞]

theorem kosReindex_perm (σ : ι ≃ ι) : (Finset.univ.toList.map σ).Perm (Finset.univ.toList : List ι) :=
  (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).map σ.injective) (Finset.nodup_toList _)).2
    fun a => by simpa using ⟨σ.symm a, by simp⟩

theorem kosReindex_iso (A : Kos ι 𝒞) (σ : ι ≃ ι) : Nonempty (kos.obj (Kos.of A.C (A.U ∘ σ)) ≅ kos.obj A) := by
  have hU : (Kos.of A.C (A.U ∘ σ)).U = A.U ∘ σ := by
    simp only [Kos.of]
    exact if_pos fun i j => A.comm (σ i) (σ j)
  obtain ⟨E, -⟩ := PatchedBaseChange.cones_congr (Z := A) (Z' := Kos.of A.C (A.U ∘ σ)) (Iso.refl A.C) σ
    (fun a => by rw [hU]; exact (Category.comp_id _).trans (Category.id_comp _).symm) Finset.univ.toList
  obtain ⟨P⟩ := PatchedBaseChange.cones_perm (𝒞 := 𝒞) (kosReindex_perm σ)
  exact ⟨E.symm ≪≫ ⟨(P.hom.app A).1, (P.inv.app A).1, congrArg Subtype.val (P.hom_inv_id_app A),
    congrArg Subtype.val (P.inv_hom_id_app A)⟩⟩

end ArtinAllFieldsProofs.KoszulPermutation
