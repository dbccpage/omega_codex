import Gln.ArtinConjecture.GaloisFields.PadicGroups.Contragredient.Supercuspidal
import Gln.ArtinConjecture.GaloisFields.Adeles.HaarFactorization.Basic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.SupercuspidalGeneric
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyFunctionalEquation.LocalComponentVectors
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.IrreducibleTensor
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SupercuspidalWeights.IsomorphismInvariance
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.FiniteComponents.Uniqueness
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Existence02
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EllipticSupercuspidalDual
open ArtinGalois.FieldTowers ArtinGalois.PW

variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem split_of_mem {Tw : Tower2 k} {v : (places k).V} (hv : v.1 ∈ Tw.S) : (places k).split v := by
  have hsp : IsSplitPlace k v.1 := by
    rcases Finset.mem_union.1 hv with hd | hf
    · exact (Tw.splitD _ hd).1
    · exact (Tw.splitF _ hf).1
  exact hsp _ (ArtinGaloisProofs.GlobalFubiniFactorization.conjPl_conjOf v.1)

theorem mem_ex (Tw : Tower2 k) (i : Fam Tw) : ∃ t ∈ i.2.1, ∃ f, Tw.Member i.1 t f := by
  obtain ⟨t, ht, hF⟩ := i.2.2
  obtain ⟨f, hM⟩ := ht
  refine ⟨t, ?_, f, hM⟩
  rw [hF]
  refine ⟨⟨f, hM⟩, ?_⟩
  obtain ⟨m, hm, φ, hφ⟩ := f
  have hn : m = Tw.N := hM.1.1
  subst hn
  refine ⟨⟨Tw.N, hm, φ, hφ⟩, ⟨Tw.N, hm, φ, hφ⟩, rfl, rfl, hM, hM,
    ⟨fun z => (hφ.cen z).choose, fun z g => (hφ.cen z).choose_spec g, fun z g => (hφ.cen z).choose_spec g⟩,
    fun w _ => ?_⟩
  obtain ⟨σ, hσ⟩ := ArtinGaloisProofs.LocalComponentExistence₂.loc_ex ⟨Tw.N, hm, φ, hφ⟩ hM.1.2.2.1 w
  exact ⟨σ, σ, hσ, hσ, ArtinGaloisProofs.FormLocalComponentsFinite.loc_uniq hm hσ hσ⟩

end ArtinGaloisProofs.EllipticSupercuspidalDual
