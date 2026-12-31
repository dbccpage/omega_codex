import Gln.ArtinConjecture.GaloisFields.Statements.MainTheorems.StrongArtinDedekind
set_option autoImplicit false
open NumberField DworkFamily.St ArtinGalois.Aut
noncomputable section
namespace ArtinGalois.Top

theorem kTLayer_holds : GaloisOverRatIsLayer := by
  intro F hfd hgal
  haveI : FiniteDimensional ℚ F := hfd
  haveI hb : NumberField ((⊥ : Fld) : IntermediateField ℚ Qb) :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  refine ⟨⊥, F, hb, ?_, bot_le, ?_, hgal⟩
  · exact IsTotallyReal.ofRingEquiv (IntermediateField.botEquiv ℚ Qb).symm.toRingEquiv
  · have e : (CharactersWithLocalConditions.Gal F).subgroupOf (CharactersWithLocalConditions.Gal F) = ⊤ := Subgroup.subgroupOf_self _
    refine ⟨le_rfl, hfd, ⟨by rw [e]; infer_instance, ?_⟩⟩
    have : Subsingleton (CharactersWithLocalConditions.Gal F ⧸ (CharactersWithLocalConditions.Gal F).subgroupOf (CharactersWithLocalConditions.Gal F)) := by
      rw [e]; exact QuotientGroup.subsingleton_quotient_top
    infer_instance

end ArtinGalois.Top
