import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.LocalSteps
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped IntermediateField
namespace ArtinAllFieldsProofs.KrasnerRealisation
variable {p : ℕ} [Fact p.Prime]

theorem exists_realises (𝒦' : ArtinSoluble.L.PField p) (h : FiniteDimensional ℚ_[p] 𝒦') :
    ∃ (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p), ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection.Realises 𝒦' k P j := by
  let j : CharactersWithLocalConditions.Qb →+* PadicAlgCl p := (IsAlgClosed.lift (R := ℚ) (S := CharactersWithLocalConditions.Qb) (M := PadicAlgCl p)).toRingHom
  obtain ⟨y, hy⟩ := LarsenPink.cofinal j 𝒦'
  obtain ⟨P, hP⟩ := PadicHodge.exists_P j
  refine ⟨ℚ⟮y⟯, P, j, ⟨⟨?_, PadicHodge.Ind.max hP, LarsenPink.Ind.mem hP⟩, hP, ?_⟩⟩
  · exact IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  · ext γ
    change γ ∈ PadicHodge.localGaloisComap j ℚ⟮y⟯ P ↔ _
    rw [LarsenPink.mem_localGaloisSubgroup_iff hP, CharactersWithLocalConditions.mem_Gal_adjoin, ← j.injective.eq_iff, PadicHodge.res_spec, hy,
      IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro a x hx
      have hle : ℚ_[p]⟮j y⟯ ≤ IntermediateField.fixedField (Subgroup.zpowers γ) := by
        rw [IntermediateField.adjoin_simple_le_iff, IntermediateField.mem_fixedField_iff]
        rintro _ ⟨m, rfl⟩
        exact MulAction.fixedBy_subset_fixedBy_zpow _ γ m a
      exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) γ (Subgroup.mem_zpowers γ)
    · intro a
      exact a _ (IntermediateField.mem_adjoin_simple_self _ _)

end ArtinAllFieldsProofs.KrasnerRealisation
