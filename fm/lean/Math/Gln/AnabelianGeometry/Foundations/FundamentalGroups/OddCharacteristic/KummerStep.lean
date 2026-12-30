import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.KummerCoversStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

private theorem kummerStepLayer_fix (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (y : maximalProLExtension k L A l) :
    (IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y})).fixingSubgroup =
      stabilizerIn₂ H y := by
  have : IsGalois L (maximalProLExtension k L A l) := isGalois_proLTower k L A l Set.univ
  have hcl : IsClosed (H : Set (fullTowerGaloisGroup k L A l)) := Subgroup.isClosed_of_isOpen H hHo
  have hfixH : (fixedLayer H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  ext σ
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hσ
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · rw [← hfixH, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hσ x (IntermediateField.subset_adjoin _ _ (Or.inl hx))
    · rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact hσ y (IntermediateField.subset_adjoin _ _ (Or.inr rfl))
  · intro hσ x hx
    have hle : IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}) ≤
        IntermediateField.fixedField (stabilizerIn₂ H y) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro s (hs | hs)
      · exact IntermediateField.fixedField_antitone inf_le_left hs
      · rw [Set.mem_singleton_iff] at hs
        subst hs
        rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
        intro τ hτ
        have h2 : τ ∈ MulAction.stabilizer (fullTowerGaloisGroup k L A l) s := (Subgroup.mem_inf.1 hτ).2
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at h2
        exact h2
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) σ hσ

theorem kummerStepLayer_gen (H : Subgroup (fullTowerGaloisGroup k L A l)) (hHo : IsOpen (H : Set (fullTowerGaloisGroup k L A l)))
    (y : maximalProLExtension k L A l) :
    IsOpen (stabilizerIn₂ H y : Set (fullTowerGaloisGroup k L A l)) ∧
      fixedLayer (stabilizerIn₂ H y) = IntermediateField.adjoin L ((fixedLayer H : Set (maximalProLExtension k L A l)) ∪ {y}) := by
  have : IsGalois L (maximalProLExtension k L A l) := isGalois_proLTower k L A l Set.univ
  have hfix := kummerStepLayer_fix H hHo y
  refine ⟨?_, ?_⟩
  · have hint : IsIntegral L y := Algebra.IsIntegral.isIntegral y
    have : FiniteDimensional L (IntermediateField.adjoin L {y}) :=
      IntermediateField.adjoin.finiteDimensional hint
    have ho := IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin L {y})
    have hle : (IntermediateField.adjoin L {y}).fixingSubgroup ≤
        MulAction.stabilizer (fullTowerGaloisGroup k L A l) y := by
      intro σ hσ
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ y
        (IntermediateField.mem_adjoin_simple_self _ y)
    have hso : IsOpen ((MulAction.stabilizer (fullTowerGaloisGroup k L A l) y : Subgroup _) :
        Set (fullTowerGaloisGroup k L A l)) := Subgroup.isOpen_mono hle ho
    show IsOpen ((H ⊓ MulAction.stabilizer (fullTowerGaloisGroup k L A l) y : Subgroup _) : Set (fullTowerGaloisGroup k L A l))
    rw [Subgroup.coe_inf]
    exact IsOpen.inter hHo hso
  · show IntermediateField.fixedField (stabilizerIn₂ H y) = _
    rw [← hfix, InfiniteGalois.fixedField_fixingSubgroup]

end

theorem kummerStepLayer_holds : KummerStepLayer := by
  intro p l k L A _ _ _ _ _ _ _ _ _ H hHo j y h _
  exact kummerStepLayer_gen H hHo y

end G
end PadicSections

end
