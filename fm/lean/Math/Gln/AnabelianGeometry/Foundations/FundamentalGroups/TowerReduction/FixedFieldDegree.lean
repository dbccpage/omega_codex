import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerReduction.RangeStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

theorem openSubgroupFixedFieldFinite_holds : OpenSubgroupFixedFieldFinite := by
  intro k L A _ _ _ _ _ l S N d hN hd hd0
  have hG : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set F := IntermediateField.fixedField N with hF
  have hfix : F.fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, Subgroup.isClosed_of_isOpen N hN⟩
  have hr : Module.finrank L F = d := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index, hfix, hd]
  haveI : FiniteDimensional L F := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq L F hr
  refine ⟨fun i => (b i : twT k L A l S), fun i σ hσ => ?_, ?_⟩
  · exact (IntermediateField.mem_fixedField_iff N _).1 (b i).2 σ hσ
  · exact b.linearIndependent.map' F.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)

theorem towerElementFixedByOpenSubgroup_holds : TowerElementFixedByOpenSubgroup := by
  intro k L A _ _ _ _ _ l S x
  have hG : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  set E := IntermediateField.adjoin L ({x} : Set (twT k L A l S)) with hE
  haveI : FiniteDimensional L E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have hx : x ∈ E := IntermediateField.mem_adjoin_simple_self L x
  refine ⟨E.fixingSubgroup, E.fixingSubgroup.index, IntermediateField.fixingSubgroup_isOpen E,
    fun σ hσ => (IntermediateField.mem_fixingSubgroup_iff E σ).1 hσ x hx, rfl, ?_, ?_⟩
  · rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  · intro s hs hli
    have hmem : ∀ i, s i ∈ E := by
      intro i
      have : s i ∈ IntermediateField.fixedField E.fixingSubgroup :=
        (IntermediateField.mem_fixedField_iff _ _).2 (fun σ hσ => hs i σ hσ)
      rwa [InfiniteGalois.fixedField_fixingSubgroup] at this
    let s' : Fin (E.fixingSubgroup.index + 1) → E := fun i => ⟨s i, hmem i⟩
    have hli' : LinearIndependent L s' := LinearIndependent.of_comp E.val.toLinearMap hli
    have := hli'.fintype_card_le_finrank
    rw [Fintype.card_fin, IntermediateField.finrank_eq_fixingSubgroup_index] at this
    omega

end G
end PadicSections
