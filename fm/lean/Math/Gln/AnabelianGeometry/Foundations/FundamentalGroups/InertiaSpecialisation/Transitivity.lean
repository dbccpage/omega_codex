import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaSpecialisation.GroupCriterion
import Gln.AnabelianGeometry.Foundations.Valuations.Conjugacy.Transitivity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B GenusZeroSpecialisation HR MoebiusChainField ChainFixerTower

theorem traceStableMemInertiaMulFixer_holds : TraceStableMemInertiaMulFixer := by
  intro k _ p l n a _ i Wb _ s z Sz _ hag
  by_cases hz : z ∈ (MarkedLineTower l a : IntermediateField _ _)
  · set y0 : MarkedLineTower l a := ⟨z, hz⟩
    set F0 := IntermediateField.adjoin (RatFunc k) ({y0} : Set (MarkedLineTower l a))
    haveI : IsGalois (RatFunc k) (MarkedLineTower l a) :=
      isGalois_proLTower k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS a)
    haveI : IsGalois F0 (MarkedLineTower l a) := IsGalois.tower_top_of_isGalois (RatFunc k) F0 (MarkedLineTower l a)
    have hF0 : ∀ x : MarkedLineTower l a, x ∈ F0 →
        (x : AlgebraicClosure (RatFunc k)) ∈ IntermediateField.adjoin (RatFunc k) {z} := by
      intro x hx
      have hle : F0 ≤ (IntermediateField.adjoin (RatFunc k) {z}).comap (MarkedLineTower l a).val := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact IntermediateField.subset_adjoin _ _ rfl
      exact hle hx
    let W2 : ValuationSubring (MarkedLineTower l a) := Wb.1.comap (s : MarkedLineTower l a ≃ₐ[RatFunc k] MarkedLineTower l a).toAlgHom.toRingHom
    have hW2 : ∀ x, x ∈ W2 ↔ s x ∈ Wb.1 := fun x => Iff.rfl
    have hc : Wb.1.comap (algebraMap F0 (MarkedLineTower l a)) = W2.comap (algebraMap F0 (MarkedLineTower l a)) := by
      ext x
      rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, hW2]
      exact (hag _ (hF0 _ x.2)).symm
    obtain ⟨ρ, hρ⟩ := ValConjTrans.trans (M := F0) Wb.1 W2 hc
    let ν : MarkedLineGaloisGroup l a := ρ.restrictScalars (RatFunc k)
    have hν : ∀ x, ν x = ρ x := fun x => rfl
    refine ⟨s * ν⁻¹, ?_, ν, ?_, by group⟩
    · intro x
      have h1 := hρ (ν⁻¹ x)
      rw [← hν, show ν (ν⁻¹ x) = x from AlgEquiv.apply_symm_apply ν x, hW2] at h1
      exact h1.symm
    · intro hz'
      have hy0 : y0 ∈ F0 := IntermediateField.subset_adjoin _ _ rfl
      exact ρ.commutes ⟨y0, hy0⟩
  · refine ⟨1, (twStab Wb).one_mem, s, fun h => absurd h hz, by simp⟩

end G
end PadicSections
