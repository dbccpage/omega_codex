import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.RestrictionKernel.UnramifiedCriterion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.GaloisOverBase
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem galois_layer_le_tower_of_fixed_by_stabilizers (hU : TowerUnramifiedOutside) (hB : twBase k L A l) {S S' : Set (HPlace k L)}
    (_hSS : S ⊆ S') (N : IntermediateField L (twT k L A l S')) [FiniteDimensional L N]
    [IsGalois L N]
    (hfix : ∀ W : towerPlace k L A l S', (∃ V ∈ S' \ S, W.1.comap (algebraMap L _) = V.1) →
      ∀ u ∈ twStab W, ∀ y ∈ N, u y = y) :
    N.map (twT k L A l S').val ≤ twT k L A l S := by
  have : IsGalois L (twT k L A l S') := tower_isGalois k L A l S'
  have hEK : N.map (twT k L A l S').val ≤ twT k L A l S' := by
    rintro _ ⟨z, _, rfl⟩; exact z.2
  let e := IntermediateField.equivMap N (twT k L A l S').val
  have fdE : FiniteDimensional L (N.map (twT k L A l S').val) := Module.Finite.equiv e.toLinearEquiv
  have galE : IsGalois L (N.map (twT k L A l S').val) := IsGalois.of_algEquiv e
  have deg : ∃ a : ℕ, Module.finrank L (N.map (twT k L A l S').val) = l ^ a := by
    rw [← e.toLinearEquiv.finrank_eq, IntermediateField.finrank_eq_fixingSubgroup_index (L := N)]
    exact towerGroup_open_normal_index_eq_pow k L A l S' hB.2.2.2.2.1 N.fixingSubgroup
      ((InfiniteGalois.normal_iff_isGalois N).2 inferInstance)
      (IntermediateField.fixingSubgroup_isOpen N)
  have unr : twUnramOff k L A S (N.map (twT k L A l S').val) := by
    intro WE hne hk hoff
    by_cases hov : twOverSet k L S' _ WE
    · obtain ⟨V, hV, hWV⟩ := hov
      have hVS : V ∉ S := fun h => hoff ⟨V, h, hWV⟩
      apply inertia_eq_singleton_one_of_stabilizer_restrict hEK WE
      intro W hW u hu
      have hne' : W ≠ ⊤ := by
        intro ht; apply hne; rw [← hW, ht]
        ext x
        exact iff_of_true (ValuationSubring.mem_top _) (ValuationSubring.mem_top _)
      have hk' : ∀ c : k, algebraMap L (twT k L A l S') (algebraMap k L c) ∈ W := by
        intro c
        have := hk c
        rw [← hW, valuationSubringTrace_mem, valuationSubringTrace_alg] at this
        exact this
      let W' : towerPlace k L A l S' := ⟨W, hne', hk'⟩
      have hW'V : W'.1.comap (algebraMap L _) = V.1 := by
        rw [← hWV, ← hW]; exact (valuationSubringTrace_L hEK W).symm
      refine (restrictNormalOfLE_ker hEK u).2 fun y y' hy => ?_
      obtain ⟨z, hz, hzy⟩ := y.2
      have : y' = z := Subtype.ext (by rw [hy]; exact hzy.symm)
      rw [this, hfix W' ⟨V, ⟨hV, hVS⟩, hW'V⟩ u hu z hz]
    · exact ((hU k L A l S' hB).1 _ hEK fdE).1 WE hne hk hov
  unfold twT
  exact le_iSup_of_le (⟨N.map (twT k L A l S').val, fdE, galE, deg, unr⟩ :
    {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A S E}) le_rfl

end G
end PadicSections

end
