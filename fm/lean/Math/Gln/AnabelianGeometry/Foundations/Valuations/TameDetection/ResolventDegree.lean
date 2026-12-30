import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.Resolvents
import Gln.AnabelianGeometry.Foundations.Valuations.TameDetection.ResolventDegreeStatement

namespace PadicSections
namespace G

theorem resolventDegreeBound_holds : ResolventDegreeBound := by
  intro E A _ _ _ r a ζ ha hζ
  classical
  let S : Set A := (minpoly E a).rootSet A ∪ {ζ}
  have hSf : S.Finite := ((minpoly E a).rootSet_finite A).union (Set.finite_singleton ζ)
  have : Finite S := hSf.to_subtype
  have hSi : ∀ x ∈ S, IsIntegral E x := by
    rintro x (hx | hx)
    · rw [Polynomial.mem_rootSet] at hx
      exact ⟨minpoly E a, minpoly.monic ha, by rw [← Polynomial.aeval_def]; exact hx.2⟩
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hζ
  let F := IntermediateField.adjoin E S
  have : FiniteDimensional E F := IntermediateField.finiteDimensional_adjoin hSi
  refine ⟨Module.finrank E F, fun g k => ?_⟩
  have hζF : ζ ∈ F := IntermediateField.subset_adjoin E S (Or.inr rfl)
  have hroot : ∀ i : ℕ, (g ^ i) a ∈ F := by
    intro i
    apply IntermediateField.subset_adjoin E S
    left
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero ha, ?_⟩
    rw [show (g ^ i) a = (g ^ i).toAlgHom a from rfl, Polynomial.aeval_algHom_apply,
      minpoly.aeval, map_zero]
  have hxF : EigenvalueResolvent g r a (ζ ^ k) ∈ F := by
    unfold EigenvalueResolvent
    refine F.sum_mem fun i _ => F.mul_mem (pow_mem (inv_mem (pow_mem hζF k)) i) (hroot i)
  have hint : IsIntegral E (⟨_, hxF⟩ : F) := IsIntegral.of_finite E _
  refine ⟨by simpa using hint.algebraMap (B := A), ?_⟩
  rw [← IntermediateField.minpoly_eq (⟨_, hxF⟩ : F)]
  exact minpoly.natDegree_le _

end G
end PadicSections
