import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionCharZero.SubfieldModelStatements

namespace PadicSections
namespace K

open Cardinal

theorem RC0Sub_main : ExistsSmallAlgClosedSubfield := by
  intro k _ _ _ S
  let K1 : IntermediateField ℚ k := IntermediateField.adjoin ℚ (S : Set k)
  let k0 : IntermediateField K1 k := algebraicClosure K1 k
  have hK1 : #K1 ≤ ℵ₀ := by
    refine (IntermediateField.cardinalMk_adjoin_le ℚ (S : Set k)).trans ?_
    have h1 : #ℚ ≤ ℵ₀ := Cardinal.mk_le_aleph0
    have h2 : #(S : Set k) ≤ ℵ₀ := (Set.Finite.countable (Finset.finite_toSet S)).le_aleph0
    exact sup_le (sup_le h1 h2) le_rfl
  have htf : Module.IsTorsionFree K1 k0 := DivisionSemiring.to_moduleIsTorsionFree
  have halg : Algebra.IsAlgebraic K1 k0 := algebraicClosure.isAlgebraic K1 k
  have hk0 : #k0 ≤ ℵ₀ := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max K1 k0).trans ?_
    exact max_le hK1 le_rfl
  have hac : IsAlgClosed k0 := IsAlgClosure.isAlgClosed K1
  have hc0 : CharZero k0 := RingHom.charZero (algebraMap k0 k)
  refine ⟨k0, inferInstance, hac, hc0, inferInstance, hk0.trans aleph0_le_continuum, ?_⟩
  intro s hs
  have hsK1 : s ∈ K1 := IntermediateField.subset_adjoin ℚ (S : Set k) hs
  have hsk0 : s ∈ k0 := by
    rw [mem_algebraicClosure_iff]
    exact isAlgebraic_algebraMap (⟨s, hsK1⟩ : K1)
  exact ⟨⟨s, hsk0⟩, rfl⟩

end K
end PadicSections
