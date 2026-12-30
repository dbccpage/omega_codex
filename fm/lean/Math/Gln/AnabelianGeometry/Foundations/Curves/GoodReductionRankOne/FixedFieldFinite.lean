import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.UniqueGoodRingStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

def UnramifiedKernelIsOpen : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N → IsOpen (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S)))

theorem grdOne2N0_of (hA : UnramifiedKernelIsOpen) : UnramifiedLayerFinite := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN
  have hlk : (l : k₁) ≠ 0 := by
    intro h
    rw [CharP.cast_eq_zero_iff k₁ p] at h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  have hb : twBase k₁ L A l := ⟨inferInstance, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  have hGal : IsGalois L (twT k₁ L A l (Set.range S)) := (galois_towerGroup_isProL k₁ L A l (Set.range S) hb).1
  have hHc : IsClosed (grdOneH N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) := IntermediateField.fixingSubgroup_isClosed N
  have hle0 : grdOneH0 (l := l) N ≤ grdOneH N := by
    unfold grdOneH0
    refine Subgroup.topologicalClosure_minimal _ ?_ hHc
    rw [Subgroup.closure_le]
    rintro x ((⟨h, hh, rfl⟩ | ⟨a, ha, b, hb', rfl⟩) | ⟨hx, -⟩)
    · exact pow_mem hh l
    · exact mul_mem (mul_mem (mul_mem ha hb') (inv_mem ha)) (inv_mem hb')
    · exact hx
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff N σ).1 (hle0 hσ) x hx
  · let H0c : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) := ⟨grdOneH0 (l := l) N, Subgroup.isClosed_topologicalClosure _⟩
    have e : (IntermediateField.fixedField H0c.toSubgroup).fixingSubgroup = H0c.toSubgroup :=
      InfiniteGalois.fixingSubgroup_fixedField H0c
    have hop : IsOpen (IntermediateField.fixedField H0c.toSubgroup).fixingSubgroup.carrier := by
      rw [e]
      exact hA hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN
    exact (InfiniteGalois.isOpen_iff_finite _).1 hop

end G
end PadicSections
