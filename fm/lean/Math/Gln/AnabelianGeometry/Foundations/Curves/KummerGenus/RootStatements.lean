import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerGenus.Generators
import Gln.AnabelianGeometry.Foundations.Curves.PositiveGenusReductions.Finiteness
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.PlaceConjugacy

noncomputable section

namespace PadicSections
namespace G

open B

def ExistsKummerRootsInTower : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ f : Nˣ, HasDivisibleDivisor (k₁ := k₁) l N f → ∃ y : twT k₁ L A l (Set.range S), y ^ l = ((f : N) : twT k₁ L A l (Set.range S))

def UnramifiedKernelFixesRoots : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ f : Nˣ, HasDivisibleDivisor (k₁ := k₁) l N f → ∀ y : twT k₁ L A l (Set.range S), y ^ l = ((f : N) : twT k₁ L A l (Set.range S)) →
    y ∈ IntermediateField.fixedField (grdOneH0 (l := l) N)

def FixingRootsMemUnramifiedKernel : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ (m : ℕ) (f : Fin m → Nˣ), (∀ i, HasDivisibleDivisor (k₁ := k₁) l N (f i)) →
    (letI := (grdOneIota (k₁ := k₁) N).toAlgebra; SpansDivisibleFunctionsModPowers k₁ l f) →
  ∀ y : Fin m → twT k₁ L A l (Set.range S), (∀ i, y i ^ l = ((f i : N) : twT k₁ L A l (Set.range S))) →
  ∀ σ ∈ grdOneH N, (∀ i, σ (y i) = y i) → σ ∈ grdOneH0 (l := l) N

theorem kummerRootsGenerateUnramifiedLayer_of_le_of_ge (hR : ExistsKummerRootsInTower) (hLe : UnramifiedKernelFixesRoots)
    (hGe : FixingRootsMemUnramifiedKernel) : KummerRootsGenerateUnramifiedLayer := by
  intro hP p l n g hp hl hpl k₁ L A _ _ _ _ _ _ _ hfin S hC hG O hO hIn N hN m f hd hind hspan
  have := hN
  have := GenBCResConj.isGalois_proEllTower k₁ L A l (Set.range S)
  choose y hy using fun i => hR hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN (f i) (hd i)
  refine ⟨y, hy, le_antisymm ?_ ?_⟩
  · refine sup_le ?_ ?_
    · intro x hx
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (grdOne2R4Fin_leLayerGroup N hσ) x hx
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, -, rfl⟩
      exact hLe hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN (f j) (hd j) (y j) (hy j)
  · have hcl : IsClosed (grdOneH0 (l := l) N : Set (towerGaloisGroup₂ k₁ L A l (Set.range S))) :=
      Subgroup.isClosed_topologicalClosure _
    have hfix := InfiniteGalois.fixingSubgroup_fixedField
      (⟨grdOneH0 (l := l) N, hcl⟩ : ClosedSubgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)))
    rw [← InfiniteGalois.fixedField_fixingSubgroup (kummerLayer N y m)]
    apply IntermediateField.fixedField_antitone
    intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    have hσN : σ ∈ grdOneH N := by
      rw [grdOneH, IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      exact hσ x (le_sup_left (a := N) hx)
    have hσy : ∀ i, σ (y i) = y i := fun i => hσ _ (le_sup_right (b := IntermediateField.adjoin L _)
      (IntermediateField.subset_adjoin L _ ⟨i, i.2, rfl⟩))
    exact hGe hP p l n g hp hl hpl k₁ L A hfin S hC hG O hO hIn N hN m f hd hspan y hy σ hσN hσy

end G
end PadicSections
