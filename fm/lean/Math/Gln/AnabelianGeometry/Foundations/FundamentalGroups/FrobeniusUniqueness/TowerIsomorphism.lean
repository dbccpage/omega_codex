import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusUniqueness.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerMatching.FieldIsomorphismStatement

noncomputable section

namespace PadicSections
namespace G
namespace CurveSolutionUniqueness

open B

def UniquenessOfSolutionsNoModel : Prop :=
  ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l → 1 ≤ n →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (π : E →* HE.GK K)
    (c : Fin n → π.ker),
  ∀ (L A : Type) [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A] (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* π.ker) (mA : HE.GK K → L ≃+* L),
  ∀ (L' A' : Type) [Field L'] [Field A'] [Algebra (HE.Cl K) L'] [Algebra L' A']
    (S' : Fin n → HPlace (HE.Cl K) L') (al' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S') ≃ₜ* π.ker)
    (mA' : HE.GK K → L' ≃+* L'),
  IsMarkedCurveSolution l g π c L A S al mA → IsMarkedCurveSolution l g π c L' A' S' al' mA' → ¬ HasModel p L S →
  ∃ (e : ℕ) (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L' A' l (Set.range S'))
    (thL : L ≃+* L'),
    ((∀ x : HE.Cl K, thL (algebraMap _ L x) = algebraMap _ L' (x ^ (p ^ e))) ∨
      (∀ x : HE.Cl K, thL (algebraMap _ L (x ^ (p ^ e))) = algebraMap _ L' x)) ∧
    (∀ y : L, th (algebraMap L _ y) = algebraMap L' _ (thL y)) ∧
    (∀ i, (S' i).1 = (S i).1.comap thL.symm.toRingHom) ∧
    (∃ f : π.ker, ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (σ' : towerGaloisGroup₂ (HE.Cl K) L' A' l (Set.range S')),
      (∀ x, σ' x = th (σ (th.symm x))) → ((al' σ' : π.ker) : E) = f * (al σ : E) * f⁻¹) ∧
    ∀ (g₁ : HE.GK K) (y : L), thL (mA g₁ y) = mA' g₁ (thL y)

def InnerFormTowerIsomorphism : Prop := ∀ (p l : ℕ) (k L A k' L' A' : Type) [Field k] [Field L] [Algebra k L] [Field A]
    [Algebra L A] [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A']
    (S : Set (HPlace k L)) (S' : Set (HPlace k' L')) (Q : ℕ)
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S'), p.Prime → l ≠ p → CharP k p → CharP k' p →
    twMatch S S' Q ph ps al →
    ∃ (Th : twT k L A l S ≃+* twT k' L' A' l S') (th : L ≃+* L'),
      (∀ y : L, Th (algebraMap L _ y) = algebraMap L' _ (th y)) ∧
      (∀ c : k, ∃ c' : k', th (algebraMap k L c) = algebraMap k' L' c') ∧
      (∀ c' : k', ∃ c : k, th (algebraMap k L c) = algebraMap k' L' c') ∧
      (∀ σ x, al σ x = Th (σ (Th.symm x))) ∧
      ∀ (W : towerPlace k L A l S) (W' : towerPlace k' L' A' l S'), twOverSet k L S _ W.1 →
        (twStab W).map al.toMulEquiv.toMonoidHom = twStab W' →
        W'.1.comap (algebraMap L' _) = (W.1.comap (algebraMap L _)).comap th.symm.toRingHom

theorem solutionsDifferByFrobenius_of_noModel (h : UniquenessOfSolutionsNoModel) : SolutionsDifferByFrobenius := by
  intro p l n g hp hl hpl hn ka K _ _ _ _ _ hK E _ _ _ _ _ _ π _ _ c S₀ _ _ PL _ _ _ L A _ _ _ _ S al mA
    L' A' _ _ _ _ S' al' mA' hs hs' hm
  exact h p l n g hp hl hpl hn ka K hK E π c L A S al mA L' A' S' al' mA' hs hs' hm

end CurveSolutionUniqueness
end G
end PadicSections
