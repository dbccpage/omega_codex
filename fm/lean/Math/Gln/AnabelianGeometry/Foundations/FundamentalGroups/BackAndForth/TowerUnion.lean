import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.FiniteRamification

noncomputable section

namespace PadicSections
namespace G

open B

def FullTowerEqUnion : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : ℕ → Set (HPlace k L)), twBase k L A l → (∀ j, S j ⊆ S (j + 1)) → (∀ V, ∃ j, V ∈ S j) →
    ∀ y : A, y ∈ twT k L A l Set.univ → ∃ j, y ∈ twT k L A l (S j)

theorem exists_finite_subset_of_chain_cover {X : Type} (S : ℕ → Set X) (hS : ∀ j, S j ⊆ S (j + 1))
    (hall : ∀ V, ∃ j, V ∈ S j) (F : Set X) (hF : F.Finite) : ∃ j, F ⊆ S j := by
  have hmono : Monotone S := monotone_nat_of_le_succ hS
  choose J hJ using hall
  refine ⟨hF.toFinset.sup J, fun V hV => hmono ?_ (hJ V)⟩
  exact Finset.le_sup (f := J) (hF.mem_toFinset.2 hV)

theorem twUnramOff_of_subset {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
    {F S : Set (HPlace k L)} (hFS : F ⊆ S) {E : IntermediateField L A}
    (h : twUnramOff k L A F E) : twUnramOff k L A S E := by
  intro W hW hk hnot
  exact h W hW hk fun ⟨V, hV, he⟩ => hnot ⟨V, hFS hV, he⟩

theorem fullTowerEqUnion_holds : FullTowerEqUnion := by
  intro k L A _ _ _ _ _ l S hb hS hall y hy
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hy
  have hF : ∀ i ∈ s, ∃ F : Set (HPlace k L), F.Finite ∧ twUnramOff k L A F i.1 := fun i _ =>
    finiteRamification_holds k L A hb.1 hb.2.1 i.1 i.2.1 i.2.2.1
  choose! G hGf hGu using hF
  have hfin : (⋃ i ∈ s, G i).Finite := s.finite_toSet.biUnion fun i hi => hGf i hi
  obtain ⟨j, hj⟩ := exists_finite_subset_of_chain_cover S hS hall _ hfin
  refine ⟨j, ?_⟩
  refine (iSup₂_le fun i hi => ?_ : (⨆ i ∈ s, i.1) ≤ twT k L A l (S j)) hs
  refine le_iSup (fun E : {E : IntermediateField L A // FiniteDimensional L E ∧ IsGalois L E ∧
      (∃ a : ℕ, Module.finrank L E = l ^ a) ∧ twUnramOff k L A (S j) E} => E.1)
    ⟨i.1, i.2.1, i.2.2.1, i.2.2.2.1, twUnramOff_of_subset ?_ (hGu i hi)⟩
  exact fun V hV => hj (Set.mem_biUnion hi hV)

end G
end PadicSections

end
