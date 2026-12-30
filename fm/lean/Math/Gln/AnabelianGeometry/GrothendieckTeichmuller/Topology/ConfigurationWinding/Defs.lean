import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.CompletionLemmas.Part10
import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.ProfiniteCompletion.Part02

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace WindingAndOrder

def WDa : Prop := ∀ (X : Type) [TopologicalSpace X] (f : C(X, ℂ)), (∀ x, f x ≠ 0) → ∃ w, IsWindingHom f w

def WDb : Prop := ∀ (X : Type) [TopologicalSpace X] (f : C(X, ℂ)), (∀ x, f x ≠ 0) →
    (∀ w w' x, IsWindingHom f w → IsWindingHom f w' → ∀ p ∈ ProfiniteFundamentalGroup x, w p = w' p) ∧
    ∀ (f' : C(X, ℂ)) w w' w'' x, (∀ x, f' x ≠ 0) → IsWindingHom f w → IsWindingHom f' w' → IsWindingHom (f * f') w'' →
      ∀ p ∈ ProfiniteFundamentalGroup x, w'' p = w p * w' p

def WDc : Prop := ∀ (I : Type) [Finite I] (i j k l : I), i ≠ j → k ≠ l → (∃ w, IsRatioWinding i j k l w) ∧
  ∀ w, IsRatioWinding i j k l w →
    (∀ w' a, IsRatioWinding i j k l w' → ∀ p ∈ ProfiniteFundamentalGroup a, w p = w' p) ∧
    ∀ A a t, IsClusterTwist A a t → w t = zi (cnt [A] 1 i j - cnt [A] 1 k l)

def LaminarListOrders : Prop := ∀ (I : Type) [Finite I] (L : List (Set I)), Lam L →
  (∃ o, ∀ A ∈ L, Itv o A) ∧
  (∀ u, ∃ o : I ↪ ℝ, (∀ A ∈ L, Itv o A) ∧ ∀ i, o i ≤ o u) ∧
  ∀ A, A ∈ L ∨ A = Set.univ → ∃ (S : Set I), IsChildRepresentative L A (Function.Embedding.subtype (· ∈ S))

def UltrametricHasLaminarList : Prop := ∀ (I : Type) [Finite I] (v : I → I → ℤ), (∀ i j, v i j = v j i) →
  (∀ i j k, i ≠ j → j ≠ k → i ≠ k → min (v i j) (v j k) ≤ v i k) →
  ∃ (L : List (Set I)) (n : ℤ), Lam L ∧ (∀ i j, i ≠ j → v i j = n + cnt L 1 i j) ∧
    ∀ A : Set I, A.Nontrivial → A ≠ Set.univ →
      (A ∈ L ↔ ∀ i ∈ A, ∀ j ∈ A, i ≠ j → ∀ k ∉ A, v i k < v i j)

end WindingAndOrder
end PadicSections.GrothendieckTeichmullerTheory
