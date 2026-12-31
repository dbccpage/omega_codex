import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

def AutomorphismMatrixLaw : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (d : ℕ) (x : Fin d → F)
    (fi : List (Fin d) → F → ℤ_[l]), Setting l x → IsWordCoordinateSystem l x fi →
  ∀ de : F ≃ₜ* F, KeepsWeightTwoLetterClasses x de →
    (∀ w i w', R l x fi de w (i :: w') =
      ∑ t ∈ Finset.Ico 1 (w.length + 1), fi (w.take t) (de (x i)) * R l x fi de (w.drop t) w') ∧
    (∀ (v : List (Fin d)) (i : Fin d), (1 ≤ wordWeight₂ v ∧ wordWeight₂ v < wt i → fi v (de (x i)) = 0) ∧
      (wordWeight₂ v = 2 ∧ wt i = 2 ∧ v ≠ [i] → fi v (de (x i)) = 0)) ∧
    (∀ w w', wordWeight₂ w < wordWeight₂ w' → IteratedWordDifference x w' (fun g => fi w (de g)) = 0) ∧
    (∀ w w', wordWeight₂ w = wordWeight₂ w' → R l x fi de w w' =
      if w.length = w'.length then
        ((w.zip w').map (fun p => if wt p.1 = wt p.2 then fi [p.1] (de (x p.2)) else 0)).prod
      else 0) ∧
    (∀ w g, fi w (de g) = sumOverWordsWeightLe (wordWeight₂ w) (fun w' => R l x fi de w w' * fi w' g)) ∧
    ∀ de' : F ≃ₜ* F, KeepsWeightTwoLetterClasses x de' → ∀ w w'', R l x fi (de'.trans de) w w'' =
      sumOverWordsWeightLe (wordWeight₂ w) (fun w' => R l x fi de w w' * R l x fi de' w' w'')

def QuadraticRootsNoRelationOffAntidiagonal : Prop :=
  ∀ (C : Type) [Field C] [CharZero C] (a q : ℤ) (al be : C), a ^ 2 ≤ 4 * q → 2 ≤ q →
    al + be = a → al * be = q → ∀ s t : ℤ, al ^ s * be ^ t = 1 → s + t = 0

end HasNonzeroRiemannRochSpace
end G
end PadicSections
