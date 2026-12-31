import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.LevelData
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Compactness.FramesAndMarkings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B HR FrattiniFrame UltralimitFunctionField
open Pointwise

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]
  {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsMarkedCurve (p l g : ℕ) {n : ℕ} (S : Fin n → HPlace K L) (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ K L A l (Set.range S) ≃ₜ* F) : Prop :=
  IsAlgClosed K ∧ CharP K p ∧ p.Prime ∧ l.Prime ∧ l ≠ p ∧ IsHyperbolicCurveData K L A g S ∧ 1 ≤ n ∧ IsInertiaMarking F c l S al ∧
    LR.LrFg F l ∧ CuspGroupsNontrivialNonconjugate F c ∧ CompactSpace F

def markingModFrattini {l : ℕ} {n : ℕ} {S : Fin n → HPlace K L} {F : Subgroup E} (al : towerGaloisGroup₂ K L A l (Set.range S) ≃ₜ* F)
    (m : ℕ) : towerGaloisGroup₂ K L A l (Set.range S) →* (F ⧸ frattiniSeries₂ F l m) :=
  (QuotientGroup.mk' (frattiniSeries₂ F l m)).comp al.toMulEquiv.toMonoidHom

def IsGoodFrattiniLevel (l g m e j gN : ℕ) {n : ℕ} (S : Fin n → HPlace K L) (F : Subgroup E) (c : Fin n → F)
    [Fintype (F ⧸ frattiniSeries₂ F l m)]
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (frattiniLayer K L A l m (Set.range S) ≃ₐ[K] frattiniLayer K L A l m (Set.range S))) : Prop :=
  IsCurveActionWithPointSets rh (layerCusps K L A l m (Set.range S)) (layerTorsionSupport K L A l m (Set.range S) j) gN ∧
  largeDegreeAndPoints (layerCusps K L A l m (Set.range S)) (layerTorsionSupport K L A l m (Set.range S) j) e gN ∧ IsInnerRigidAction rh ∧
  (Fintype.card (F ⧸ frattiniSeries₂ F l m) : K) ≠ 0 ∧ (layerCusps K L A l m (Set.range S)).Nonempty ∧
  (∀ x : frattiniLayer K L A l m (Set.range S), x ∈ IntermediateField.fixedField rh.range ↔
    ∃ y : L, algebraMap L _ y = x) ∧
  (4 * g + 2) * Fintype.card (F ⧸ frattiniSeries₂ F l m) ≤ e ∧
  ∀ i j' (q : F ⧸ frattiniSeries₂ F l m),
    ((Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠ ⊥) ∧
    (i ≠ j' → MulAut.conj q • (Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠
      (Subgroup.zpowers (c j')).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)))

def GoodNumbersAtLargeLevel : Prop :=
  ∀ (K L A : Type) [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A] (p l g n : ℕ)
    {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (S : Fin n → HPlace K L) (F : Subgroup E)
    (c : Fin n → F) (al : towerGaloisGroup₂ K L A l (Set.range S) ≃ₜ* F), IsMarkedCurve p l g S F c al →
    ∃ m₀, ∀ m, m₀ ≤ m → ∀ [Fintype (F ⧸ frattiniSeries₂ F l m)]
      (rh : (F ⧸ frattiniSeries₂ F l m) →* (frattiniLayer K L A l m (Set.range S) ≃ₐ[K] frattiniLayer K L A l m (Set.range S))),
      IsInducedLayerAction (markingModFrattini al m) rh → ∀ e₁, ∃ gN e j, e₁ ≤ e ∧ IsGoodFrattiniLevel l g m e j gN S F c rh

def NormalFormRationality : Prop := ∀ (k N : Type) [Field k] [Field N] [Algebra k N] (Q : Type) [Group Q] [Fintype Q]
  (ρ : Q →* (N ≃ₐ[k] N)) (Cu T : Finset (HPlace k N)) (e B : ℕ), T.card ≤ B → ∀ k' : Subfield k,
    (∀ a : k, (∃ P : Polynomial k, P ≠ 0 ∧ (∀ j, P.coeff j ∈ k') ∧ P.eval a = 0) → a ∈ k') →
    (∀ d, (frameChowForm Cu T e ρ B).coeff d ∈ k') → ∀ o q₀ x, frameNormalForm Cu T e ρ B o q₀ x ∈ k'

end MarkedCurveModel
end G
end PadicSections
