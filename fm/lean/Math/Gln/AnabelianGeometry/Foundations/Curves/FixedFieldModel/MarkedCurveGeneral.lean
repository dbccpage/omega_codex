import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FixedFieldModel.MarkedCurve

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B HR FrattiniFrame UltralimitFunctionField
open Pointwise

variable {K L A : Type} [Field K] [Field L] [Algebra K L] [Field A] [Algebra L A]

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def IsMarkedCurveAnyCusps (p l g : ℕ) {n : ℕ} (S : Fin n → HPlace K L) (F : Subgroup E) (c : Fin n → F)
    (al : towerGaloisGroup₂ K L A l (Set.range S) ≃ₜ* F) : Prop :=
  IsAlgClosed K ∧ CharP K p ∧ p.Prime ∧ l.Prime ∧ l ≠ p ∧ IsHyperbolicCurveData K L A g S ∧ IsInertiaMarking F c l S al ∧
    LR.LrFg F l ∧ CuspGroupsNontrivialNonconjugate F c ∧ CompactSpace F

def IsGoodFrattiniLevelOn (l g m e gN : ℕ) {n : ℕ} (S : Fin n → HPlace K L) (F : Subgroup E) (c : Fin n → F)
    [Fintype (F ⧸ frattiniSeries₂ F l m)] (Cu T : Finset (HPlace K (frattiniLayer K L A l m (Set.range S))))
    (rh : (F ⧸ frattiniSeries₂ F l m) →* (frattiniLayer K L A l m (Set.range S) ≃ₐ[K] frattiniLayer K L A l m (Set.range S))) : Prop :=
  IsCurveActionWithPointSets rh Cu T gN ∧
  largeDegreeAndPoints Cu T e gN ∧ IsInnerRigidAction rh ∧
  (Fintype.card (F ⧸ frattiniSeries₂ F l m) : K) ≠ 0 ∧ Cu.Nonempty ∧
  (∀ x : frattiniLayer K L A l m (Set.range S), x ∈ IntermediateField.fixedField rh.range ↔
    ∃ y : L, algebraMap L _ y = x) ∧
  (4 * g + 2) * Fintype.card (F ⧸ frattiniSeries₂ F l m) ≤ e ∧
  ∀ i j' (q : F ⧸ frattiniSeries₂ F l m),
    ((Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠ ⊥) ∧
    (i ≠ j' → MulAut.conj q • (Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠
      (Subgroup.zpowers (c j')).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)))

def IsModelOverSubfield (K L : Type) [Field K] [Field L] [Algebra K L] {n : ℕ} (S : Fin n → HPlace K L) (k' : Type)
    [Field k'] (io : k' →+* K) (L₁ : Type) [Field L₁] [Algebra k' L₁] (jL : L₁ →+* L) (S₁ : Fin n → HPlace k' L₁) :
    Prop :=
  IsAlgClosed k' ∧ (∀ x : k', jL (algebraMap k' L₁ x) = algebraMap K L (io x)) ∧ IsFunField k' L₁ ∧
    IntermediateField.adjoin K (Set.range jL) = ⊤ ∧ (∃ t : L₁, Transcendental K (jL t)) ∧
    ∀ i, (S i).1.comap jL = (S₁ i).1

end MarkedCurveModel
end G
end PadicSections
