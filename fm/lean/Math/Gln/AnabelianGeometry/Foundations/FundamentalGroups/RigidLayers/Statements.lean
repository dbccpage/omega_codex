import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerRigidity.Statement
import Gln.AnabelianGeometry.Foundations.Statements.MarkedCurves.AllGenera
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LimitLayers.Defs
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.Compactness.FramesAndMarkings
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.GoodReductionData

noncomputable section

namespace PadicSections
namespace G
namespace MarkedCurveModel

open B HR FrattiniFrame UltralimitFunctionField
open Pointwise

def fixesBaseFunctionField {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
    {S : Set (HPlace k L)} {m : ℕ} (τ : FrattiniLayerField k L A l m S ≃+* FrattiniLayerField k L A l m S) : Prop :=
  ∀ x : L, τ (algebraMap L _ x) = algebraMap L _ x

def FrattiniLayerRigid : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A],
    IsAlgClosed k → IsAlgClosed A → Algebra.IsAlgebraic L A → B.IsFunField k L →
  ∀ (p l : ℕ), p.Prime → CharP k p → l.Prime → l ≠ p → UltralimitFunctionField.PicAll →
  ∀ (S : Set (HPlace k L)), twHypS (k := k) (L := L) S → S.Nonempty →
    (∀ (W : towerPlace k L A l S) (V : HPlace k L), V ∈ S → twOverSet k L {V} _ W.1 → twStab W ≠ ⊥) →
    ∃ m₀, ∀ m, m₀ ≤ m →
    (∀ σ : FrattiniLayerField k L A l m S ≃+* FrattiniLayerField k L A l m S,
      (∀ c : k, σ (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c)) →
      (∀ τ : FrattiniLayerField k L A l m S ≃+* FrattiniLayerField k L A l m S, fixesBaseFunctionField τ → fixesBaseFunctionField (σ.symm.trans (τ.trans σ))) →
      (∃ τ₀ : FrattiniLayerField k L A l m S ≃+* FrattiniLayerField k L A l m S, fixesBaseFunctionField τ₀ ∧ ∀ τ, fixesBaseFunctionField τ →
        σ.symm.trans (τ.trans σ) = τ₀.symm.trans (τ.trans τ₀)) → fixesBaseFunctionField σ) ∧
    letI := ((algebraMap L (FrattiniLayerField k L A l m S)).comp (algebraMap k L)).toAlgebra
    ∀ gN : ℤ, IsGenus k (FrattiniLayerField k L A l m S) gN → 1 ≤ gN

def CuspsNonconjugateModFrattini : Prop :=
  ∀ {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (F : Subgroup E) [CompactSpace F] [T2Space F]
    (l n : ℕ) (c : Fin n → F), LR.LrFg F l → CuspGroupsNontrivialNonconjugate F c → ∃ m₀, ∀ m, m₀ ≤ m → ∀ i j (q : F ⧸ frattiniSeries₂ F l m),
      ((Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠ ⊥) ∧
      (i ≠ j → MulAut.conj q • (Subgroup.zpowers (c i)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)) ≠
        (Subgroup.zpowers (c j)).topologicalClosure.map (QuotientGroup.mk' (frattiniSeries₂ F l m)))

end MarkedCurveModel
end G
end PadicSections
