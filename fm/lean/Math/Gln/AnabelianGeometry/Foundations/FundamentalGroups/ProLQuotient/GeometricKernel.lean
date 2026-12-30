import Gln.AnabelianGeometry.Foundations.Statements.Tripod.Main

namespace PadicSections
namespace G
namespace GenusOneFunctionField

noncomputable section

def GeometricProLKernel (p l : ℕ) (L : Type) [Field L] (S : Set (ValuationSubring L)) : Subgroup (HE.GK L) := ⨅ U ∈ {U : Subgroup (HE.GK L) | IsOpen (U : Set (HE.GK L)) ∧ U.Normal ∧
  (∀ h : HE.GK L, (∀ c ∈ HE.kSet (K := L) p, h c = c) → ∃ e : ℕ, h ^ l ^ e ∈ U) ∧ ∀ w i, HE.below w ∉ S → HE.InertAt i w → i ∈ U}, U
instance NSNormal (p l : ℕ) (L : Type) [Field L] (S : Set (ValuationSubring L)) : (GeometricProLKernel p l L S).Normal := by
  constructor
  intro n hn g
  simp only [GeometricProLKernel, Subgroup.mem_iInf] at hn ⊢
  intro U hU
  exact hU.2.1.conj_mem n (hn U hU) g
def GenusOneCase : Prop := ∀ p l : ℕ, p.Prime → l.Prime → p ≠ l → ∀ (ka K kb L : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] [Field kb] [Finite kb] [CharP kb p] [Field L] [Algebra kb L],
  B.IsFunField ka K → B.IsFunField kb L → ∀ (S : Set (ValuationSubring L)), S.Finite → (∃ v ∈ S, v ≠ ⊤) → B.IsGenus kb L 1 →
    ∀ (e : HR.kF (K := L) p ≃+* HR.kF (K := K) p) (φ : HE.GK K →* HE.GK L ⧸ GeometricProLKernel p l L S), Continuous φ → IsOpen (φ.range : Set (HE.GK L ⧸ GeometricProLKernel p l L S)) →
    (∀ (g : HE.GK K) (g' : HE.GK L) (c c' : HR.kF (K := L) p), φ g = (g' : HE.GK L ⧸ GeometricProLKernel p l L S) → g' (c : HE.Cl L) = (c' : HE.Cl L) → g (e c : HE.Cl K) = (e c' : HE.Cl K)) →
    ∃ pi : HE.Cl L →+* HE.Cl K, ∀ (g : HE.GK K) (g' : HE.GK L) (t : HE.Cl L), φ g = (g' : HE.GK L ⧸ GeometricProLKernel p l L S) → (∀ n ∈ GeometricProLKernel p l L S, n t = t) → pi (g' t) = g (pi t)

end

end GenusOneFunctionField
end G
end PadicSections
