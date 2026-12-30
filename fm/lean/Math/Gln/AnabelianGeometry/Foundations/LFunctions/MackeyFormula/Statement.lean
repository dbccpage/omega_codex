import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.ArtinInduction.Defs

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def ExistsPlaceBelow : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K),
  ∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), ∃ x : B.HPlace ka K, placeLiesOver₃ x y

def MackeyFormulaAtFrobeniusPowers : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C → ∀ η : C →* (PadicAlgCl l)ˣ,
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K),
  ∀ x : B.HPlace ka K,
    {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    (∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y → x.deg ∣ r * y.deg) ∧
    ∀ k : ℕ, 1 ≤ k →
      indFun C η (QuotientGroup.mk (frX x ^ k)) =
        ∑ᶠ (y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) (_ : placeLiesOver₃ x y ∧ r * y.deg / x.deg ∣ k),
          ((r * y.deg / x.deg : ℕ) : PadicAlgCl l) *
            extendCharByOneGalois N C η (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) ^ (k / (r * y.deg / x.deg))

end FunctionFieldLFunctionRoots
end G
end PadicSections
