import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.MackeyFormula.Statement

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def PlacesOverAsDoubleCosets : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (N : Subgroup (HE.GK K)) [N.Normal], IsOpen (N : Set (HE.GK K)) →
    (∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ → ∀ i, HE.InertAt i w → i ∈ N) →
    ∀ [Fintype (HE.GK K ⧸ N)], IsPGroup l (HE.GK K ⧸ N) →
  ∀ (C : Subgroup (HE.GK K ⧸ N)), IsCyclic C →
  ∀ (ka' : Subfield (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C))) [Finite ka'], B.IsFunField ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) →
  ∀ r : ℕ, Nat.card ka' = Nat.card ka ^ r → Module.finrank K (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) = C.index →
  ∀ (j : HE.Cl (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) ≃ₐ[OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)] HE.Cl K),
  ∀ x : B.HPlace ka K,
    {y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) | placeLiesOver₃ x y}.Finite ∧
    (∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y → x.deg ∣ r * y.deg) ∧
    ∃ ρ : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)) → HE.GK K ⧸ N,
      (∀ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y → 1 ≤ r * y.deg / x.deg ∧
        (QuotientGroup.mk (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) : HE.GK K ⧸ N) ∈ C ∧
        (QuotientGroup.mk (OpenSubgroupUniqueness.GaloisInclusionOfSubgroup j (frX y)) : HE.GK K ⧸ N) =
          ρ y * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ (r * y.deg / x.deg) * (ρ y)⁻¹ ∧
        ∀ f' : ℕ, 1 ≤ f' → f' < r * y.deg / x.deg →
          ρ y * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ f' * (ρ y)⁻¹ ∉ C) ∧
      (∀ q : HE.GK K ⧸ N, ∃ y : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y ∧
        ∃ c ∈ C, ∃ a : ℕ, q = c * ρ y * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ a) ∧
      ∀ y y' : B.HPlace ka' (OpenSubgroupUniqueness.SeparableFixedFieldOfSubgroup (preimageSubgroupGalois N C)), placeLiesOver₃ x y → placeLiesOver₃ x y' → ∀ c ∈ C, ∀ c' ∈ C,
        ∀ a a' : ℕ, c * ρ y * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ a =
          c' * ρ y' * (QuotientGroup.mk (frX x) : HE.GK K ⧸ N) ^ a' → y = y'

end FunctionFieldLFunctionRoots
end G
end PadicSections
