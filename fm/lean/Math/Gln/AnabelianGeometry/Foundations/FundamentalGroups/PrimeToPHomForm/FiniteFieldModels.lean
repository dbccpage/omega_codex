import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.PrimeToPHomForm.OrdinaryWords

noncomputable section

namespace PadicSections
namespace G

open B HR SecGH ConstantCurveSections SecGh RepresentationTraceConjugacy ProfiniteSystemConjugacy GeometricGaloisSubgroup Cap CapF

def ExistsModelOverFiniteField : Prop :=
  ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (y th : HE.Cl K) (ga : ℤ),
    (∃ f : Polynomial (InverseFrobeniusLinearOrders.RationalBaseField₂ (kF (K := K) p) y), f.Separable ∧ f ≠ 0 ∧ Polynomial.aeval th f = 0) →
    B.IsFunField (kF (K := K) p) (PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th) →
    B.IsGenus (kF (K := K) p) (PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th) ga →
  ∃ kb : Subfield (HE.Cl K), Finite kb ∧ kb ≤ kF (K := K) p ∧
    (∀ (k0 : Subfield (HE.Cl K)) [Finite k0], kb ≤ k0 → k0 ≤ kF (K := K) p →
      B.IsFunField k0 (PrimeToPHomForm.C0 (K := K) k0 y th) ∧ B.IsGenus k0 (PrimeToPHomForm.C0 (K := K) k0 y th) ga ∧
      Module.finrank (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (PrimeToPHomForm.C0 (K := K) k0 y th) =
        Module.finrank (InverseFrobeniusLinearOrders.RationalBaseField₂ (kF (K := K) p) y) (PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th) ∧
      (IsGalois (InverseFrobeniusLinearOrders.RationalBaseField₂ (kF (K := K) p) y) (PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th) →
        IsGalois (InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y) (PrimeToPHomForm.C0 (K := K) k0 y th)) ∧
      (∀ de : PrimeToPHomForm.C0 (K := K) k0 y th ≃ₐ[InverseFrobeniusLinearOrders.RationalBaseField₂ k0 y] PrimeToPHomForm.C0 (K := K) k0 y th,
        ∃ de' : PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th ≃ₐ[InverseFrobeniusLinearOrders.RationalBaseField₂ (kF (K := K) p) y]
          PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th,
        ∀ (x : PrimeToPHomForm.C0 (K := K) k0 y th) (x' : PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th),
          (x' : HE.Cl K) = x → (de' x' : HE.Cl K) = de x) ∧
      ∀ u : ValuationSubring (PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th),
        u ∈ KummerReductionSourceData.PlacesOverSubfield (K := PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th) (kF (K := K) p) →
        ∀ x : PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th, x ≠ 0 →
          ∃ (c : PrimeToPHomForm.C0 (K := K) k0 y th) (c' : PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th),
            (c' : HE.Cl K) = c ∧ u.valuation x = u.valuation c') ∧
    ∀ x ∈ PrimeToPHomForm.C0 (K := K) (kF (K := K) p) y th, ∃ (k0 : Subfield (HE.Cl K)), Finite k0 ∧ kb ≤ k0 ∧
      k0 ≤ kF (K := K) p ∧ x ∈ PrimeToPHomForm.C0 (K := K) k0 y th

end G
end PadicSections
