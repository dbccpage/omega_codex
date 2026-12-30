import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace GeoOfTrU

open Polynomial WittFunctionFieldModel KummerReductionSourceData

def TrFib2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsLocalRing R] [Finite R] (p f e : ℕ), p.Prime → 1 ≤ f → 1 ≤ e →
    IsLocalRing.maximalIdeal R = Ideal.span {(p : R)} →
    Nat.card (IsLocalRing.ResidueField R) = (p ^ f) ^ e →
    ∀ G : R[X], G.Monic → IsUnit (aeval (AdjoinRoot.root G) (derivative G)) →
    ∀ φ : AdjoinRoot G ≃ₐ[R] AdjoinRoot G,
      (∃ c, φ (AdjoinRoot.root G) - AdjoinRoot.root G ^ (p ^ f) = p * c) →
    ∀ b : AdjoinRoot G,
      LinearMap.trace R (AdjoinRoot G)
          ((φ.symm.toLinearEquiv.toLinearMap) ∘ₗ LinearMap.mulLeft R b) =
        ∑ᶠ x ∈ {x : AdjoinRoot G →ₐ[R] R | x.comp φ.toAlgHom = x}, x b

def TruncatedWittIsLocalRing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p] (om : TeichmullerMapData k p),
    IsAdditiveModMaximalIdeal om → ∀ (q j κ : ℕ), q = Nat.card k → 1 ≤ κ → IsLocalRing (WittLevelRing om (q ^ j) κ)

end GeoOfTrU
end G
end PadicSections
